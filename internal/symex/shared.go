package symex

import (
	"go/token"
	"go/types"
	"maps"
	"math"
	"runtime/debug"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// sharedVar returns a pointer to the package-level variable g, used at pos. It
// gives up on one that the program may change once it has started.
func (ex *exec) sharedVar(g *ssa.Global, pos token.Pos) *pointerVal {
	if setting := ex.t.setting; len(setting) > 0 && setting[0].Pkg == g.Pkg && !slices.Contains(setting, g) && !setBefore(g, setting[0]) {
		unsupported(ex.fn, pos, "package-level variable "+setting[0].Name()+", whose first value reads "+g.Name()+" before it is set")
	}
	if obj, ok := ex.t.shared[g]; ok {
		return pointerTo(obj)
	}
	if zone := ex.t.zones.ofVar(g); zone != nil {
		return pointerTo(zone)
	}
	if obj := ex.setOnce(g, pos); obj != nil {
		return pointerTo(obj)
	}
	what := "package-level variable " + g.Name()
	start := g.Pkg.Func("init")
	if !hasSource(start) {
		panic(&UnsupportedError{
			Pos:      position(ex.fn, pos),
			What:     what + ", as its Go source isn't available",
			NoSource: true,
		})
	}
	together, steps := ex.firstSteps(start, g, pos, what)
	obj, others, changeable := ex.t.firstValue(start, together, steps, what)
	uses := &uses{throughLoads: changeable, seen: map[ssa.Value]bool{}, copies: map[ssa.Value]bool{}}
	if s, ok := obj.fixed.(*sliceVal); ok && term.Eq(s.len, s.cap).IsTrue() && s.capIsMin.IsFalse() {
		uses.full = g
	}
	if !uses.onlyRead(g, steps) || slices.ContainsFunc(others, func(v ssa.Value) bool { return !uses.readOnly(v) }) {
		if uses.noSource != nil {
			panic(noSource(uses.noSource, ex.fn, pos))
		}
		unsupported(ex.fn, pos, what+", which other code may change")
	}
	ex.refuseSetElsewhere(start, g, pos)
	ex.t.shared[g] = obj
	return pointerTo(obj)
}

// firstSteps returns g and the variables set along with it, and what sets them up. It
// gives up if that isn't sure to go one way.
func (ex *exec) firstSteps(start *ssa.Function, g *ssa.Global, pos token.Pos, what string) (together []*ssa.Global, steps []ssa.Instruction) {
	together = setTogether(start, g)
	for _, other := range together[1:] {
		if !(&uses{seen: map[ssa.Value]bool{}, copies: map[ssa.Value]bool{}}).onlyRead(other, settingUp(start, other)) {
			unsupported(ex.fn, pos, what+", set along with "+other.Name()+", which other code may change")
		}
		ex.refuseSetElsewhere(start, other, pos)
	}
	steps = settingUp(start, together...)
	for _, instr := range steps {
		if instr.Block() != steps[0].Block() {
			unsupported(ex.fn, pos, what+", whose first value takes a decision to work out")
		}
	}
	return together, steps
}

// refuseSetElsewhere gives up on g if the linker gave it another first value than its Go
// code does, or if something else may have.
func (ex *exec) refuseSetElsewhere(start *ssa.Function, g *ssa.Global, pos token.Pos) {
	what := "package-level variable " + g.Name()
	if g.String() == "testing.testBinary" { // go test sets it
		unsupported(ex.fn, pos, "testing.Testing, as code that calls it may do something else outside tests")
	}
	if info, ok := debug.ReadBuildInfo(); ok && setByLinker(g.Pkg.Pkg.Path()+"."+g.Name(), info.Settings) {
		unsupported(ex.fn, pos, what+", which -ldflags -X sets")
	}
	isInGo := slices.ContainsFunc(settingUp(start, g), func(s ssa.Instruction) bool { return !callsInitThatSets(s, g) })
	if !isInGo && setElsewhere(g) {
		unsupported(ex.fn, pos, what+", which may be set by something other than Go code")
	}
}

// setTogether returns g, then the other package-level variables that functions called
// init set along with it, whose values it may need.
func setTogether(start *ssa.Function, g *ssa.Global) []*ssa.Global {
	vars := []*ssa.Global{g}
	for i := 0; i < len(vars); i++ {
		for _, instr := range settingUp(start, vars[i]) {
			if !callsInitThatSets(instr, vars[i]) {
				continue
			}
			for _, in := range instrsOf(instr.(*ssa.Call).Call.StaticCallee()) {
				other, ok := writesTo(in).(*ssa.Global)
				if ok && !slices.Contains(vars, other) && callsInitThatSets(instr, other) {
					vars = append(vars, other)
				}
			}
		}
	}
	return vars
}

// setBefore reports whether a has its first value before the package starts on
// that of b.
func setBefore(a, b *ssa.Global) bool {
	start := a.Pkg.Func("init")
	stepsOfA, stepsOfB := settingUp(start, a), settingUp(start, b)
	if len(stepsOfA) == 0 { // so it has its zero value
		return true
	}
	last := stepsOfA[len(stepsOfA)-1]
	if len(stepsOfB) == 0 { // see setOnce
		return !slices.ContainsFunc(instrsOf(start), func(instr ssa.Instruction) bool {
			isOver := instr != last && comesBefore(last, instr) // last may be a call to an init that sets a halfway
			return !isOver && mayCallBack(instr, start.Pkg)
		})
	}
	first := stepsOfB[0]
	if last.Block() != first.Block() {
		return last.Block().Dominates(first.Block())
	}
	return slices.Index(last.Block().Instrs, last) < slices.Index(first.Block().Instrs, first)
}

// mayCallBack reports whether instr may lead to a call to a function that pkg declares. Only
// calls to other packages that give them no more than numbers, bools or text are sure not
// to.
func mayCallBack(instr ssa.Instruction, pkg *ssa.Package) bool {
	call, ok := instr.(ssa.CallInstruction)
	if !ok {
		return false
	}
	if _, isBuiltin := call.Common().Value.(*ssa.Builtin); isBuiltin {
		return false
	}
	fn := call.Common().StaticCallee()
	return fn == nil || fn.Pkg == nil || fn.Pkg == pkg || len(fn.TypeArgs()) > 0 ||
		slices.ContainsFunc(call.Common().Args, func(arg ssa.Value) bool {
			_, isBasic := arg.Type().Underlying().(*types.Basic)
			return !isBasic
		})
}

// settingUp returns the instructions of start that work out made, or that change
// any of it. For package-level variables, start is what their package does before
// anything else.
func settingUp[V ssa.Value](start *ssa.Function, made ...V) []ssa.Instruction {
	wanted := map[ssa.Instruction]bool{}
	var want func(instr ssa.Instruction)
	want = func(instr ssa.Instruction) {
		if wanted[instr] {
			return
		}
		wanted[instr] = true
		for _, v := range instr.Operands(nil) {
			if from, ok := (*v).(ssa.Instruction); ok {
				want(from)
			}
		}
	}
	for _, v := range made {
		if from, ok := ssa.Value(v).(ssa.Instruction); ok {
			want(from)
		}
	}
	for again := true; again; {
		again = false
		for _, instr := range instrsOf(start) {
			from, ok := writesTo(instr).(ssa.Instruction)
			if !wanted[instr] && (ok && wanted[from] || setsAny(instr, made)) {
				want(instr)
				again = true
			}
		}
	}
	return slices.DeleteFunc(instrsOf(start), func(instr ssa.Instruction) bool { return !wanted[instr] })
}

// instrsOf returns the instructions of fn, in order.
func instrsOf(fn *ssa.Function) []ssa.Instruction {
	var instrs []ssa.Instruction
	for _, b := range fn.Blocks {
		instrs = append(instrs, b.Instrs...)
	}
	return instrs
}

// setsAny reports whether instr changes some or all of one of made.
func setsAny[V ssa.Value](instr ssa.Instruction, made []V) bool {
	into := writesTo(instr)
	return slices.ContainsFunc(made, func(v V) bool { return into == ssa.Value(v) || callsInitThatSets(instr, v) })
}

// callsInitThatSets reports whether instr calls one of the functions called init that a
// package declares, and that one writes to the package-level variable made. Those that
// may lead to other variables are left out, as they may still change by way of those.
func callsInitThatSets(instr ssa.Instruction, made ssa.Value) bool {
	call, ok := instr.(*ssa.Call)
	g, isGlobal := made.(*ssa.Global)
	if !ok || !isGlobal || !isSettableByInit(g) {
		return false
	}
	fn := call.Call.StaticCallee()
	return fn != nil && isInitOf(fn, g.Pkg) &&
		slices.ContainsFunc(instrsOf(fn), func(in ssa.Instruction) bool { return writesTo(in) == made })
}

// isSettableByInit reports whether g holds nothing that leads to other variables, but for
// an expression, which isPartOfInit sees to.
func isSettableByInit(g *ssa.Global) bool {
	typ := g.Type().(*types.Pointer).Elem()
	return !holdsReference(typ) || typ.String() == "*regexp.Regexp"
}

// isInitOf reports whether fn is one of the functions called init that pkg declares.
// Nothing can call those once the program has started, unlike the functions inside them.
func isInitOf(fn *ssa.Function, pkg *ssa.Package) bool {
	return fn.Pkg == pkg && fn.Parent() == nil && strings.HasPrefix(fn.Name(), "init#")
}

// writesTo returns the variable, or what made the value, that instr changes
// some or all of. It is nil if instr is no simple write.
func writesTo(instr ssa.Instruction) ssa.Value {
	var into ssa.Value
	switch in := instr.(type) {
	case *ssa.Store:
		into = in.Addr
	case *ssa.MapUpdate:
		into = in.Map
	}
	for {
		switch v := into.(type) {
		case *ssa.IndexAddr:
			into = v.X
		case *ssa.FieldAddr:
			into = v.X
		case *ssa.Slice:
			into = v.X
		default:
			return into
		}
	}
}

// setElsewhere reports whether something that isn't in the Go code may give g
// its first value: a //go:embed or //go:linkname comment.
func setElsewhere(g *ssa.Global) bool {
	return slices.ContainsFunc(g.Pkg.Pkg.Imports(), func(p *types.Package) bool {
		return p.Path() == "embed" || p.Path() == "unsafe"
	})
}

// setByLinker reports whether the test binary, built with settings, was given
// another first value for the package-level variable called name, which comes
// after its package's path.
func setByLinker(name string, settings []debug.BuildSetting) bool {
	return slices.ContainsFunc(settings, func(s debug.BuildSetting) bool {
		return s.Key == "-ldflags" && strings.Contains(s.Value, name+"=")
	})
}

// firstValue carries out steps, which set up g, the first of vars, and those set along
// with it. It returns a variable that
// always holds the result, and whether that leads to anything else that could
// be changed, such as the elements of a slice. It also returns the others that a
// function gave along with g's first value, as in var g, other = f(), if they lead
// to some of the same variables.
func (t *translator) firstValue(start *ssa.Function, vars []*ssa.Global, steps []ssa.Instruction, what string) (obj *object, others []ssa.Value, changeable bool) {
	g := vars[0]
	n := &node{reach: term.True(), env: env{}, mem: memory{}}
	for _, v := range vars {
		obj := &object{name: v.Name()}
		n.env[v] = pointerTo(obj)
		n.mem[obj] = zeroValue(start, v.Type().(*types.Pointer).Elem(), v.Pos())
	}
	before := maps.Clone(t.shared)
	for _, v := range vars { // for the functions called init, which may use them
		t.shared[v] = n.env[v].(*pointerVal).targets[0].obj
	}
	defer func() {
		for _, v := range vars {
			delete(t.shared, v)
			if obj, ok := before[v]; ok {
				t.shared[v] = obj
			}
		}
	}()
	obj = t.shared[g]
	t.carryOut(steps, n, vars, what)
	others = givenAlong(start, g.Pos(), n, steps, n.mem[obj], what)
	return obj, others, settled(start, g.Pos(), n.mem, n.mem[obj], what)
}

// givenAlong returns the results of calls in steps, carried out in n, that steps
// don't use themselves and that lead to a variable that made leads to as well.
// It gives up on one that is a function, as calling that may change the variable.
func givenAlong(start *ssa.Function, pos token.Pos, n *node, steps []ssa.Instruction, made value, what string) []ssa.Value {
	leadsTo := reachableFrom(n.mem, func(value) {}, made)
	var others []ssa.Value
	for _, instr := range steps {
		call, ok := instr.(*ssa.Call)
		if !ok {
			continue
		}
		for _, use := range *call.Referrers() {
			other, ok := use.(*ssa.Extract)
			if !ok || slices.Contains(steps, use) {
				continue
			}
			keepsState := false
			found := reachableFrom(n.mem, func(v value) {
				f, ok := v.(*funcVal)
				keepsState = keepsState || ok && slices.ContainsFunc(f.funcs, func(c closure) bool { return len(c.free) > 0 })
			}, n.env[call].(*compositeVal).parts[other.Index])
			if !slices.ContainsFunc(slices.Collect(maps.Keys(found)), func(o *object) bool { return leadsTo[o] && o.fixed == nil }) {
				continue
			}
			if keepsState {
				unsupported(start, pos, what+", which a function made along with it may change")
			}
			others = append(others, other)
		}
	}
	return others
}

// maxIterations is how many times each loop in fn may go round. It is more than elsewhere
// for the first value of a package-level variable, as tables have many elements
// and code that works one out always goes the same way.
func (t *translator) maxIterations(fn *ssa.Function) int {
	if len(t.setting) == 0 {
		return t.opts.MaxIterations
	}
	const mostSteps = 1024 // or so, as loops inside others multiply
	loops, deepest := findLoops(fn), 1
	for _, b := range fn.Blocks {
		around := 0
		for _, inside := range loops {
			if inside[b] {
				around++
			}
		}
		deepest = max(deepest, around)
	}
	return max(t.opts.MaxIterations, int(math.Round(math.Pow(mostSteps, 1/float64(deepest)))))
}

// carryOut runs steps, which work out what, in n. It gives up if they could go
// more than one way. This happens before, and whatever, the code that uses
// what. If that is the first value of package-level variables, they are setting.
func (t *translator) carryOut(steps []ssa.Instruction, n *node, setting []*ssa.Global, what string) {
	if len(steps) == 0 {
		return
	}
	first := newTranslator(t.opts)
	first.shared, first.covered, first.setting = t.shared, term.True(), setting
	first.arrivals, first.zones, first.calling = t.arrivals, t.zones, t.calling
	ex := &exec{t: first, fn: steps[0].Parent(), out: outcome{assume: term.True()}}
	for _, instr := range steps {
		n.block = instr.Block()
		ex.instruction(n, instr)
	}
	if len(ex.out.panics)+len(ex.out.limits)+len(ex.out.guesses)+len(first.vars) > 0 {
		unsupported(ex.fn, instrPos(steps[0]), what+", whose first value isn't certain")
	}
	first.checkAnswers()
}

// settled marks every variable in mem as one that never changes. It returns
// whether made, which fn worked out, leads to any of them.
func settled(fn *ssa.Function, pos token.Pos, mem memory, made value, what string) (leadsToMore bool) {
	reachableFrom(mem, func(v value) {
		switch v := v.(type) {
		case *pointerVal:
			leadsToMore = leadsToMore || slices.ContainsFunc(v.targets, func(tg target) bool { return tg.obj.fixed == nil || isExpression(tg.obj) })
		case *funcVal:
			if slices.ContainsFunc(v.funcs, func(c closure) bool { return len(c.free) > 0 }) {
				unsupported(fn, pos, what+", which holds a function with variables of its own")
			}
		}
	}, made)
	for o, v := range mem {
		o.fixed = v
	}
	return leadsToMore
}
