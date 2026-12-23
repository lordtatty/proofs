package symex

import (
	"go/token"
	"go/types"
	"runtime/debug"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// sharedVar returns a pointer to the package-level variable g, used at pos. It
// gives up on one that the program may change once it has started.
func (ex *exec) sharedVar(g *ssa.Global, pos token.Pos) *pointerVal {
	if user := ex.t.setting; user != nil && user.Pkg == g.Pkg && !setBefore(g, user) {
		unsupported(ex.fn, pos, "package-level variable "+user.Name()+", whose first value reads "+g.Name()+" before it is set")
	}
	if obj, ok := ex.t.shared[g]; ok {
		return pointerTo(obj)
	}
	if zone := ex.t.zones.ofVar(g); zone != nil {
		return pointerTo(zone)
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
	steps := settingUp(start, g)
	for _, instr := range steps {
		if instr.Block() != steps[0].Block() {
			unsupported(ex.fn, pos, what+", whose first value takes a decision to work out")
		}
	}
	obj, changeable := ex.t.firstValue(start, g, steps, what)
	uses := &uses{throughLoads: changeable, seen: map[ssa.Value]bool{}, copies: map[ssa.Value]bool{}}
	if !uses.onlyRead(g, steps) {
		if uses.noSource != nil {
			panic(noSource(uses.noSource, ex.fn, pos))
		}
		unsupported(ex.fn, pos, what+", which other code may change")
	}
	if info, ok := debug.ReadBuildInfo(); ok && setByLinker(g.Pkg.Pkg.Path()+"."+g.Name(), info.Settings) {
		unsupported(ex.fn, pos, what+", which -ldflags -X sets")
	}
	if len(steps) == 0 && setElsewhere(g) {
		unsupported(ex.fn, pos, what+", which may be set by something other than Go code")
	}
	ex.t.shared[g] = obj
	return pointerTo(obj)
}

// setBefore reports whether a has its first value before the package starts on
// that of b.
func setBefore(a, b *ssa.Global) bool {
	start := a.Pkg.Func("init")
	stepsOfA, stepsOfB := settingUp(start, a), settingUp(start, b)
	if len(stepsOfA) == 0 {
		return true
	}
	last, first := stepsOfA[len(stepsOfA)-1], stepsOfB[0]
	if last.Block() != first.Block() {
		return last.Block().Dominates(first.Block())
	}
	return slices.Index(last.Block().Instrs, last) < slices.Index(first.Block().Instrs, first)
}

// settingUp returns the instructions of start that work out made, or that change
// it. For a package-level variable, start is what its package does before
// anything else.
func settingUp(start *ssa.Function, made ssa.Value) []ssa.Instruction {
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
	if from, ok := made.(ssa.Instruction); ok {
		want(from)
	}
	for again := true; again; {
		again = false
		for _, b := range start.Blocks {
			for _, instr := range b.Instrs {
				into := writesTo(instr)
				if from, ok := into.(ssa.Instruction); !wanted[instr] && (into == made || ok && wanted[from]) {
					want(instr)
					again = true
				}
			}
		}
	}
	var steps []ssa.Instruction
	for _, b := range start.Blocks {
		for _, instr := range b.Instrs {
			if wanted[instr] {
				steps = append(steps, instr)
			}
		}
	}
	return steps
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

// firstValue carries out steps, which set up g. It returns a variable that
// always holds the result, and whether that leads to anything else that could
// be changed, such as the elements of a slice.
func (t *translator) firstValue(start *ssa.Function, g *ssa.Global, steps []ssa.Instruction, what string) (obj *object, changeable bool) {
	obj = &object{name: g.Name()}
	n := &node{
		reach: term.True(),
		env:   env{g: pointerTo(obj)},
		mem:   memory{obj: zeroValue(start, g.Type().(*types.Pointer).Elem(), g.Pos())},
	}
	t.carryOut(steps, n, g, what)
	return obj, settled(start, g.Pos(), n.mem, n.mem[obj], what)
}

// carryOut runs steps, which work out what, in n. It gives up if they could go
// more than one way. This happens before, and whatever, the code that uses
// what. If that is the first value of a package-level variable, it is setting.
func (t *translator) carryOut(steps []ssa.Instruction, n *node, setting *ssa.Global, what string) {
	if len(steps) == 0 {
		return
	}
	first := newTranslator(t.opts)
	first.shared, first.covered, first.setting = t.shared, term.True(), setting
	first.arrivals, first.zones = t.arrivals, t.zones
	ex := &exec{t: first, fn: steps[0].Parent(), out: outcome{assume: term.True()}}
	for _, instr := range steps {
		n.block = instr.Block()
		ex.instruction(n, instr)
	}
	if len(ex.out.panics)+len(ex.out.limits)+len(ex.out.guesses)+len(first.vars) > 0 {
		unsupported(ex.fn, instrPos(steps[0]), what+", whose first value isn't certain")
	}
}

// settled marks every variable in mem as one that never changes. It returns
// whether made, which fn worked out, leads to any of them.
func settled(fn *ssa.Function, pos token.Pos, mem memory, made value, what string) (leadsToMore bool) {
	reachableFrom(mem, func(v value) {
		switch v := v.(type) {
		case *pointerVal:
			leadsToMore = leadsToMore || slices.ContainsFunc(v.targets, func(tg target) bool { return tg.obj.fixed == nil })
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
