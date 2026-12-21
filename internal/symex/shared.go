package symex

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/provably/internal/term"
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

// settingUp returns the instructions of start, which is what a package does
// before anything else, that give g its first value.
func settingUp(start *ssa.Function, g *ssa.Global) []ssa.Instruction {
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
	for again := true; again; {
		again = false
		for _, b := range start.Blocks {
			for _, instr := range b.Instrs {
				into := writesTo(instr)
				if from, ok := into.(ssa.Instruction); !wanted[instr] && (into == g || ok && wanted[from]) {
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

// firstValue carries out steps, which set up g. It returns a variable that
// always holds the result, and whether that leads to anything else that could
// be changed, such as the elements of a slice.
func (t *translator) firstValue(start *ssa.Function, g *ssa.Global, steps []ssa.Instruction, what string) (obj *object, changeable bool) {
	// This happens before, and whatever, the code that uses g.
	first := newTranslator(t.opts)
	first.shared, first.covered, first.setting = t.shared, term.True(), g
	ex := &exec{t: first, fn: start, out: outcome{assume: term.True()}}

	obj = &object{name: g.Name()}
	n := &node{
		reach: term.True(),
		env:   env{g: pointerTo(obj)},
		mem:   memory{obj: zeroValue(start, g.Type().(*types.Pointer).Elem(), g.Pos())},
	}
	for _, instr := range steps {
		n.block = instr.Block()
		ex.instruction(n, instr)
	}
	if len(ex.out.panics)+len(ex.out.limits)+len(ex.out.guesses)+len(first.vars) > 0 {
		unsupported(start, g.Pos(), what+", whose first value isn't certain")
	}
	reachableFrom(n.mem, func(v value) {
		switch v := v.(type) {
		case *pointerVal:
			changeable = changeable || slices.ContainsFunc(v.targets, func(tg target) bool { return tg.obj.fixed == nil })
		case *funcVal:
			if slices.ContainsFunc(v.funcs, func(c closure) bool { return len(c.free) > 0 }) {
				unsupported(start, g.Pos(), what+", which holds a function with variables of its own")
			}
		}
	}, n.mem[obj])
	for o, v := range n.mem {
		o.fixed = v
	}
	return obj, changeable
}
