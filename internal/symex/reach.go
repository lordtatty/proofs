package symex

import (
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/go-proof/internal/solve"
	"github.com/lordtatty/go-proof/internal/term"
)

// isNearRecursion reports whether fn, or a function it calls, calls itself.
// Following every branch of such code could go on for very long.
func isNearRecursion(fn *ssa.Function) bool {
	callees := calledBy(fn)
	return slices.Contains(callees, fn) || slices.ContainsFunc(callees, func(callee *ssa.Function) bool {
		return slices.Contains(calledBy(callee), callee)
	})
}

// calledBy returns the functions that fn calls by name.
func calledBy(fn *ssa.Function) []*ssa.Function {
	var callees []*ssa.Function
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if call, ok := instr.(*ssa.Call); ok && call.Call.StaticCallee() != nil {
				callees = append(callees, call.Call.StaticCallee())
			}
		}
	}
	return callees
}

// canHappen asks the solver whether any input that a proof has to cover gets
// as far as n.
func (ex *exec) canHappen(n *node) bool {
	conds := []*term.Term{ex.t.covered}
	for _, f := range append(slices.Clone(ex.t.callers), frame{ex: ex, n: n}) {
		conds = append(conds, f.ex.arrivesAt(f.n), f.ex.out.assume)
	}
	_, found := solve.Check(conds...)
	return found
}

// isRecursion reports whether c is being called already. Two closures of one
// function literal that use different variables aren't the same, but there is
// a limit to how many can call each other.
func (t *translator) isRecursion(c closure) bool {
	depth := 0
	for _, caller := range t.stack {
		if caller.fn != c.fn {
			continue
		}
		depth++
		if depth >= t.opts.MaxIterations || slices.EqualFunc(caller.free, c.free, isSameVariable) {
			return true
		}
	}
	return false
}

// isSameVariable reports whether a and b, the free variables of closures, are
// the same.
func isSameVariable(a, b value) bool {
	p, ok := a.(*pointerVal)
	q, alsoOk := b.(*pointerVal)
	if !ok || !alsoOk {
		return a == b
	}
	return slices.EqualFunc(p.targets, q.targets, func(x, y target) bool { return x.obj == y.obj })
}
