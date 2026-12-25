package symex

import (
	"errors"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/term"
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
	if !hasSource(fn) { // asked first, as another proof may be putting it in SSA form
		return nil
	}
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
	_, found, err := solve.Check(ex.t.opts.Deadline, append(conds, ex.t.dates.means.For(conds...))...)
	switch {
	case errors.Is(err, solve.ErrOutOfMemory):
		ex.t.giveUp(solve.ErrOutOfMemory)
	case err != nil: // only for being late
		ex.t.giveUp(solve.ErrOutOfTime)
	}
	return found
}

// depth returns how many calls to fn, or to closures of it, are being
// translated now.
func (t *translator) depth(fn *ssa.Function) int {
	depth := 0
	for _, caller := range t.stack {
		if caller == fn {
			depth++
		}
	}
	return depth
}
