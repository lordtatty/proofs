package symex

import (
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// funcVal is every function that a function value may be, each with when it
// is, and when it is nil instead. Exactly one of those holds at a time, unless
// the code has already panicked.
type funcVal struct {
	funcs []closure
	isNil *term.Term
}

// closure is a function and the values of its free variables.
type closure struct {
	when *term.Term
	fn   *ssa.Function
	free []value
}

// funcOf returns a function value that is always fn, with these free variables.
func funcOf(fn *ssa.Function, free ...value) *funcVal {
	return &funcVal{funcs: []closure{{when: term.True(), fn: fn, free: free}}, isNil: term.False()}
}

// of returns v's closure of fn, or false if v is never one.
func (v *funcVal) of(fn *ssa.Function) (closure, bool) {
	i := slices.IndexFunc(v.funcs, func(c closure) bool { return c.fn == fn })
	if i < 0 {
		return closure{when: term.False(), fn: fn}, false
	}
	return v.funcs[i], true
}

// iteFunc is "if cond then a else b".
func iteFunc(cond *term.Term, a, b *funcVal) *funcVal {
	v := &funcVal{isNil: term.Ite(cond, a.isNil, b.isNil)}
	for _, c := range slices.Concat(a.funcs, b.funcs) {
		if _, done := v.of(c.fn); done {
			continue
		}
		inA, isInA := a.of(c.fn)
		inB, isInB := b.of(c.fn)
		if isInA && isInB {
			c.free = make([]value, len(inA.free))
			for i := range c.free {
				c.free[i] = ite(cond, inA.free[i], inB.free[i])
			}
		}
		c.when = term.Ite(cond, inA.when, inB.when)
		v.funcs = append(v.funcs, c)
	}
	return v
}

// calledValue calls whatever f is, as part of in, and returns its result.
func (ex *exec) calledValue(n *node, in ssa.CallInstruction, f *funcVal, args []value) value {
	ex.panicAt(n, f.isNil, in.Pos(), "nil pointer dereference")
	var conds []*term.Term
	for _, c := range f.funcs {
		conds = append(conds, c.when)
	}
	return ex.eachPath(n, in, conds, func(path *node, i int) value {
		if f.funcs[i].fn == unseenFunc {
			return ex.callsUnseen(path, in, "a function that is an input")
		}
		return ex.applied(path, in, f.funcs[i], args)
	})
}

// eachPath calls follow for each of conds that may hold, as a path of its own,
// and returns the results as one. Only one of conds holds at a time.
func (ex *exec) eachPath(n *node, in ssa.CallInstruction, conds []*term.Term, follow func(path *node, i int) value) value {
	var taken []*term.Term
	var mems []memory
	var results []value
	for i, cond := range conds {
		if cond.IsFalse() {
			continue
		}
		path := n.when(cond)
		taken = append(taken, cond)
		results = append(results, follow(path, i))
		if path.reach.IsFalse() { // it turned out that this can't happen
			n.reach = term.And(n.reach, term.Not(cond))
		}
		mems = append(mems, path.mem)
	}
	if len(taken) == 0 { // it always panics, so any result will do
		return zeroResult(ex.fn, in.Common().Signature(), in.Pos())
	}
	n.mem = mergedMemory(taken, mems)
	if results[0] == nil {
		return nil
	}
	return firstWhere(taken, results)
}
