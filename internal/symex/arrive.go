package symex

import (
	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// Arrival is when the code gets to some place in File, in terms of
// Translation.Vars. It means nothing for inputs that panic or go past a limit,
// which a proof covers none of.
type Arrival struct {
	File string
	When *term.Term
}

// arrivals collects when each block is reached, and each way on from it, by any
// call and in any round of a loop. A nil *arrivals collects nothing.
type arrivals struct {
	list   []*Arrival
	of     map[way]*Arrival
	called *term.Term // when the function being translated is called
}

// way is a block, or one way on from the branch at its end. A branch that only
// has a break or continue in it has no block of its own.
type way struct {
	block *ssa.BasicBlock
	to    direction
}

type direction int

const (
	here direction = iota
	ifTrue
	ifFalse
)

func newArrivals() *arrivals { return &arrivals{of: map[way]*Arrival{}, called: term.True()} }

// at records that ex has got to n.
func (a *arrivals) at(ex *exec, n *node) {
	if a != nil {
		a.add(ex, way{n.block, here}, ex.survives(n))
	}
}

// leaving records which ways ex can go on from the end of n.
func (a *arrivals) leaving(ex *exec, n *node) {
	if a == nil {
		return
	}
	if branch, ok := n.block.Instrs[len(n.block.Instrs)-1].(*ssa.If); ok {
		cond, reached := ex.scalar(n, branch.Cond), ex.survives(n)
		a.add(ex, way{n.block, ifTrue}, term.And(reached, cond))
		a.add(ex, way{n.block, ifFalse}, term.And(reached, term.Not(cond)))
	}
}

func (a *arrivals) add(ex *exec, w way, when *term.Term) {
	got, ok := a.of[w]
	if !ok {
		got = &Arrival{File: position(ex.fn, ex.fn.Pos()).Filename, When: term.False()}
		a.of[w] = got
		a.list = append(a.list, got)
	}
	got.When = term.Or(got.When, term.And(a.called, when))
}

// during runs call, which ex makes at n.
func (a *arrivals) during(ex *exec, n *node, call func() outcome) outcome {
	if a == nil {
		return call()
	}
	before := a.called
	a.called = term.And(before, ex.survives(n))
	defer func() { a.called = before }()
	return call()
}

// all returns what was collected.
func (a *arrivals) all() []*Arrival {
	if a == nil {
		return nil
	}
	return a.list
}

// survives is arrivesAt, but ignores panics that nothing can recover from. A
// proof covers no input with one, and leaving them out keeps the formula small.
func (ex *exec) survives(n *node) *term.Term {
	if ex.t.defers == 0 {
		return n.reach
	}
	return ex.arrivesAt(n)
}
