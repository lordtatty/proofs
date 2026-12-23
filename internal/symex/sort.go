package symex

import (
	"go/types"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// sortCall models sort.Slice and sort.SliceStable by what Go promises of
// them, rather than by how they sort.
func (ex *exec) sortCall(c modelledCall) (value, bool) {
	switch c.name {
	case "sort.Slice", "sort.SliceStable":
		ex.sortSlice(c, c.name == "sort.SliceStable")
		return nil, true
	}
	return nil, false
}

// sorter sorts one slice, for one call of sort.Slice or sort.SliceStable.
type sorter struct {
	ex     *exec
	n      *node
	in     ssa.CallInstruction
	name   string
	s      *sliceVal
	elem   types.Type
	less   *funcVal
	before []value // the elements, as many as s could have
}

func (st *sorter) unsupported(what string) { unsupported(st.ex.fn, st.in.Pos(), st.name+" "+what) }

// exists is whether element i of the slice is real.
func (st *sorter) exists(i int) *term.Term { return term.Slt(term.Int(64, int64(i)), st.s.len) }

// sortSlice is sort.Slice, or sort.SliceStable if stable: a rearrangement in
// which no element is less than the one before. sort.Slice leaves the order
// of equal elements to an unknown, as Go doesn't promise one.
func (ex *exec) sortSlice(c modelledCall, stable bool) {
	st := &sorter{ex: ex, n: c.n, in: c.in, name: c.name, less: c.args[1].(*funcVal)}
	x := c.args[0].(*interfaceVal)
	if len(x.held) != 1 || !x.isNil.IsFalse() {
		st.unsupported("of anything but a slice")
	}
	slice, ok := x.held[0].typ.Underlying().(*types.Slice)
	if !ok {
		st.unsupported("of anything but a slice")
	}
	st.s, st.elem = x.held[0].val.(*sliceVal), slice.Elem()
	ex.panicAt(st.n, st.less.isNil, st.in.Pos(), "nil pointer dereference")
	st.before = ex.elements(st.n, st.s, st.elem, st.in.Pos())

	less := st.lessOf(st.n)
	st.comparesOnlyElements(less)
	consistent := st.consistent(less)
	order := st.stableOrder(less)
	ex.limitAt(st.n, term.And(consistent, term.Not(st.isSorted(order, less))), Site{
		Pos:    position(ex.fn, st.in.Pos()),
		Reason: "internal error: " + st.name + " found no order to sort these elements in",
		Remedy: "report this as a bug in the prover",
	})
	if !stable {
		order = st.anyOrder(less, consistent)
	}
	after := make([]value, len(st.before))
	for p := range after {
		after[p] = st.before[0]
		for i := range st.before {
			after[p] = ite(order[p][i], st.before[i], after[p])
		}
	}
	ex.write(st.n, st.s, term.Int(64, 0), after, st.s.len)
}

// lessOf returns less(i, j) for each pair of elements, as the slice is at n.
// Where less can panic, the call can't be proved: Go calls it on pairs that
// can't be known in advance.
func (st *sorter) lessOf(n *node) [][]*term.Term {
	ex := st.ex
	less := make([][]*term.Term, len(st.before))
	for i := range less {
		less[i] = make([]*term.Term, len(st.before))
		for j := range less[i] {
			both := term.And(st.exists(i), st.exists(j))
			path := n.when(both)
			saved := ex.out
			ex.out = outcome{assume: term.True()}
			outer := ex.t.guessing
			ex.t.guessing = st.name + " with a less function"
			result := ex.calledValue(path, st.in, st.less, []value{term.Int(64, int64(i)), term.Int(64, int64(j))})
			ex.t.guessing = outer
			called := ex.out
			ex.out = saved
			ex.out.assume = term.And(ex.out.assume, called.assume)
			ex.out.limits = append(ex.out.limits, called.limits...)
			ex.out.guesses = append(ex.out.guesses, called.guesses...)
			for _, p := range called.panics {
				p.Reason = st.name + " with a less function that can panic: " + p.Reason
				p.Remedy = "make less true or false for every pair of elements, without panicking"
				ex.out.limits = append(ex.out.limits, p)
			}
			if changed(n.mem, path.mem) {
				st.unsupported("with a less function that changes anything")
			}
			less[i][j] = term.And(both, result.(*term.Term))
		}
	}
	return less
}

// changed reports whether after holds anything different from before, for
// what before holds.
func changed(before, after memory) bool {
	for obj, v := range before {
		if w, ok := after[obj]; !ok || w != v {
			return true
		}
	}
	return false
}

// comparesOnlyElements records that the call can't be proved for inputs where
// less, given the elements in some other order, says anything but what it says
// of those elements in this order. It then reads something else, such as
// another slice or the indexes themselves.
func (st *sorter) comparesOnlyElements(less [][]*term.Term) {
	ex := st.ex
	shuffle := st.permutation("shuffle")
	shuffled := st.n.when(term.True())
	moved := make([]value, len(st.before))
	for p := range moved {
		moved[p] = st.before[0]
		for i := range st.before {
			moved[p] = ite(shuffle[p][i], st.before[i], moved[p])
		}
	}
	ex.write(shuffled, st.s, term.Int(64, 0), moved, st.s.len)
	lessShuffled := st.lessOf(shuffled)
	differs := term.False()
	for p := range moved {
		for q := range moved {
			for i := range st.before {
				for j := range st.before {
					both := term.And(shuffle[p][i], shuffle[q][j])
					differs = term.Or(differs, term.And(both, term.Not(term.Eq(lessShuffled[p][q], less[i][j]))))
				}
			}
		}
	}
	ex.limitAt(st.n, term.And(st.isPermutation(shuffle), differs), Site{
		Pos:    position(ex.fn, st.in.Pos()),
		Reason: st.name + " with a less function that reads more than the two elements it compares",
		Remedy: "compare only the elements at i and j of the slice being sorted",
	})
}

// consistent is isConsistent, recording that the call can't be proved where
// less isn't consistent.
func (st *sorter) consistent(less [][]*term.Term) *term.Term {
	ok := st.isConsistent(less)
	st.ex.limitAt(st.n, term.Not(ok), Site{
		Pos:    position(st.ex.fn, st.in.Pos()),
		Reason: st.name + " with a less function that isn't a consistent ordering of these elements",
		Remedy: "make less a strict ordering, such as < rather than <=",
	})
	return ok
}

// isConsistent is whether less is a strict weak ordering of the real
// elements, as sort.Slice needs: no element is less than itself, and both
// less and neither being less pass from one pair to the next.
func (st *sorter) isConsistent(less [][]*term.Term) *term.Term {
	ok := term.True()
	for i := range less {
		ok = term.And(ok, term.Implies(st.exists(i), term.Not(less[i][i])))
		for j := range less {
			for k := range less {
				all := term.And(st.exists(i), term.And(st.exists(j), st.exists(k)))
				passes := term.Implies(term.And(less[i][j], less[j][k]), less[i][k])
				same := term.Implies(term.And(equivalent(less, i, j), equivalent(less, j, k)), equivalent(less, i, k))
				ok = term.And(ok, term.Implies(all, term.And(passes, same)))
			}
		}
	}
	return ok
}

// equivalent is whether neither of elements i and j is less than the other.
func equivalent(less [][]*term.Term, i, j int) *term.Term {
	return term.And(term.Not(less[i][j]), term.Not(less[j][i]))
}

// stableOrder returns which element goes where when equal elements keep their
// order: order[p][i] holds when element i goes to place p. Element i goes
// after every element less than it, and every equal one before it.
func (st *sorter) stableOrder(less [][]*term.Term) [][]*term.Term {
	order := make([][]*term.Term, len(less))
	for p := range order {
		order[p] = make([]*term.Term, len(less))
	}
	for i := range less {
		place := term.Int(64, 0)
		for j := range less {
			before := less[j][i]
			if j < i {
				before = term.Or(before, equivalent(less, i, j))
			}
			place = term.Ite(term.And(st.exists(j), before), term.Add(place, term.Int(64, 1)), place)
		}
		for p := range order {
			order[p][i] = term.And(st.exists(i), term.Eq(place, term.Int(64, int64(p))))
		}
	}
	return order
}

// anyOrder returns which element goes where when equal elements may end in
// any order: order[p][i] holds when element i goes to place p. Where less is a
// consistent ordering, the places are unknowns that the assumptions keep in
// order, and the stable order shows there always are some.
func (st *sorter) anyOrder(less [][]*term.Term, consistent *term.Term) [][]*term.Term {
	ex := st.ex
	order := st.permutation("order")
	ex.out.assume = term.And(ex.out.assume, term.Implies(term.And(ex.arrivesAt(st.n), consistent), st.isSorted(order, less)))
	equal := term.False()
	for i := range less {
		for j := range i {
			equal = term.Or(equal, term.And(term.And(st.exists(i), st.exists(j)), equivalent(less, i, j)))
		}
	}
	ex.out.guesses = append(ex.out.guesses, Site{
		When:   term.And(st.n.reach, equal),
		Pos:    position(ex.fn, st.in.Pos()),
		Reason: "the result depends on the order " + st.name + " leaves equal elements in, which Go doesn't promise",
		Remedy: "use sort.SliceStable, or make the result the same for every order",
	})
	return order
}

// isSorted is whether order puts each real element in exactly one real place,
// with none less than the one before it.
func (st *sorter) isSorted(order, less [][]*term.Term) *term.Term {
	sorted := st.isPermutation(order)
	for p := 1; p < len(order); p++ {
		for i := range less {
			for j := range less {
				// j goes just before i, so i mustn't be less than j.
				both := term.And(term.And(order[p-1][j], order[p][i]), st.exists(p))
				sorted = term.And(sorted, term.Implies(both, term.Not(less[i][j])))
			}
		}
	}
	return sorted
}

// permutation returns unknowns saying which element goes where:
// order[p][i] holds when element i goes to place p.
func (st *sorter) permutation(name string) [][]*term.Term {
	order := make([][]*term.Term, len(st.before))
	for p := range order {
		order[p] = make([]*term.Term, len(st.before))
		for i := range order[p] {
			order[p][i] = term.And(term.And(st.exists(p), st.exists(i)), st.ex.t.unknown(name))
		}
	}
	return order
}

// isPermutation is whether each real place has exactly one element, and each
// real element exactly one place.
func (st *sorter) isPermutation(order [][]*term.Term) *term.Term {
	ok := term.True()
	for p := range order {
		ok = term.And(ok, term.Implies(st.exists(p), exactlyOne(order[p])))
		column := make([]*term.Term, len(order))
		for q := range order {
			column[q] = order[q][p]
		}
		ok = term.And(ok, term.Implies(st.exists(p), exactlyOne(column)))
	}
	return ok
}

// exactlyOne is whether exactly one of conds holds.
func exactlyOne(conds []*term.Term) *term.Term {
	one, more := term.False(), term.False()
	for _, c := range conds {
		more = term.Or(more, term.And(one, c))
		one = term.Or(one, c)
	}
	return term.And(one, term.Not(more))
}
