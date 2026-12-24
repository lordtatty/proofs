package symex

import (
	"go/types"
	"maps"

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
	st.before = ex.elements(st.n, st.s, st.elem, st.in.Pos())

	less := st.lessOf(st.n)
	ofTwo := st.comparesConsistently(less)

	// These assumptions must rule no inputs out, or a proof would say nothing
	// about those. They don't, as a consistent ordering always has a sorted
	// order, and code that sorts by any other has gone past a limit by now.
	arrives := ex.arrivesAt(st.n)
	order := st.order(less, stable)
	ex.write(st.n, st.s, term.Int(64, 0), st.arranged(order), st.s.len)
	sorts := st.sorts(order, less, stable)
	if ofTwo {
		sorts = term.And(sorts, st.neverLess(st.lessOf(st.n)))
	}
	ex.out.assume = term.And(ex.out.assume, term.Implies(arrives, sorts))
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
			args := []value{term.Int(64, int64(i)), term.Int(64, int64(j))}
			less[i][j] = ex.asked(n.when(both), st.in, st.less, args, question{
				by:     st.name + " with a less function",
				remedy: "make less true or false for every pair of elements, without panicking",
			})
		}
	}
	return less
}

// question is a function given to code that isn't followed, which may call it any
// number of times to ask for a bool.
type question struct {
	by     string // what calls it, and what it is
	remedy string // for when it panics
}

// asked returns what f gives for args, called where path is reached. It gives up
// if that changes anything, and the call can't be proved where f panics.
func (ex *exec) asked(path *node, in ssa.CallInstruction, f *funcVal, args []value, q question) *term.Term {
	before, saved := maps.Clone(path.mem), ex.out
	outer := ex.t.guessing
	ex.out = outcome{assume: term.True()}
	ex.t.guessing = q.by
	result := ex.calledValue(path, in, f, args)
	ex.t.guessing = outer
	called := ex.out
	ex.out = saved
	ex.out.assume = term.And(ex.out.assume, called.assume)
	ex.out.limits = append(ex.out.limits, called.limits...)
	ex.out.guesses = append(ex.out.guesses, called.guesses...)
	for _, p := range called.panics {
		p.Reason = q.by + " that can panic: " + p.Reason
		p.Remedy = q.remedy
		ex.out.limits = append(ex.out.limits, p)
	}
	if changed(before, path.mem) {
		unsupported(ex.fn, in.Pos(), q.by+" that changes anything")
	}
	if holds, ok := result.(*term.Term); ok {
		return holds
	}
	return term.False() // f is nil, so calling it panics
}

// changed reports whether after holds anything different from before, for
// what before holds and for what never changed until then.
func changed(before, after memory) bool {
	for obj, v := range before {
		if w, ok := after[obj]; !ok || w != v {
			return true
		}
	}
	for obj := range after {
		if _, ok := before[obj]; !ok && obj.fixed != nil {
			return true
		}
	}
	return false
}

// comparesConsistently records that the call can't be proved for inputs where
// less, given the elements in some other order, says anything but what it says
// of those elements in this order. It then reads something else, such as
// another slice or the indexes themselves. Nor can it where less isn't a
// consistent ordering.
//
// Any three elements can come first in the other order, so less is consistent
// if it always is for the first three there. It returns whether less is plainly
// a formula of the two elements it compares.
func (st *sorter) comparesConsistently(less [][]*term.Term) bool {
	ex := st.ex
	shuffle := st.permutation("shuffle")
	moved, isMoved := st.arranged(shuffle), st.isPermutation(shuffle)
	for p := range moved {
		moved[p] = ite(st.exists(p), moved[p], st.before[p])
	}
	shuffled := st.n.when(isMoved)
	ex.write(shuffled, st.s, term.Int(64, 0), moved, term.Int(64, int64(len(moved))))
	lessShuffled := st.lessOf(shuffled)

	ofTwo := isOfTwoElements(lessShuffled, moved, shuffle)
	if !ofTwo {
		ex.limitAt(st.n, term.And(isMoved, differsOnceMoved(shuffle, less, lessShuffled)), Site{
			Pos:    position(ex.fn, st.in.Pos()),
			Reason: st.name + " with a less function that reads more than the two elements it compares",
			Remedy: "compare only the elements at i and j of the slice being sorted",
		})
	}

	names := newChoiceNames(ex.t)
	few := min(3, len(less))
	first := make([][]*term.Term, few)
	for p := range first {
		for q := range few {
			first[p] = append(first[p], names.in(lessShuffled[p][q]))
		}
	}
	ex.limitAt(st.n, all(isMoved, names.same, term.Not(st.isConsistent(first))), Site{
		Pos:    position(ex.fn, st.in.Pos()),
		Reason: st.name + " with a less function that isn't a consistent ordering of these elements",
		Remedy: "make less a strict ordering, such as < rather than <=",
	})
	return ofTwo
}

// differsOnceMoved is whether lessShuffled, of the elements moved by shuffle,
// says anything of two of them that less doesn't.
func differsOnceMoved(shuffle, less, lessShuffled [][]*term.Term) *term.Term {
	differs := term.False()
	for p := range less {
		for q := range less {
			for i := range less {
				for j := range less {
					both := term.And(shuffle[p][i], shuffle[q][j])
					differs = term.Or(differs, term.And(both, term.Not(term.Eq(lessShuffled[p][q], less[i][j]))))
				}
			}
		}
	}
	return differs
}

// isConsistent is whether less is a strict weak ordering of the first
// len(less) elements, those that are real, as sort.Slice needs: no element is
// less than itself, and both less and neither being less pass from one pair to
// the next.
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

// arranged returns the elements put in order: order[p][i] holds when element i
// goes to place p.
func (st *sorter) arranged(order [][]*term.Term) []value {
	after := make([]value, len(st.before))
	for p := range after {
		after[p] = st.before[0]
		for i := range st.before {
			after[p] = ite(order[p][i], st.before[i], after[p])
		}
	}
	return after
}

// order returns unknowns saying which element goes where: order[p][i] holds
// when element i goes to place p. Unless stable, it records that the result
// is down to Go where elements are equal.
func (st *sorter) order(less [][]*term.Term, stable bool) [][]*term.Term {
	ex := st.ex
	order := st.permutation("order")
	if stable {
		return order
	}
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

// sorts is whether order sorts the elements. isSorted alone says it all, but
// that less is consistent, which code that gets here has shown, is slow for
// the solver to work out again.
func (st *sorter) sorts(order, less [][]*term.Term, stable bool) *term.Term {
	return term.And(st.isSorted(order, less, stable), st.isConsistent(less))
}

// neverLess is whether no element is less than one before it, however far. For
// sorted elements that follows from sorts, but is slow to work out too.
func (st *sorter) neverLess(less [][]*term.Term) *term.Term {
	ok := term.True()
	for i := range less {
		for j := range i {
			ok = term.And(ok, term.Implies(st.exists(i), term.Not(less[i][j])))
		}
	}
	return ok
}

// isSorted is whether order puts each real element in exactly one real place,
// with none less than the one before it. If stable, equal elements must also
// keep their order.
func (st *sorter) isSorted(order, less [][]*term.Term, stable bool) *term.Term {
	sorted := st.isPermutation(order)
	for p := 1; p < len(order); p++ {
		for i := range less {
			for j := range less {
				// j goes just before i, so i mustn't be less than j.
				both := term.And(term.And(order[p-1][j], order[p][i]), st.exists(p))
				inOrder := term.Not(less[i][j])
				if stable && j > i {
					inOrder = term.And(inOrder, less[j][i])
				}
				sorted = term.And(sorted, term.Implies(both, inOrder))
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
