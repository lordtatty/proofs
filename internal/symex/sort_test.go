package symex_test

import (
	"fmt"
	"slices"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// The proofs here show that sort.Slice always has an answer to choose, for any
// less that is a consistent ordering, so that a proof can't pass by having
// none.

// TestEveryConsistentOrderingHasASortedOrder proves, for up to 8 elements,
// that adding one more to some that can be sorted leaves some that can be: it
// goes just before the first that it is less than. It is then less than all
// that follow too, which is proved first, so that leaves one case for each
// place it can go.
func TestEveryConsistentOrderingHasASortedOrder(t *testing.T) {
	t.Parallel()
	for n := 1; n <= 8; n++ {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			t.Parallel()
			less := unknowns("less", n)
			fewer := make([][]*term.Term, n-1)
			for i := range fewer {
				fewer[i] = less[i][:n-1]
			}
			order := unknowns("order", n-1)
			sorted := symex.SortsStably(order, fewer, term.Int(64, int64(n-1)))
			consistent := symex.IsConsistent(less, term.Int(64, int64(n)))

			isLess := lessThanEach(order, less[n-1])
			allAfter := term.True()
			for p := range n - 2 {
				allAfter = term.And(allAfter, term.Implies(isLess[p], isLess[p+1]))
			}
			requireNever(t, sorted, consistent, term.Not(allAfter))
			for place := range n {
				goesHere := term.True()
				for p, is := range isLess {
					if p < place {
						is = term.Not(is)
					}
					goesHere = term.And(goesHere, is)
				}
				more := symex.SortsStably(withOneMore(order, place), less, term.Int(64, int64(n)))
				requireNever(t, sorted, consistent, goesHere, term.Not(more))
			}
		})
	}
}

// TestSortingShorterSlicesIsPossible proves the same outright, for any length
// up to the room there is.
func TestSortingShorterSlicesIsPossible(t *testing.T) {
	t.Parallel()
	const most = 5
	less := unknowns("less", most)
	length := term.Var("length", term.BV(64))
	requireNever(t, term.Ule(length, term.Int(64, most)), symex.IsConsistent(less, length),
		term.Not(symex.SortsStably(stableOrder(less, length), less, length)))
}

func requireNever(t *testing.T, conds ...*term.Term) {
	t.Helper()
	_, found, err := solve.Check(time.Now().Add(60*time.Second), conds...)
	require.NoError(t, err)
	require.False(t, found, "some consistent ordering has no sorted order")
}

// unknowns returns n rows of n bools that may be anything.
func unknowns(name string, n int) [][]*term.Term {
	rows := make([][]*term.Term, n)
	for i := range rows {
		for j := range n {
			rows[i] = append(rows[i], term.Var(fmt.Sprintf("%s%d_%d", name, i, j), term.Bool))
		}
	}
	return rows
}

// lessThanEach returns whether another element is less than the one at each
// place, where less[i] is whether it is less than element i.
func lessThanEach(order [][]*term.Term, less []*term.Term) []*term.Term {
	var isLess []*term.Term
	for _, here := range order {
		is := term.False()
		for i := range order {
			is = term.Or(is, term.And(here[i], less[i]))
		}
		isLess = append(isLess, is)
	}
	return isLess
}

// withOneMore returns order with another element put in at place, and those
// from there on moved up.
func withOneMore(order [][]*term.Term, place int) [][]*term.Term {
	newRow := make([]*term.Term, len(order)+1)
	for i := range order {
		newRow[i] = term.False()
	}
	newRow[len(order)] = term.True()

	var more [][]*term.Term
	for _, row := range order {
		more = append(more, append(slices.Clone(row), term.False()))
	}
	return slices.Insert(more, place, newRow)
}

// stableOrder returns which element goes where when equal elements keep their
// order: order[p][i] holds when element i goes to place p. Element i goes
// after every element less than it, and every equal one before it.
func stableOrder(less [][]*term.Term, length *term.Term) [][]*term.Term {
	exists := func(i int) *term.Term { return term.Slt(term.Int(64, int64(i)), length) }
	order := make([][]*term.Term, len(less))
	for p := range order {
		order[p] = make([]*term.Term, len(less))
	}
	for i := range less {
		place := term.Int(64, 0)
		for j := range less {
			before := less[j][i]
			if j < i {
				before = term.Not(less[i][j])
			}
			place = term.Ite(term.And(exists(j), before), term.Add(place, term.Int(64, 1)), place)
		}
		for p := range order {
			order[p][i] = term.And(exists(i), term.Eq(place, term.Int(64, int64(p))))
		}
	}
	return order
}
