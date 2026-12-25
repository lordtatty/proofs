package sat_test

import (
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/prove"
)

// Package prove relies on the code proved here, so a bug in it could hide itself.
// These add to the ordinary tests, and don't replace any. Each proof has a
// twin with a mistake in it, which must be found.

// Doubling overflows for variables from 1<<62 up. No solver gets that far.
func validVar(v sat.Var) bool { return v >= 0 && v < 1<<62 }

func TestProofLiteralsKeepTheirVariableAndSign(t *testing.T) {
	prove.ForAll(t, func(v sat.Var) bool {
		prove.Given(validVar(v))
		return v.Pos().Var() == v && !v.Pos().IsNeg() &&
			v.Neg().Var() == v && v.Neg().IsNeg()
	})
}

func TestProofNotSwapsTheSignAndNothingElse(t *testing.T) {
	prove.ForAll(t, func(l sat.Lit) bool {
		return l.Not().Var() == l.Var() && l.Not().IsNeg() != l.IsNeg() && l.Not().Not() == l
	})
}

func TestBrokenTwinLiteralsOfVariablesThatAreTooLarge(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(v sat.Var) bool { return v.Pos().Var() == v })
	})
	assert.Equal(t, []string{"counterexample: v = 4611686018427387904"}, failures)
}

func brokenNot(l sat.Lit) sat.Lit { return l + 1 } // wrong for negative literals

func TestBrokenTwinNotThatAddsOne(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(l sat.Lit) bool {
			prove.Given(l >= 0)
			return brokenNot(l).Var() == l.Var()
		})
	})
	assert.Equal(t, []string{"counterexample: l = ¬x0"}, failures)
}

// The Luby sequence is built in rounds. Round k has 1<<k - 1 places: the last
// holds 1<<(k-1), and what follows starts by repeating the round. That settles
// every place, here for the first 30. More rounds take much longer to prove.

func TestProofLubyFollowsItsDefinition(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(k, i int) bool {
		prove.Given(k >= 1 && k <= 4)
		size := 1<<k - 1
		prove.Given(i >= 0 && i < size)
		return sat.Luby(size-1) == 1<<(k-1) && sat.Luby(size+i) == sat.Luby(i)
	}, prove.MaxIterations(5)) // any fewer and it says "cannot prove"
}

func brokenLuby(i int) int {
	size, seq := 1, 0
	for size < i+1 {
		seq++
		size = 2*size + 1
	}
	x := i
	for size-1 != x {
		size = (size - 1) >> 1
		x %= size // and seq-- is missing
	}
	return 1 << seq
}

func TestBrokenTwinLubyThatNeverShrinks(t *testing.T) {
	t.Parallel()
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(k, i int) bool {
			prove.Given(k >= 1 && k <= 4)
			size := 1<<k - 1
			prove.Given(i >= 0 && i < size)
			return brokenLuby(size-1) == 1<<(k-1) && brokenLuby(size+i) == brokenLuby(i)
		}, prove.MaxIterations(5))
	})
	if assert.Len(t, failures, 1) { // a busy computer may not find the simplest in time
		assert.Contains(t, failures[0], "counterexample: k = ")
	}
}

// twoVars returns a solver with variables x0 and x1.
func twoVars() *sat.Solver {
	s := sat.New()
	s.NewVar()
	s.NewVar()
	return s
}

func TestProofAClauseOfKnownVariablesIsKeptAsGiven(t *testing.T) {
	prove.ForAll(t, func(a, b sat.Lit) bool {
		prove.Given(a >= 0 && a < 4 && b >= 0 && b < 4)
		s := twoVars()
		s.AddClause(a, b)
		given, _ := s.Steps()
		return len(given) == 1 && slices.Equal(given[0], []sat.Lit{a, b})
	})
}

func TestBrokenTwinClauseOfAVariableThatDoesntExist(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(a sat.Lit) bool {
			prove.Given(a >= 0 && a < 6)
			twoVars().AddClause(a)
			return true
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Regexp(t, `^panics with a = x2: panic at sat\.go:\d+:\d+$`, failures[0])
	}
}

// The solver tries the most active variable first, which it takes from a heap.
// These prove the heap for three variables, however active each one is.

func TestProofHeapGivesEachVariableOnceMostActiveFirst(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(a, b, c int8) {
		activity := []float64{float64(a), float64(b), float64(c)}
		heap := sat.HeapOf(activity)
		x, y, z := heap.RemoveMax(), heap.RemoveMax(), heap.RemoveMax()
		prove.Check(x != y && y != z && x != z)
		prove.Check(activity[x] >= activity[y] && activity[y] >= activity[z])
		prove.Check(!heap.Contains(x) && !heap.Contains(y) && !heap.Contains(z))
	})
}

// Which place in the heap variable 2 rises from depends on the activities.
func TestProofHeapGivesAVariableRaisedAboveTheRestFirst(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(a, b, c, raised int8) {
		prove.Given(raised > a && raised > b && raised > c)
		heap := sat.HeapOf([]float64{float64(a), float64(b), float64(c)})
		heap.Raise(2, float64(raised))
		prove.Check(heap.RemoveMax() == 2)
	})
}

func TestBrokenTwinHeapThatIsNotToldOfARaise(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(raised int8) bool {
			prove.Given(raised >= 0)
			activity := []float64{2, 1, 0}
			heap := sat.HeapOf(activity)
			activity[2] = float64(raised)
			return activity[heap.RemoveMax()] >= activity[2]
		})
	})
	assert.Equal(t, []string{"counterexample: raised = 3"}, failures)
}
