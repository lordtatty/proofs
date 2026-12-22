package refute_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/internal/refute"
	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/prove"
)

// Package prove relies on the code proved here, so a bug in it could hide itself.
// These add to the ordinary tests, and don't replace any. Each proof has a
// twin with a mistake in it, which must be found.

// satisfiedBy reports whether every clause has a literal that is true when
// each variable v is set to bit v of assignment.
func satisfiedBy(clauses [][]sat.Lit, assignment int) bool {
	for _, c := range clauses {
		some := false
		for _, l := range c {
			if (assignment>>int(l.Var())&1 == 1) != l.IsNeg() {
				some = true
			}
		}
		if !some {
			return false
		}
	}
	return true
}

// Larger sets of clauses, or any clause with two literals, take longer than
// a minute to prove.
func TestProofUnitClausesThatPropagationContradictsHaveNoSolution(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(a, b, c sat.Lit) bool {
		prove.Given(a >= 0 && a < 4 && b >= 0 && b < 4 && c >= 0 && c < 4) // two variables
		clauses := [][]sat.Lit{{a}, {b}, {c}}
		return !refute.Contradicts(clauses) || !anySolution(clauses)
	})
}

// anySolution reports whether some setting of the first two variables makes
// every clause true.
func anySolution(clauses [][]sat.Lit) bool {
	for assignment := range 4 {
		if satisfiedBy(clauses, assignment) {
			return true
		}
	}
	return false
}

// brokenContradicts says two unit clauses contradict when they share a
// variable, whatever their signs.
func brokenContradicts(clauses [][]sat.Lit) bool {
	for i := range clauses {
		for j := i + 1; j < len(clauses); j++ {
			if clauses[i][0].Var() == clauses[j][0].Var() {
				return true
			}
		}
	}
	return false
}

func TestBrokenTwinContradictsThatIgnoresSigns(t *testing.T) {
	t.Parallel()
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(a, b, c sat.Lit) bool {
			prove.Given(a >= 0 && a < 4 && b >= 0 && b < 4 && c >= 0 && c < 4)
			clauses := [][]sat.Lit{{a}, {b}, {c}}
			return !brokenContradicts(clauses) || !anySolution(clauses)
		})
	})
	assert.Equal(t, []string{"counterexample: a = x0, b = x0, c = x0"}, failures)
}
