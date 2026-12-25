package refute_test

import (
	"math/rand"
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/refute"
	"github.com/lordtatty/proofs/internal/sat"
)

// TestSolvingForOneLiteralAtATime asks one solver about each literal of random problems, with
// more clauses added in between. What it says can't be true must check, all together, and
// each clause learnt must follow from no more than its hints.
func TestSolvingForOneLiteralAtATime(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	counts := map[sat.Result]int{}
	for iter := range 1000 {
		n := 6 + rng.Intn(5)
		s := sat.New()
		for range n {
			s.NewVar()
		}
		var clauses [][]sat.Lit
		var ruledOut []sat.Lit
		for range 6 {
			for range n / 2 {
				var c []sat.Lit
				for range 2 + rng.Intn(3) {
					c = append(c, sat.Lit(rng.Intn(2*n)))
				}
				clauses = append(clauses, c)
				s.AddClause(c...)
			}
			l := sat.Lit(rng.Intn(2 * n))
			got, want := s.SolveIf(l), sat.Unsatisfiable
			if trueTogether(append(slices.Clip(clauses), []sat.Lit{l}), n) {
				want = sat.Satisfiable
			}
			counts[got]++
			require.Equal(t, want, got, "iteration %d: %v if %v", iter, clauses, l)
			if got == sat.Unsatisfiable {
				ruledOut = append(ruledOut, l)
			}
		}
		if len(ruledOut) == 0 {
			continue
		}
		given, learnt := s.Steps()
		require.NoError(t, refute.Flaw(append(given, ruledOut), learnt), "iteration %d", iter)
		require.Empty(t, refute.NotFollowing(s.Hints(), given, learnt), "iteration %d: %v", iter, clauses)
	}
	assert.Greater(t, counts[sat.Satisfiable], 1000)
	assert.Greater(t, counts[sat.Unsatisfiable], 300)
}

func TestHintsThatAreWrongMakeNoDifference(t *testing.T) {
	never := func() bool { return false }
	require.NoError(t, refute.FlawGiven([][]int32{{-1, 0, 1, 2, 3, 77}, {-9}}, never, allFour, [][]sat.Lit{{x.Pos()}, {}}))
	either := [][]sat.Lit{{x.Pos(), y.Pos()}}
	for _, hints := range [][][]int32{{{-1}}, {{0, -1}}, {{-2, -1}, {-1}}, {{0, 0}, {-2}}} { // some say that a lemma follows from itself
		require.EqualError(t, refute.FlawGiven(hints, never, either, [][]sat.Lit{{x.Pos()}, {x.Neg()}}), "refute: lemma 2 (¬x0) doesn't follow")
	}
	r := rand.New(rand.NewSource(2))
	const n = 5
	refuted := 0
	for range 10000 {
		clauses := randomClauses(r, n, 5+r.Intn(20), 3)
		lemmas := append(randomClauses(r, n, r.Intn(6), 2), []sat.Lit{})
		var hints [][]int32
		for range lemmas {
			var steps []int32
			for range r.Intn(12) {
				steps = append(steps, int32(r.Intn(len(clauses)+len(lemmas))-len(lemmas)))
			}
			hints = append(hints, steps)
		}
		if refute.FlawGiven(hints, never, clauses, lemmas) == nil {
			refuted++
			require.False(t, trueTogether(clauses, n), "clauses %v, lemmas %v, hints %v", clauses, lemmas, hints)
		}
	}
	assert.Greater(t, refuted, 1000)
}
