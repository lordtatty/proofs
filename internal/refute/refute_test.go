package refute_test

import (
	"math/rand"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/refute"
	"github.com/lordtatty/proofs/internal/sat"
)

var x, y, z = sat.Var(0), sat.Var(1), sat.Var(2)

// Every way of setting x and y breaks one of these.
var allFour = [][]sat.Lit{
	{x.Pos(), y.Pos()}, {x.Pos(), y.Neg()}, {x.Neg(), y.Pos()}, {x.Neg(), y.Neg()},
}

func TestClausesThatContradictThemselvesNeedNoLemmas(t *testing.T) {
	assert.NoError(t, refute.Flaw([][]sat.Lit{{x.Pos()}, {x.Neg()}}, nil))
	assert.NoError(t, refute.Flaw([][]sat.Lit{{}}, nil))
	assert.NoError(t, refute.Flaw([][]sat.Lit{{x.Pos(), x.Pos()}, {x.Neg(), y.Pos()}, {y.Neg(), y.Neg()}}, nil))
	assert.NoError(t, refute.Flaw([][]sat.Lit{{y.Neg()}, {x.Neg(), x.Neg(), y.Pos()}, {x.Pos(), z.Pos()}, {x.Pos(), z.Neg()}}, nil))
}

func TestLemmasThatEachFollowReachAContradiction(t *testing.T) {
	assert.NoError(t, refute.Flaw(allFour, [][]sat.Lit{{x.Pos()}}))
	assert.NoError(t, refute.Flaw(allFour, [][]sat.Lit{{x.Pos()}, {}}))
}

func TestWithoutEnoughLemmasThereIsNoContradiction(t *testing.T) {
	require.EqualError(t, refute.Flaw(allFour, nil), "refute: the last step doesn't reach a contradiction")
	assert.EqualError(t, refute.Flaw([][]sat.Lit{{x.Pos()}}, nil), "refute: the last step doesn't reach a contradiction")
}

func TestALemmaThatDoesNotFollowIsAFlaw(t *testing.T) {
	clauses := [][]sat.Lit{{x.Pos(), y.Pos()}}
	require.EqualError(t, refute.Flaw(clauses, [][]sat.Lit{{x.Pos()}, {}}), "refute: lemma 2 () doesn't follow")
	assert.EqualError(t, refute.Flaw(clauses, [][]sat.Lit{{x.Pos()}, {x.Neg()}, {}}), "refute: lemma 2 (¬x0) doesn't follow")
}

func TestALemmaNothingDependsOnIsNotChecked(t *testing.T) {
	assert.NoError(t, refute.Flaw(allFour, [][]sat.Lit{{z.Pos()}, {x.Pos()}, {}}))
}

// trueTogether reports, by trying every assignment of the first n variables,
// whether the clauses can all be true.
func trueTogether(clauses [][]sat.Lit, n int) bool {
	for bits := 0; bits < 1<<n; bits++ {
		all := true
		for _, c := range clauses {
			some := false
			for _, l := range c {
				some = some || (bits>>l.Var()&1 == 1) != l.IsNeg()
			}
			all = all && some
		}
		if all {
			return true
		}
	}
	return false
}

func randomClauses(r *rand.Rand, n, count, maxLen int) [][]sat.Lit {
	var cs [][]sat.Lit
	for range count {
		var c []sat.Lit
		for range r.Intn(maxLen + 1) {
			l := sat.Var(r.Intn(n)).Pos()
			if r.Intn(2) == 0 {
				l = l.Not()
			}
			c = append(c, l)
		}
		cs = append(cs, c)
	}
	return cs
}

func TestClausesThatCanAllBeTrueAreNeverRefuted(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	const n = 6
	refuted := 0
	for range 30000 {
		clauses := randomClauses(r, n, 5+r.Intn(25), 3)
		lemmas := append(randomClauses(r, n, r.Intn(8), 3), []sat.Lit{})
		if refute.Flaw(clauses, lemmas) == nil {
			refuted++
			require.False(t, trueTogether(clauses, n), "clauses %v, lemmas %v", clauses, lemmas)
		}
	}
	assert.Greater(t, refuted, 3000)
}

func TestRefutationThatThereIsNoTimeToCheckIsNotAccepted(t *testing.T) {
	lemmas := [][]sat.Lit{{x.Pos()}, {}}
	for allowed := 0; ; allowed++ { // how many times late says no before it says yes, once
		asked := 0
		err := refute.FlawUnless(func() bool { asked++; return asked == allowed+1 }, allFour, lemmas)
		if asked <= allowed {
			require.NoError(t, err)
			assert.Greater(t, allowed, len(allFour)+len(lemmas))
			return
		}
		require.ErrorIs(t, err, refute.ErrLate)
	}
}
