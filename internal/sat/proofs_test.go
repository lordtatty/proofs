package sat_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/internal/prooftest"
	"github.com/lordtatty/provably/internal/sat"
)

// Provably relies on the code proved here, so a bug in it could hide itself.
// These add to the ordinary tests, and don't replace any. Each proof has a
// twin with a mistake in it, which must be found.

// Doubling overflows for variables from 1<<62 up. No solver gets that far.
func validVar(v sat.Var) bool { return v >= 0 && v < 1<<62 }

func TestProofLiteralsKeepTheirVariableAndSign(t *testing.T) {
	provably.ForAll(t, func(v sat.Var) bool {
		provably.Given(validVar(v))
		return v.Pos().Var() == v && !v.Pos().IsNeg() &&
			v.Neg().Var() == v && v.Neg().IsNeg()
	})
}

func TestProofNotSwapsTheSignAndNothingElse(t *testing.T) {
	provably.ForAll(t, func(l sat.Lit) bool {
		return l.Not().Var() == l.Var() && l.Not().IsNeg() != l.IsNeg() && l.Not().Not() == l
	})
}

func TestBrokenTwinLiteralsOfVariablesThatAreTooLarge(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		provably.ForAll(t, func(v sat.Var) bool { return v.Pos().Var() == v })
	})
	assert.Equal(t, []string{"counterexample: v = 4611686018427387904"}, failures)
}

func brokenNot(l sat.Lit) sat.Lit { return l + 1 } // wrong for negative literals

func TestBrokenTwinNotThatAddsOne(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		provably.ForAll(t, func(l sat.Lit) bool {
			provably.Given(l >= 0)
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
	provably.ForAll(t, func(k, i int) bool {
		provably.Given(k >= 1 && k <= 4)
		size := 1<<k - 1
		provably.Given(i >= 0 && i < size)
		return sat.Luby(size-1) == 1<<(k-1) && sat.Luby(size+i) == sat.Luby(i)
	}, provably.MaxIterations(5)) // any fewer and it says "cannot prove"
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
		provably.ForAll(t, func(k, i int) bool {
			provably.Given(k >= 1 && k <= 4)
			size := 1<<k - 1
			provably.Given(i >= 0 && i < size)
			return brokenLuby(size-1) == 1<<(k-1) && brokenLuby(size+i) == brokenLuby(i)
		}, provably.MaxIterations(5))
	})
	assert.Equal(t, []string{"counterexample: k = 1, i = 0"}, failures)
}
