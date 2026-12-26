package prove_test

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/sync/errgroup"

	"github.com/lordtatty/proofs/prove"
)

// racySum adds in two goroutines at once.
func racySum(a, b int) int {
	total := 0
	var g errgroup.Group
	g.Go(func() error { total += a; return nil })
	g.Go(func() error { total += b; return nil })
	_ = g.Wait()
	return total
}

func racySumIf(add bool, a, b int) int {
	if !add {
		return 0
	}
	return racySum(a, b)
}

func TestRaceBeforeUnsupportedCodeIsNamed(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a, b int) {
		if racySum(a, b) != a+b {
			_ = alwaysUnsupported()
		}
	})
	prove.ForAll(r, func(a, b int) { prove.Check(racySum(a, b)+alwaysUnsupported() == a+b+1) })
	prove.ForAll(r, func(add bool, a, b int) { // it only happens for some inputs
		sum := racySumIf(add, a, b)
		prove.Check(alwaysUnsupported() == 1 || sum == 0)
	})
	prove.ForAll(r, func(a, b int) { // so does this, two calls down
		if a > b {
			a = racySumIf(a > 5, a, b)
		}
		prove.Check(channelIfZero(a) == a)
	})

	require.Len(t, r.errors, 4)
	for _, e := range r.errors {
		assert.Contains(t, e, "race_test.go:18:22: this uses a variable that the goroutine started at race_test.go:17 may be using at the same time")
		assert.NotContains(t, e, "unsupported")
	}
}

func TestUnsupportedCodeWithNoRaceBeforeItIsNamed(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a, b int) { // before the race
		n := alwaysUnsupported()
		prove.Check(racySum(a, b) == n)
	})
	prove.ForAll(r, func(a, b int) { // the race can't happen
		prove.Given(a < b)
		sum := racySumIf(a > b, a, b)
		prove.Check(alwaysUnsupported() == sum)
	})

	require.Len(t, r.errors, 2)
	assert.Contains(t, r.errors[0], "unsupported: channels")
	assert.Contains(t, r.errors[1], "unsupported: channels")
}
