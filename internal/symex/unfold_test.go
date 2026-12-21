package symex_test

import (
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/go-proof/internal/symex"
)

const unrollSrc = `package p

func Count(n int) (s int) {
	for i := 0; i < n; i++ {
		s += i
	}
	return s
}

func Grid(n int) (s int) {
	for i := 0; i < n; i++ {
		for j := range n {
			s += j
		}
	}
	return s
}
`

func TestUnrollingAgainGivesTheSameSteps(t *testing.T) {
	fn := build(t, unrollSrc).Func("Grid")

	first := symex.Unroll(fn, 3)

	for range 50 {
		assert.Equal(t, first, symex.Unroll(fn, 3))
	}
}

func TestLoopIsCopiedOncePerRoundAndCanEndAfterAny(t *testing.T) {
	// given a loop
	fn := build(t, unrollSrc).Func("Count")

	// when unrolled twice
	got := symex.Unroll(fn, 2)

	// then a third round is given up on
	assert.Equal(t, symex.Unrolled{
		Steps: []string{"entry", "for.loop 0", "for.body 0", "for.loop 1", "for.done", "for.body 1"},
		Before: map[string][]string{
			"for.loop 0": {"entry"},
			"for.body 0": {"for.loop 0"},
			"for.loop 1": {"for.body 0"},
			"for.body 1": {"for.loop 1"},
			"for.done":   {"for.loop 0", "for.loop 1"},
		},
		GivenUp: []string{"for.body 1"},
	}, got)
}

func TestInnerLoopStartsAgainInEachRoundOfTheOuter(t *testing.T) {
	got := symex.Unroll(build(t, unrollSrc).Func("Grid"), 2)

	assert.Equal(t, []string{"for.body 1"}, got.Before["rangeint.body 1 0"])
	assert.Equal(t, []string{"rangeint.body 1 0"}, got.Before["rangeint.body 1 1"])
	assert.Equal(t, []string{"for.loop 0", "for.loop 1"}, got.Before["for.done"])
	assert.ElementsMatch(t, []string{"rangeint.body 0 1", "rangeint.body 1 1", "rangeint.done 1"}, got.GivenUp)
}

func TestEveryStepComesAfterThoseThatLeadToIt(t *testing.T) {
	got := symex.Unroll(build(t, unrollSrc).Func("Grid"), 3)

	for i, step := range got.Steps {
		for _, before := range got.Before[step] {
			assert.Contains(t, got.Steps[:i], before, "leads to %s", step)
		}
	}
	assert.Len(t, slices.Compact(slices.Sorted(slices.Values(got.Steps))), len(got.Steps), "steps repeat")
}
