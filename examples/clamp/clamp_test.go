package clamp_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/clamp"
	"github.com/lordtatty/proofs/prove"
)

func TestMaxIsOneOfItsInputsAndNoSmallerThanEither(t *testing.T) {
	prove.ForAll(t, func(a, b int) bool {
		m := clamp.Max(a, b)
		return m >= a && m >= b && (m == a || m == b)
	})
}

func TestClampStaysWithinAValidRange(t *testing.T) {
	prove.ForAll(t, func(x, lo, hi int) bool {
		prove.Given(clamp.ValidRange(lo, hi))

		c := clamp.Clamp(x, lo, hi)
		return lo <= c && c <= hi
	})
}

// This one uses a guard clause instead of prove.Given. The two mean the
// same thing; pick whichever reads better.
func TestClampLeavesInRangeValuesAlone(t *testing.T) {
	prove.ForAll(t, func(x, lo, hi int) bool {
		if x < lo || x > hi {
			return true // only in-range values are covered
		}
		return clamp.Clamp(x, lo, hi) == x
	})
}
