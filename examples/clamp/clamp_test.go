package clamp_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/clamp"
	"github.com/lordtatty/go-proof/proof"
)

func TestMaxIsOneOfItsInputsAndNoSmallerThanEither(t *testing.T) {
	proof.ForAll(t, func(a, b int) bool {
		m := clamp.Max(a, b)
		return m >= a && m >= b && (m == a || m == b)
	})
}

func TestClampStaysWithinAValidRange(t *testing.T) {
	proof.ForAll(t, func(x, lo, hi int) bool {
		proof.Given(clamp.ValidRange(lo, hi))

		c := clamp.Clamp(x, lo, hi)
		return lo <= c && c <= hi
	})
}

// This one uses a guard clause instead of proof.Given. The two mean the
// same thing; pick whichever reads better.
func TestClampLeavesInRangeValuesAlone(t *testing.T) {
	proof.ForAll(t, func(x, lo, hi int) bool {
		if x < lo || x > hi {
			return true // only in-range values are covered
		}
		return clamp.Clamp(x, lo, hi) == x
	})
}
