package clamp_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/clamp"
	"github.com/lordtatty/proofs/prove"
)

func TestMaxIsOneOfItsInputsAndNoSmallerThanEither(t *testing.T) {
	prove.ForAll(t, func(a, b int) {
		larger := clamp.Max(a, b)

		prove.Check(larger >= a)
		prove.Check(larger >= b)
		prove.Check(larger == a || larger == b)
	})
}

func TestClampStaysWithinAValidRange(t *testing.T) {
	prove.ForAll(t, func(x, lo, hi int) {
		prove.Given(clamp.ValidRange(lo, hi))

		clamped := clamp.Clamp(x, lo, hi)
		prove.Check(clamped >= lo)
		prove.Check(clamped <= hi)
	})
}

// This one puts its check in an if instead of using prove.Given. The two mean
// the same thing; pick whichever reads better.
func TestClampLeavesInRangeValuesAlone(t *testing.T) {
	prove.ForAll(t, func(x, lo, hi int) {
		if lo <= x && x <= hi {
			prove.Check(clamp.Clamp(x, lo, hi) == x)
		}
	})
}
