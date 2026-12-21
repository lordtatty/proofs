package clamp_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/clamp"
	"github.com/lordtatty/go-proof/proof"
)

// Max returns one of its inputs, and nothing smaller than either.
func TestMaxIsAnUpperBound(t *testing.T) {
	proof.ForAll(t, func(a, b int) bool {
		m := clamp.Max(a, b)
		return m >= a && m >= b && (m == a || m == b)
	})
}

// Whenever lo <= hi, the result lies within lo..hi. Clamp documents that
// it needs lo <= hi, so the proof assumes it too.
func TestClampStaysInRange(t *testing.T) {
	proof.ForAll(t, func(x, lo, hi int) bool {
		proof.Assume(lo <= hi)

		c := clamp.Clamp(x, lo, hi)
		return lo <= c && c <= hi
	})
}

// Values already in range are left alone. This one uses a guard clause
// instead of proof.Assume; the two mean the same thing.
func TestClampKeepsValuesInRange(t *testing.T) {
	proof.ForAll(t, func(x, lo, hi int) bool {
		if x < lo || x > hi {
			return true // only in-range values are covered
		}
		return clamp.Clamp(x, lo, hi) == x
	})
}
