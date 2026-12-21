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

// Whenever lo <= hi, the result lies within lo..hi.
//
// "!(lo <= hi) || ..." reads as "if lo <= hi then ...": a precondition.
// Cases where it doesn't hold are excused.
func TestClampStaysInRange(t *testing.T) {
	proof.ForAll(t, func(x, lo, hi int) bool {
		c := clamp.Clamp(x, lo, hi)
		return !(lo <= hi) || (lo <= c && c <= hi)
	})
}

// Values already in range are left alone.
func TestClampKeepsValuesInRange(t *testing.T) {
	proof.ForAll(t, func(x, lo, hi int) bool {
		return !(lo <= x && x <= hi) || clamp.Clamp(x, lo, hi) == x
	})
}
