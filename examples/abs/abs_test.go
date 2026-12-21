package abs_test

import (
	"math"
	"testing"

	"github.com/lordtatty/go-proof/examples/abs"
	"github.com/lordtatty/go-proof/proof"
)

// A normal unit test. It passes, and so would a thousand more like it.
func TestAbsExamples(t *testing.T) {
	for _, x := range []int{-5, 0, 7, math.MaxInt} {
		if got := abs.Abs(x); got < 0 {
			t.Errorf("Abs(%d) = %d", x, got)
		}
	}
}

// Abs(x) and Abs(-x) agree for every int, even the awkward one.
func TestAbsIsSymmetric(t *testing.T) {
	proof.ForAll(t, func(x int) bool {
		return abs.Abs(x) == abs.Abs(-x)
	})
}

// Abs never returns a negative number, except for math.MinInt, which the
// property leaves out openly. (See abs_demo_test.go for what happens
// without that exception.)
func TestAbsNonNegativeExceptMinInt(t *testing.T) {
	proof.ForAll(t, func(x int) bool {
		proof.Assume(x != math.MinInt)

		return abs.Abs(x) >= 0
	})
}
