package abs_test

import (
	"math"
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/abs"
)

// A normal unit test. It passes, and so would a thousand more like it.
func TestAbsExamples(t *testing.T) {
	for _, x := range []int{-5, 0, 7, math.MaxInt} {
		if got := abs.Abs(x); got < 0 {
			t.Errorf("Abs(%d) = %d", x, got)
		}
	}
}

func TestAbsIsTheSameForXAndMinusX(t *testing.T) {
	provably.ForAll(t, func(x int) bool {
		return abs.Abs(x) == abs.Abs(-x)
	})
}

// math.MinInt is left out openly. See abs_demo_test.go for what happens
// without that.
func TestAbsIsNeverNegativeExceptForMinInt(t *testing.T) {
	provably.ForAll(t, func(x int) bool {
		provably.Given(x != math.MinInt)

		return abs.Abs(x) >= 0
	})
}
