//go:build demo

package digits_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/digits"
	"github.com/lordtatty/proofs/prove"
)

// Here loops are only unrolled 3 times, but a four-digit n goes round 4
// times. ForAll says it cannot prove this rather than passing, and shows
// an input that needs more. Run it with:
//
//	go test -tags demo ./examples/digits
func TestFourDigitNumbersWithTooFewIterations(t *testing.T) {
	prove.ForAll(t, func(n int) {
		prove.Given(n >= 0 && n <= 9999)

		prove.Check(digits.SumDigits(n) <= 36)
	}, prove.MaxIterations(3))
}
