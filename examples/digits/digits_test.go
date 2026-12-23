package digits_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/digits"
	"github.com/lordtatty/proofs/prove"
)

// Loops are unrolled, 16 times by default. Limiting n to four digits
// means the loop runs at most four times, so every case is covered.
func TestFourDigitNumbersHaveDigitSumsUpTo36(t *testing.T) {
	prove.ForAll(t, func(n int) {
		prove.Given(n >= 0 && n <= 9999)

		prove.Check(digits.SumDigits(n) <= 36)
	})
}

func TestDigitSumIsNeverMoreThanTheNumber(t *testing.T) {
	prove.ForAll(t, func(n int) {
		prove.Given(n >= 0 && n <= 9999)

		prove.Check(digits.SumDigits(n) <= n)
	})
}
