package digits_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/digits"
)

// Loops are unrolled, 16 times by default. Limiting n to four digits
// means the loop runs at most four times, so every case is covered.
func TestFourDigitNumbersHaveDigitSumsUpTo36(t *testing.T) {
	provably.ForAll(t, func(n int) bool {
		provably.Given(n >= 0 && n <= 9999)

		return digits.SumDigits(n) <= 36
	})
}

func TestDigitSumIsNeverMoreThanTheNumber(t *testing.T) {
	provably.ForAll(t, func(n int) bool {
		provably.Given(n >= 0 && n <= 9999)

		return digits.SumDigits(n) <= n
	})
}
