package split_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/split"
)

func TestNobodyPaysMoreThanTheWholeBill(t *testing.T) {
	provably.ForAll(t, func(total, people int) bool {
		provably.Given(split.ValidBill(total, people))

		return split.Share(total, people) <= total
	})
}

func TestLeftoverIsLessThanOnePennyEach(t *testing.T) {
	provably.ForAll(t, func(total, people int) bool {
		provably.Given(split.ValidBill(total, people))

		left := split.Leftover(total, people)
		return left >= 0 && left < people
	})
}
