package split_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/split"
	"github.com/lordtatty/proofs/prove"
)

func TestNobodyPaysMoreThanTheWholeBill(t *testing.T) {
	prove.ForAll(t, func(total, people int) bool {
		prove.Given(split.ValidBill(total, people))

		return split.Share(total, people) <= total
	})
}

func TestLeftoverIsLessThanOnePennyEach(t *testing.T) {
	prove.ForAll(t, func(total, people int) bool {
		prove.Given(split.ValidBill(total, people))

		left := split.Leftover(total, people)
		return left >= 0 && left < people
	})
}
