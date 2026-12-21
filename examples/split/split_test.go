package split_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/split"
	"github.com/lordtatty/go-proof/proof"
)

func TestNobodyPaysMoreThanTheWholeBill(t *testing.T) {
	proof.ForAll(t, func(total, people int) bool {
		proof.Given(split.ValidBill(total, people))

		return split.Share(total, people) <= total
	})
}

func TestLeftoverIsLessThanOnePennyEach(t *testing.T) {
	proof.ForAll(t, func(total, people int) bool {
		proof.Given(split.ValidBill(total, people))

		left := split.Leftover(total, people)
		return left >= 0 && left < people
	})
}
