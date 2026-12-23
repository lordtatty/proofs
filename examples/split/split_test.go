package split_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/split"
	"github.com/lordtatty/proofs/prove"
)

func TestNobodyPaysMoreThanTheWholeBill(t *testing.T) {
	prove.ForAll(t, func(total, people int) {
		prove.Given(split.ValidBill(total, people))

		prove.Check(split.Share(total, people) <= total)
	})
}

func TestLeftoverIsLessThanOnePennyEach(t *testing.T) {
	prove.ForAll(t, func(total, people int) {
		prove.Given(split.ValidBill(total, people))

		left := split.Leftover(total, people)
		prove.Check(left >= 0)
		prove.Check(left < people)
	})
}
