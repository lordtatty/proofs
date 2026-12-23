//go:build demo

package split_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/split"
	"github.com/lordtatty/proofs/prove"
)

// Forgetting to validate the bill: with no people, Share divides by zero.
// Run it with:
//
//	go test -tags demo ./examples/split
func TestNobodyPaysMoreThanTheWholeBillWithoutValidation(t *testing.T) {
	prove.ForAll(t, func(total, people int) {
		prove.Given(total >= 0)

		prove.Check(split.Share(total, people) <= total)
	})
}
