//go:build demo

package split_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/split"
	"github.com/lordtatty/go-proof/proof"
)

// Forgetting to validate the bill: with no people, Share divides by zero.
// Run it with:
//
//	go test -tags demo ./examples/split
func TestNobodyPaysMoreThanTheWholeBillWithoutValidation(t *testing.T) {
	proof.ForAll(t, func(total, people int) bool {
		proof.Given(total >= 0)

		return split.Share(total, people) <= total
	})
}
