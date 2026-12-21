//go:build demo

package split_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/split"
)

// Forgetting to validate the bill: with no people, Share divides by zero.
// Run it with:
//
//	go test -tags demo ./examples/split
func TestNobodyPaysMoreThanTheWholeBillWithoutValidation(t *testing.T) {
	provably.ForAll(t, func(total, people int) bool {
		provably.Given(total >= 0)

		return split.Share(total, people) <= total
	})
}
