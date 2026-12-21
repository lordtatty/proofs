//go:build demo

package pricing_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/pricing"
)

// Without the validation limits, a big enough order overflows and the
// total goes negative. Run it with:
//
//	go test -tags demo ./examples/pricing
func TestTotalIsPositiveForAnyPositiveOrder(t *testing.T) {
	provably.ForAll(t, func(qty, unitPrice int) bool {
		provably.Given(qty > 0)
		provably.Given(unitPrice > 0)

		return pricing.Total(qty, unitPrice) > 0
	})
}
