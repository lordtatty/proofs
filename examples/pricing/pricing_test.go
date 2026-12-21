package pricing_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/pricing"
)

// The proof reads through ValidQty and ValidPrice. If someone loosens
// them later, it is checked again against the new limits.
func TestTotalIsPositiveForValidOrders(t *testing.T) {
	provably.ForAll(t, func(qty, unitPrice int) bool {
		provably.Given(pricing.ValidQty(qty))
		provably.Given(pricing.ValidPrice(unitPrice))

		return pricing.Total(qty, unitPrice) > 0
	})
}
