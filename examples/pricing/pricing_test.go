package pricing_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/pricing"
	"github.com/lordtatty/go-proof/proof"
)

// The proof reads through ValidQty and ValidPrice. If someone loosens
// them later, it is checked again against the new limits.
func TestTotalIsPositiveForValidOrders(t *testing.T) {
	proof.ForAll(t, func(qty, unitPrice int) bool {
		proof.Given(pricing.ValidQty(qty))
		proof.Given(pricing.ValidPrice(unitPrice))

		return pricing.Total(qty, unitPrice) > 0
	})
}
