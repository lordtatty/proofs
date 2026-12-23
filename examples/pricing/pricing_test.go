package pricing_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/pricing"
	"github.com/lordtatty/proofs/prove"
)

// The proof reads through ValidQty and ValidPrice. If someone loosens
// them later, it is checked again against the new limits.
func TestTotalIsPositiveForValidOrders(t *testing.T) {
	prove.ForAll(t, func(qty, unitPrice int) {
		prove.Given(pricing.ValidQty(qty))
		prove.Given(pricing.ValidPrice(unitPrice))

		prove.Check(pricing.Total(qty, unitPrice) > 0)
	})
}
