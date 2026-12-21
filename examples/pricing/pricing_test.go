package pricing_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/pricing"
	"github.com/lordtatty/go-proof/proof"
)

// With realistic limits on the inputs (up to a million items, each up to
// ten million pounds), a positive order always has a positive total.
func TestTotalIsPositiveWithinLimits(t *testing.T) {
	proof.ForAll(t, func(qty, unitPrice int) bool {
		proof.Assume(qty > 0 && qty <= 1_000_000)
		proof.Assume(unitPrice > 0 && unitPrice <= 1_000_000_000)

		return pricing.Total(qty, unitPrice) > 0
	})
}
