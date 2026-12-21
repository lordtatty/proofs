//go:build demo

package pricing_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/pricing"
	"github.com/lordtatty/go-proof/proof"
)

// Without the validation limits, a big enough order overflows and the
// total goes negative. Run it with:
//
//	go test -tags demo ./examples/pricing
func TestTotalIsPositiveForAnyPositiveOrder(t *testing.T) {
	proof.ForAll(t, func(qty, unitPrice int) bool {
		proof.Given(qty > 0)
		proof.Given(unitPrice > 0)

		return pricing.Total(qty, unitPrice) > 0
	})
}
