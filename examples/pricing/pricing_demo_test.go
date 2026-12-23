//go:build demo

package pricing_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/pricing"
	"github.com/lordtatty/proofs/prove"
)

// Without the validation limits, a big enough order overflows and the
// total goes negative. Run it with:
//
//	go test -tags demo ./examples/pricing
func TestTotalIsPositiveForAnyPositiveOrder(t *testing.T) {
	prove.ForAll(t, func(qty, unitPrice int) {
		prove.Given(qty > 0)
		prove.Given(unitPrice > 0)

		prove.Check(pricing.Total(qty, unitPrice) > 0)
	})
}
