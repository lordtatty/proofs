//go:build demo

package pricing_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/pricing"
	"github.com/lordtatty/go-proof/proof"
)

// Without limits, a large enough order overflows and the total goes
// negative. Run it with:
//
//	go test -tags demo ./examples/pricing
func TestTotalIsPositive(t *testing.T) {
	proof.ForAll(t, func(qty, unitPrice int) bool {
		proof.Assume(qty > 0)
		proof.Assume(unitPrice > 0)

		return pricing.Total(qty, unitPrice) > 0
	})
}
