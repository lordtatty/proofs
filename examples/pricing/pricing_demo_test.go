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
		return !(qty > 0 && unitPrice > 0) || pricing.Total(qty, unitPrice) > 0
	})
}
