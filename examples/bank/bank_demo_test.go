//go:build demo

package bank_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/bank"
)

// Forgetting that Payer returns nil when neither account can pay. Run it
// with:
//
//	go test -tags demo ./examples/bank
func TestPayerCanAlwaysPay(t *testing.T) {
	provably.ForAll(t, func(main, savings bank.Account, amount int) bool {
		provably.Given(main.Valid() && savings.Valid() && amount > 0)

		return bank.Payer(&main, &savings, amount).CanPay(amount)
	})
}
