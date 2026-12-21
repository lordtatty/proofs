//go:build demo

package bank_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/bank"
	"github.com/lordtatty/proofs/prove"
)

// Forgetting that Payer returns nil when neither account can pay. Run it
// with:
//
//	go test -tags demo ./examples/bank
func TestPayerCanAlwaysPay(t *testing.T) {
	prove.ForAll(t, func(main, savings bank.Account, amount int) bool {
		prove.Given(main.Valid() && savings.Valid() && amount > 0)

		return bank.Payer(&main, &savings, amount).CanPay(amount)
	})
}
