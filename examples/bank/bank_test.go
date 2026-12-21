package bank_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/bank"
)

func TestTransferNeverCreatesOrLosesMoney(t *testing.T) {
	provably.ForAll(t, func(from, to bank.Account, amount int) bool {
		before := from.Balance + to.Balance
		bank.Transfer(&from, &to, amount)

		return from.Balance+to.Balance == before
	})
}

func TestTransferNeverBreaksTheOverdraftLimit(t *testing.T) {
	provably.ForAll(t, func(from, to bank.Account, amount int) bool {
		provably.Given(from.Valid())
		bank.Transfer(&from, &to, amount)

		return from.Balance >= -from.Overdraft
	})
}

func TestRefusedTransferChangesNothing(t *testing.T) {
	provably.ForAll(t, func(from, to bank.Account, amount int) bool {
		fromBefore, toBefore := from, to
		moved := bank.Transfer(&from, &to, amount)

		return moved || from == fromBefore && to == toBefore
	})
}

func TestPayerCanPayWheneverThereIsOne(t *testing.T) {
	provably.ForAll(t, func(main, savings bank.Account, amount int) bool {
		payer := bank.Payer(&main, &savings, amount)

		return payer == nil || payer.CanPay(amount)
	})
}
