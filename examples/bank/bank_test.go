package bank_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/bank"
	"github.com/lordtatty/proofs/prove"
)

func TestTransferNeverCreatesOrLosesMoney(t *testing.T) {
	prove.ForAll(t, func(from, to bank.Account, amount int) {
		before := from.Balance + to.Balance

		bank.Transfer(&from, &to, amount)

		prove.Check(from.Balance+to.Balance == before)
	})
}

func TestTransferNeverBreaksTheOverdraftLimit(t *testing.T) {
	prove.ForAll(t, func(from, to bank.Account, amount int) {
		prove.Given(from.Valid())

		bank.Transfer(&from, &to, amount)

		prove.Check(from.Balance >= -from.Overdraft)
	})
}

func TestRefusedTransferChangesNothing(t *testing.T) {
	prove.ForAll(t, func(from, to bank.Account, amount int) {
		fromBefore, toBefore := from, to

		moved := bank.Transfer(&from, &to, amount)

		if !moved {
			prove.Check(from == fromBefore)
			prove.Check(to == toBefore)
		}
	})
}

func TestPayerCanPayWheneverThereIsOne(t *testing.T) {
	prove.ForAll(t, func(main, savings bank.Account, amount int) {
		payer := bank.Payer(&main, &savings, amount)

		if payer != nil {
			prove.Check(payer.CanPay(amount))
		}
	})
}
