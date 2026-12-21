// Package bank shows structs and pointers: moving money between accounts.
package bank

// Account is a bank account, in pence. Overdraft is how far below zero its
// balance may go.
type Account struct {
	Balance, Overdraft int
}

const most = 1_000_000_000

// Valid reports whether the account is within the bank's limits.
func (a Account) Valid() bool {
	return a.Overdraft >= 0 && a.Overdraft <= most &&
		a.Balance >= -a.Overdraft && a.Balance <= most
}

// CanPay reports whether the account can pay out amount.
func (a Account) CanPay(amount int) bool {
	return amount > 0 && amount <= a.Balance+a.Overdraft
}

// Transfer moves amount between accounts, and reports whether it did.
func Transfer(from, to *Account, amount int) bool {
	if !from.CanPay(amount) {
		return false
	}
	from.Balance -= amount
	to.Balance += amount
	return true
}

// Payer returns the first account that can pay amount, or nil if neither can.
func Payer(main, savings *Account, amount int) *Account {
	if main.CanPay(amount) {
		return main
	}
	if savings.CanPay(amount) {
		return savings
	}
	return nil
}
