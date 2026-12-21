// Package rollback undoes changes that don't work out.
package rollback

import (
	"errors"
	"fmt"
)

// Accounts holds two balances in pence.
type Accounts struct{ Current, Savings int }

var ErrOverdrawn = errors.New("not enough money")

// Update makes change to a. If change returns an error or panics, it puts a
// back as it was and returns an error.
func Update(a *Accounts, change func(*Accounts) error) (err error) {
	before := *a
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("change failed: %v", r)
		}
		if err != nil {
			*a = before
		}
	}()
	return change(a)
}

// Save moves amount from the current account to savings.
func Save(amount int) func(*Accounts) error {
	return func(a *Accounts) error {
		a.Current -= amount
		a.Savings += amount
		if a.Current < 0 {
			return ErrOverdrawn
		}
		return nil
	}
}

// Split shares savings into parts, and keeps one of them. It panics if parts
// is 0.
func Split(parts int) func(*Accounts) error {
	return func(a *Accounts) error {
		a.Current = 0
		a.Savings /= parts
		return nil
	}
}
