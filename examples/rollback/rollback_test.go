package rollback_test

import (
	"errors"
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/rollback"
)

func TestFailedUpdateChangesNothing(t *testing.T) {
	provably.ForAll(t, func(a rollback.Accounts, amount int) bool {
		before := a
		err := rollback.Update(&a, rollback.Save(amount))
		return err == nil || errors.Is(err, rollback.ErrOverdrawn) && a == before
	})
}

func TestUpdateThatPanicsChangesNothing(t *testing.T) {
	provably.ForAll(t, func(a rollback.Accounts, parts int) bool {
		before := a
		err := rollback.Update(&a, rollback.Split(parts))
		return (err != nil) == (parts == 0) && (err == nil || a == before)
	})
}
