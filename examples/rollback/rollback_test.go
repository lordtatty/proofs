package rollback_test

import (
	"errors"
	"testing"

	"github.com/lordtatty/proofs/examples/rollback"
	"github.com/lordtatty/proofs/prove"
)

func TestFailedUpdateChangesNothing(t *testing.T) {
	prove.ForAll(t, func(a rollback.Accounts, amount int) {
		before := a
		err := rollback.Update(&a, rollback.Save(amount))

		if err != nil {
			prove.Check(errors.Is(err, rollback.ErrOverdrawn))
			prove.Check(a == before)
		}
	})
}

func TestUpdateThatPanicsChangesNothing(t *testing.T) {
	prove.ForAll(t, func(a rollback.Accounts, parts int) {
		before := a
		err := rollback.Update(&a, rollback.Split(parts))

		prove.Check((err != nil) == (parts == 0))
		if err != nil {
			prove.Check(a == before)
		}
	})
}
