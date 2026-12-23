package orders_test

import (
	"errors"
	"testing"

	"github.com/lordtatty/proofs/examples/orders"
	"github.com/lordtatty/proofs/prove"
)

// event picks one of the events. A property can't take an interface, so these
// take what is needed to make one.
func event(kind uint8, amount int) orders.Event {
	switch kind {
	case 0:
		return orders.Shipment{}
	case 1:
		return orders.Cancellation{}
	}
	return orders.Payment{Amount: amount}
}

func TestNoEventBreaksAValidOrder(t *testing.T) {
	prove.ForAll(t, func(o orders.Order, kind uint8, amount int) {
		prove.Given(o.Valid())

		after, _ := orders.Apply(o, event(kind, amount))

		prove.Check(after.Valid())
	})
}

func TestRefusedEventChangesNothing(t *testing.T) {
	prove.ForAll(t, func(o orders.Order, kind uint8, amount int) {
		after, err := orders.Apply(o, event(kind, amount))

		if err != nil {
			prove.Check(after == o)
		}
	})
}

func TestAmountErrorSaysWhatIsOwed(t *testing.T) {
	prove.ForAll(t, func(o orders.Order, amount int) {
		prove.Given(o.Valid() && !o.Shipped && !o.Cancelled)

		_, err := orders.Apply(o, orders.Payment{Amount: amount})

		if err != nil {
			var refused *orders.AmountError
			prove.Check(errors.As(err, &refused))
			prove.Check(refused.Amount == amount)
			prove.Check(refused.Owed == o.Total-o.Paid)
		}
	})
}
