package orders_test

import (
	"errors"
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/orders"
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
	provably.ForAll(t, func(o orders.Order, kind uint8, amount int) bool {
		provably.Given(o.Valid())

		after, _ := orders.Apply(o, event(kind, amount))
		return after.Valid()
	})
}

func TestRefusedEventChangesNothing(t *testing.T) {
	provably.ForAll(t, func(o orders.Order, kind uint8, amount int) bool {
		after, err := orders.Apply(o, event(kind, amount))
		return err == nil || after == o
	})
}

func TestAmountErrorSaysWhatIsOwed(t *testing.T) {
	provably.ForAll(t, func(o orders.Order, amount int) bool {
		provably.Given(o.Valid() && !o.Shipped && !o.Cancelled)

		_, err := orders.Apply(o, orders.Payment{Amount: amount})
		var refused *orders.AmountError
		if errors.As(err, &refused) {
			return refused.Amount == amount && refused.Owed == o.Total-o.Paid
		}
		return err == nil
	})
}
