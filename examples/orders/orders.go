// Package orders changes an order's state as events arrive.
package orders

import (
	"errors"
	"fmt"
)

type Order struct {
	Total, Paid        int
	Shipped, Cancelled bool
}

// Valid reports whether o is in a state an order may be in.
func (o Order) Valid() bool {
	return o.Total > 0 && o.Paid >= 0 && o.Paid <= o.Total &&
		(!o.Shipped || o.Paid == o.Total && !o.Cancelled)
}

// Event is something that happens to an order: Payment, Shipment or
// Cancellation.
type Event interface{ isEvent() }

type Payment struct{ Amount int }
type Shipment struct{}
type Cancellation struct{}

func (Payment) isEvent()      {}
func (Shipment) isEvent()     {}
func (Cancellation) isEvent() {}

var (
	ErrClosed  = errors.New("order is shipped or cancelled")
	ErrNotPaid = errors.New("order isn't paid in full")
)

// AmountError is for a payment that isn't between 1 and what is still owed.
type AmountError struct{ Amount, Owed int }

func (e *AmountError) Error() string {
	return fmt.Sprintf("can't pay %d when %d is owed", e.Amount, e.Owed)
}

// Apply returns o after e, or o unchanged and an error if e isn't allowed.
func Apply(o Order, e Event) (Order, error) {
	if o.Shipped || o.Cancelled {
		return o, ErrClosed
	}
	switch e := e.(type) {
	case Payment:
		owed := o.Total - o.Paid
		if e.Amount < 1 || e.Amount > owed {
			return o, fmt.Errorf("payment refused: %w", &AmountError{e.Amount, owed})
		}
		o.Paid += e.Amount
	case Shipment:
		if o.Paid < o.Total {
			return o, ErrNotPaid
		}
		o.Shipped = true
	case Cancellation:
		o.Cancelled = true
	default:
		return o, fmt.Errorf("unknown event %T", e)
	}
	return o, nil
}
