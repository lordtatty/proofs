// Package stock keeps count of what is in a warehouse.
package stock

import (
	"errors"
	"fmt"
)

var (
	ErrQuantity = errors.New("quantity must be at least 1")
	ErrShort    = errors.New("not enough in stock")
)

// Reserve takes everything in order out of stock, or nothing if it returns an
// error.
func Reserve(stock, order map[string]int) error {
	for item, quantity := range order {
		if quantity < 1 {
			return fmt.Errorf("%s: %w", item, ErrQuantity)
		}
		if quantity > stock[item] {
			return fmt.Errorf("%s: %w", item, ErrShort)
		}
	}
	for item, quantity := range order {
		stock[item] -= quantity
	}
	return nil
}
