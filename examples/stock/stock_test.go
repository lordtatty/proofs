package stock_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/stock"
)

// Go visits a map in a different order each time. These are proved for every
// order that it could choose.

func TestReserveTakesEverythingOrNothing(t *testing.T) {
	provably.ForAll(t, func(inStock, order map[string]int, item string) bool {
		before := inStock[item]
		err := stock.Reserve(inStock, order)
		if err != nil {
			return inStock[item] == before
		}
		return inStock[item] == before-order[item]
	}, provably.MaxLength(2))
}

func TestReserveNeverLeavesLessThanNothing(t *testing.T) {
	provably.ForAll(t, func(inStock, order map[string]int, item string) bool {
		provably.Given(inStock[item] >= 0)

		_ = stock.Reserve(inStock, order)
		return inStock[item] >= 0
	}, provably.MaxLength(2))
}
