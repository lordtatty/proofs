package stock_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/stock"
	"github.com/lordtatty/proofs/prove"
)

// Go visits a map in a different order each time. These are proved for every
// order that it could choose.

func TestReserveTakesEverythingOrNothing(t *testing.T) {
	prove.ForAll(t, func(inStock, order map[string]int, item string) bool {
		before := inStock[item]
		err := stock.Reserve(inStock, order)
		if err != nil {
			return inStock[item] == before
		}
		return inStock[item] == before-order[item]
	}, prove.MaxLength(2))
}

func TestReserveNeverLeavesLessThanNothing(t *testing.T) {
	prove.ForAll(t, func(inStock, order map[string]int, item string) bool {
		prove.Given(inStock[item] >= 0)

		_ = stock.Reserve(inStock, order)
		return inStock[item] >= 0
	}, prove.MaxLength(2))
}
