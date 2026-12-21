package stock_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/stock"
	"github.com/lordtatty/go-proof/proof"
)

// Go visits a map in a different order each time. These are proved for every
// order that it could choose.

func TestReserveTakesEverythingOrNothing(t *testing.T) {
	proof.ForAll(t, func(inStock, order map[string]int, item string) bool {
		before := inStock[item]
		err := stock.Reserve(inStock, order)
		if err != nil {
			return inStock[item] == before
		}
		return inStock[item] == before-order[item]
	}, proof.MaxLength(2))
}

func TestReserveNeverLeavesLessThanNothing(t *testing.T) {
	proof.ForAll(t, func(inStock, order map[string]int, item string) bool {
		proof.Given(inStock[item] >= 0)

		_ = stock.Reserve(inStock, order)
		return inStock[item] >= 0
	}, proof.MaxLength(2))
}
