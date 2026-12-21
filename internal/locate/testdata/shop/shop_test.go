package shop_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/internal/locate/testdata/shop"
	"github.com/lordtatty/provably/internal/locate/testdata/shop/rules"
)

func TestFair(t *testing.T) {
	provably.ForAll(t, func(qty int) bool { return rules.Fair(qty) || shop.Price(qty) == shop.Free }) // fair
}
