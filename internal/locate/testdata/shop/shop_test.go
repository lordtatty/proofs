package shop_test

import (
	"testing"

	"github.com/lordtatty/proofs/internal/locate/testdata/shop"
	"github.com/lordtatty/proofs/internal/locate/testdata/shop/rules"
	"github.com/lordtatty/proofs/prove"
)

func TestFair(t *testing.T) {
	prove.ForAll(t, func(qty int) bool { return rules.Fair(qty) || shop.Price(qty) == shop.Free }) // fair
}
