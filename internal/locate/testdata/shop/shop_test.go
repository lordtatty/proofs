package shop_test

import (
	"testing"

	"github.com/lordtatty/go-proof/internal/locate/testdata/shop"
	"github.com/lordtatty/go-proof/internal/locate/testdata/shop/rules"
	"github.com/lordtatty/go-proof/proof"
)

func TestFair(t *testing.T) {
	proof.ForAll(t, func(qty int) bool { return rules.Fair(qty) || shop.Price(qty) == shop.Free }) // fair
}
