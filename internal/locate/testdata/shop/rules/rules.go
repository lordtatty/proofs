package rules

import "github.com/lordtatty/provably/internal/locate/testdata/shop"

func Fair(qty int) bool { return shop.Price(qty) < 100 }
