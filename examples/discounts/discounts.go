// Package discounts picks the best of a shop's offers.
package discounts

// Offer returns what is left to pay of a price in pence.
type Offer func(price int) int

// PercentOff takes percent off any price.
func PercentOff(percent int) Offer {
	return func(price int) int { return price - price*percent/100 }
}

// MoneyOff takes off a fixed amount when the price is at least minimum.
func MoneyOff(amount, minimum int) Offer {
	return func(price int) int {
		if price < minimum {
			return price
		}
		return price - amount
	}
}

// Best returns the lowest price that any of offers gives, or price itself if
// there are none.
func Best(price int, offers ...Offer) int {
	best := price
	for _, offer := range offers {
		best = min(best, offer(price))
	}
	return best
}
