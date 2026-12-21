// Package pricing shows a realistic bug, integer overflow in business
// logic, and how the app's own validation makes it provably safe.
package pricing

// ValidQty reports whether qty is an acceptable order quantity.
func ValidQty(qty int) bool {
	return qty > 0 && qty <= 1_000_000
}

// ValidPrice reports whether unitPrice, in pence, is an acceptable price.
func ValidPrice(unitPrice int) bool {
	return unitPrice > 0 && unitPrice <= 1_000_000_000
}

// Total returns the cost of qty items at unitPrice pence each.
func Total(qty, unitPrice int) int {
	return qty * unitPrice
}
