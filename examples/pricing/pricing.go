// Package pricing shows a realistic bug: integer overflow in business logic.
package pricing

// Total returns the cost of qty items at unitPrice pence each.
func Total(qty, unitPrice int) int {
	return qty * unitPrice
}
