// Package split shows division: splitting a bill between people.
package split

// ValidBill reports whether a bill of total pence can be split between
// people.
func ValidBill(total, people int) bool {
	return total >= 0 && total <= 1_000_000 && people >= 1 && people <= 50
}

// Share is what each person pays, rounded down.
func Share(total, people int) int {
	return total / people
}

// Leftover is what remains after everyone pays their share.
func Leftover(total, people int) int {
	return total % people
}
