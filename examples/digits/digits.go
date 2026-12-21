// Package digits shows loops.
package digits

// SumDigits adds up the decimal digits of n, which must not be negative.
func SumDigits(n int) int {
	sum := 0
	for n > 0 {
		sum += n % 10
		n /= 10
	}
	return sum
}
