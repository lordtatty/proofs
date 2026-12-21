// Package abs is the classic example: an absolute-value function with a
// bug that unit tests almost never catch.
package abs

// Abs returns the absolute value of x.
//
// It has a famous edge case: for the most negative int, -x overflows back
// to x itself, so Abs returns a negative number.
func Abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}
