// Package clamp shows properties with several inputs, calls between
// functions, and a validation function used with provably.Given.
package clamp

// ValidRange reports whether lo..hi is a usable range.
func ValidRange(lo, hi int) bool {
	return lo <= hi
}

// Max returns the larger of a and b.
func Max(a, b int) int {
	if a > b {
		return a
	}
	return b
}

// Min returns the smaller of a and b.
func Min(a, b int) int {
	if a < b {
		return a
	}
	return b
}

// Clamp limits x to the range lo..hi, which must be valid.
func Clamp(x, lo, hi int) int {
	return Min(Max(x, lo), hi)
}
