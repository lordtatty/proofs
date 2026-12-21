// Package clamp shows properties with several inputs and a precondition.
package clamp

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

// Clamp limits x to the range lo..hi. It assumes lo <= hi.
func Clamp(x, lo, hi int) int {
	return Min(Max(x, lo), hi)
}
