// Package scores shows slices and arrays: working with a player's scores.
package scores

// Best returns the highest score. There must be at least one.
func Best(scores []int) int {
	best := scores[0]
	for _, s := range scores[1:] {
		if s > best {
			best = s
		}
	}
	return best
}

// Contains reports whether want is one of the scores.
func Contains(scores []int, want int) bool {
	for _, s := range scores {
		if s == want {
			return true
		}
	}
	return false
}

// AtLeast returns the scores of min or more, in order.
func AtLeast(scores []int, least int) []int {
	var kept []int
	for _, s := range scores {
		if s >= least {
			kept = append(kept, s)
		}
	}
	return kept
}

// With returns the scores with one more at the end. The result may share
// memory with scores, as append's does.
func With(scores []int, extra int) []int {
	return append(scores, extra)
}

// Reverse puts the scores in the opposite order.
func Reverse(scores []int) {
	for i, j := 0, len(scores)-1; i < j; i, j = i+1, j-1 {
		scores[i], scores[j] = scores[j], scores[i]
	}
}

// Podium returns the top three of four scores, highest first.
func Podium(scores [4]int) [3]int {
	for i := range scores {
		for j := i + 1; j < len(scores); j++ {
			if scores[j] > scores[i] {
				scores[i], scores[j] = scores[j], scores[i]
			}
		}
	}
	return [3]int{scores[0], scores[1], scores[2]}
}
