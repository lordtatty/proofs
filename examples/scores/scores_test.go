package scores_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/scores"
	"github.com/lordtatty/proofs/prove"
)

func TestBestIsOneOfTheScoresAndNoneIsHigher(t *testing.T) {
	prove.ForAll(t, func(all []int, i int) bool {
		prove.Given(i >= 0 && i < len(all))

		best := scores.Best(all)
		return scores.Contains(all, best) && all[i] <= best
	}, prove.MaxLength(5))
}

func TestAtLeastKeepsExactlyTheScoresOfMinOrMore(t *testing.T) {
	prove.ForAll(t, func(all []int, least, score int) bool {
		kept := scores.Contains(scores.AtLeast(all, least), score)
		return kept == (score >= least && scores.Contains(all, score))
	}, prove.MaxLength(8))
}

func TestReverseSwapsEndsAroundTheMiddle(t *testing.T) {
	prove.ForAll(t, func(all []int, i int) bool {
		prove.Given(i >= 0 && i < len(all))

		before := all[i]
		scores.Reverse(all)
		return all[len(all)-1-i] == before
	}, prove.MaxLength(8))
}

func TestPodiumIsInOrder(t *testing.T) {
	prove.ForAll(t, func(all [4]int) bool {
		top := scores.Podium(all)

		return top[0] >= top[1] && top[1] >= top[2]
	})
}
