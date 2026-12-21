package scores_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/scores"
	"github.com/lordtatty/go-proof/proof"
)

func TestBestIsOneOfTheScoresAndNoneIsHigher(t *testing.T) {
	proof.ForAll(t, func(all []int, i int) bool {
		proof.Given(len(all) <= 5)
		proof.Given(i >= 0 && i < len(all))

		best := scores.Best(all)
		return scores.Contains(all, best) && all[i] <= best
	})
}

func TestAtLeastKeepsExactlyTheScoresOfMinOrMore(t *testing.T) {
	proof.ForAll(t, func(all []int, min, score int) bool {
		proof.Given(len(all) <= 3)

		kept := scores.Contains(scores.AtLeast(all, min), score)
		return kept == (score >= min && scores.Contains(all, score))
	})
}

func TestReverseSwapsEndsAroundTheMiddle(t *testing.T) {
	proof.ForAll(t, func(all []int, i int) bool {
		proof.Given(len(all) <= 6)
		proof.Given(i >= 0 && i < len(all))

		before := all[i]
		scores.Reverse(all)
		return all[len(all)-1-i] == before
	})
}

func TestPodiumIsInOrder(t *testing.T) {
	proof.ForAll(t, func(all [4]int) bool {
		top := scores.Podium(all)

		return top[0] >= top[1] && top[1] >= top[2]
	})
}
