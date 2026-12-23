package scores_test

import (
	"slices"
	"testing"

	"github.com/lordtatty/proofs/examples/scores"
	"github.com/lordtatty/proofs/prove"
)

func TestBestIsOneOfTheScoresAndNoneIsHigher(t *testing.T) {
	prove.ForAll(t, func(all []int) {
		prove.Given(len(all) > 0)

		best := scores.Best(all)

		prove.Check(scores.Contains(all, best))
		for _, score := range all {
			prove.Check(score <= best)
		}
	}, prove.MaxLength(5))
}

func TestAtLeastKeepsExactlyTheScoresOfMinOrMore(t *testing.T) {
	prove.ForAll(t, func(all []int, least int) {
		kept := scores.AtLeast(all, least)

		for _, score := range all {
			if score >= least {
				prove.Check(scores.Contains(kept, score))
			}
		}
		for _, score := range kept {
			prove.Check(score >= least)
			prove.Check(scores.Contains(all, score))
		}
	}, prove.MaxLength(8))
}

func TestReverseSwapsEndsAroundTheMiddle(t *testing.T) {
	prove.ForAll(t, func(all []int) {
		before := slices.Clone(all)

		scores.Reverse(all)

		for i := range all {
			prove.Check(all[i] == before[len(before)-1-i])
		}
	}, prove.MaxLength(8))
}

func TestPodiumIsInOrder(t *testing.T) {
	prove.ForAll(t, func(all [4]int) {
		top := scores.Podium(all)

		prove.Check(top[0] >= top[1])
		prove.Check(top[1] >= top[2])
	})
}
