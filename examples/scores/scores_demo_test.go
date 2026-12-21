//go:build demo

package scores_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/scores"
)

// Forgetting that a player may have no scores. Run these with:
//
//	go test -tags demo ./examples/scores
func TestBestIsOneOfTheScoresEvenWithNone(t *testing.T) {
	provably.ForAll(t, func(all []int) bool {
		return scores.Contains(all, scores.Best(all))
	}, provably.MaxLength(5))
}

// Forgetting to say how long the slices can be. Add provably.MaxLength to see it
// pass, for lengths up to that.
func TestBestIsOneOfTheScoresHoweverMany(t *testing.T) {
	provably.ForAll(t, func(all []int) bool {
		provably.Given(len(all) > 0)

		return scores.Contains(all, scores.Best(all))
	})
}

// Forgetting that append may reuse memory: adding a second score to the
// same slice can change the first result.
func TestEachResultKeepsItsOwnExtraScore(t *testing.T) {
	provably.ForAll(t, func(all []int) bool {
		first := scores.With(all, 1)
		scores.With(all, 2)
		return first[len(all)] == 1
	}, provably.MaxLength(3))
}
