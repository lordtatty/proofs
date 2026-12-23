//go:build demo

package scores_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/scores"
	"github.com/lordtatty/proofs/prove"
)

// Forgetting that a player may have no scores. Run these with:
//
//	go test -tags demo ./examples/scores
func TestBestIsOneOfTheScoresEvenWithNone(t *testing.T) {
	prove.ForAll(t, func(all []int) {
		prove.Check(scores.Contains(all, scores.Best(all)))
	}, prove.MaxLength(5))
}

// Forgetting to say how long the slices can be. Add prove.MaxLength to see it
// pass, for lengths up to that.
func TestBestIsOneOfTheScoresHoweverMany(t *testing.T) {
	prove.ForAll(t, func(all []int) {
		prove.Given(len(all) > 0)

		prove.Check(scores.Contains(all, scores.Best(all)))
	})
}

// Forgetting that append may reuse memory: adding a second score to the
// same slice can change the first result.
func TestEachResultKeepsItsOwnExtraScore(t *testing.T) {
	prove.ForAll(t, func(all []int) {
		first := scores.With(all, 1)
		scores.With(all, 2)
		prove.Check(first[len(all)] == 1)
	}, prove.MaxLength(3))
}
