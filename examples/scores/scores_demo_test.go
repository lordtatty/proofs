//go:build demo

package scores_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/scores"
	"github.com/lordtatty/go-proof/proof"
)

// Forgetting that a player may have no scores. Run these with:
//
//	go test -tags demo ./examples/scores
func TestBestIsOneOfTheScoresEvenWithNone(t *testing.T) {
	proof.ForAll(t, func(all []int) bool {
		proof.Given(len(all) <= 5)

		return scores.Contains(all, scores.Best(all))
	})
}

// Forgetting to limit the length: slices past the maximum aren't covered.
func TestBestIsOneOfTheScoresHoweverMany(t *testing.T) {
	proof.ForAll(t, func(all []int) bool {
		proof.Given(len(all) > 0)

		return scores.Contains(all, scores.Best(all))
	}, proof.MaxLength(4))
}

// Forgetting that append may reuse memory: adding a second score to the
// same slice can change the first result.
func TestEachResultKeepsItsOwnExtraScore(t *testing.T) {
	proof.ForAll(t, func(all []int) bool {
		proof.Given(len(all) <= 3)

		first := scores.With(all, 1)
		scores.With(all, 2)
		return first[len(all)] == 1
	})
}
