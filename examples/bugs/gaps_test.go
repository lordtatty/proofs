package bugs_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
)

// These have bugs that prove can't see yet, and why. One that starts to
// fail is ready to move in with the others.
var gaps = map[string]struct {
	why   string
	prove func(testing.TB)
}{}

func TestGapsAreReported(t *testing.T) {
	for name, gap := range gaps {
		t.Run(name, func(t *testing.T) {
			failures := prooftest.FailuresOf(t, gap.prove)
			if assert.NotEmpty(t, failures) {
				assert.Contains(t, failures[0], gap.why)
			}
		})
	}
}
