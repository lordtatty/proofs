package bugs_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/go-proof/internal/prooftest"
)

// proves runs two proofs of the same rule, as subtests so that go test -v
// shows how long each takes. The one for the bug must fail, saying want. The
// one for the fixed version must pass.
func proves(t *testing.T, want string, bug, fixed func(testing.TB)) {
	t.Run("bug", func(t *testing.T) {
		failures := prooftest.FailuresOf(t, bug)
		if assert.Len(t, failures, 1) {
			assert.Contains(t, failures[0], want)
		}
	})
	t.Run("fixed", func(t *testing.T) { fixed(t) })
}
