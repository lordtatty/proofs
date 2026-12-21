package bugs_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
)

// proves runs two proofs of the same rule, as subtests so that go test -v
// shows how long each takes. The one for the bug must fail, saying want. The
// one for the fixed version must pass. A bug may break several proofs, such as
// those for each row of a table.
func proves(t *testing.T, want string, bug, fixed func(testing.TB)) {
	t.Run("bug", func(t *testing.T) {
		failures := prooftest.FailuresOf(t, bug)
		if assert.NotEmpty(t, failures) {
			assert.Contains(t, failures[0], want)
		}
	})
	t.Run("fixed", func(t *testing.T) { fixed(t) })
}
