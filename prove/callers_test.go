package prove_test

import (
	"runtime"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

// traced is an error that records where it was made, as many libraries have.
type traced struct {
	text  string
	stack []uintptr
}

func (t *traced) Error() string { return t.text }

func newTraced(text string) error {
	stack := make([]uintptr, 8)
	return &traced{text, stack[:runtime.Callers(2, stack)]}
}

func TestErrorsThatRecordTheirCallers(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(text string, x int8) {
		err := newTraced(text)
		prove.Check(err.Error() == text && err != newTraced(text))
	}, prove.MaxLength(3))
	prove.ForAll(r, func(x int8) {
		stack := [3]uintptr{7, 7, 7}
		n := runtime.Callers(0, stack[:2])
		prove.Check(0 <= n && n <= 2 && stack[2] == 7)
	})
	assert.Empty(t, r.errors)
	assert.Len(t, r.logs, 2)
}

func TestRuleAboutTheCallStack(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x int8) {
		var stack [2]uintptr
		prove.Check(runtime.Callers(0, stack[:]) == 2) // true here, but not if little calls it
	})
	prove.ForAll(r, func(x int8) {
		stack := [2]uintptr{7, 7}
		prove.Check(runtime.Callers(0, stack[:]) == 0 || stack[0] != 7)
	})
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 2)
	for _, e := range r.errors {
		assert.Contains(t, e, "cannot prove")
		assert.Contains(t, e, "the result depends on what called the code, which runtime.Callers finds")
	}
}
