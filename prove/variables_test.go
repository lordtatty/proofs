package prove_test

import (
	"regexp"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

func TestWhetherATestIsRunningIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool { return !testing.Testing() })
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "testing.Testing, as code that calls it may do something else outside tests")
	}
}

type options struct{ retries int }

func newOptions() (*options, func(int)) {
	s := &options{retries: 3}
	return s, func(n int) { s.retries = n }
}

func sameTwice() (all, some []int) {
	all = []int{1, 2, 3}
	return all, all[:1]
}

func twoLists() (one, other []int) { return []int{1}, []int{2} }

// Each pair is made by one call. The second of the first two can change the
// first.
var (
	config, setRetries = newOptions()
	every, firstFew    = sameTwice()
	kept, changed      = twoLists()
)

// Never called, but it could be.
func changesVariables() {
	setRetries(5)
	firstFew[0] = 5
	changed[0] = 5
}

func TestPackageLevelVariablesThatAreMadeTogether(t *testing.T) {
	_ = changesVariables
	cases := map[string]struct {
		attempt func(r testing.TB)
		says    string
	}{
		"with a function that changes it": {func(r testing.TB) {
			prove.ForAll(r, func(x int) bool { return config.retries == 3 })
		}, "package-level variable config, which a function made along with it may change"},
		"with a slice of the same array": {func(r testing.TB) {
			prove.ForAll(r, func(x int) bool { return every[0] == 1 })
		}, "package-level variable every, which other code may change"},
	}
	for name, c := range cases {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			c.attempt(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], c.says)
			}
		})
	}
	prove.ForAll(t, func(x int) bool { return kept[0] == 1 })
}

func TestTablesFilledInAsTheProgramStarts(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(text string) { // which looks up each character in a table that package regexp fills in
		prove.Check(len(regexp.QuoteMeta(text)) >= len(text))
	}, prove.MaxLength(2))
}
