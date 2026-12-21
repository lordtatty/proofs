package bugs_test

import (
	"fmt"
	"slices"
	"sort"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/prove"
)

type account struct{ Balance int }

type secret struct{ code int }

// These have bugs that prove can't see yet, and why. One that starts to
// fail is ready to move in with the others.
var gaps = map[string]struct {
	why   string
	prove func(testing.TB)
}{
	"formatted keys clash": {"type unsafe.Pointer", func(t testing.TB) {
		prove.ForAll(t, func(a, b, c, d string) bool {
			return a == c || fmt.Sprintf("%s-%s", a, b) != fmt.Sprintf("%s-%s", c, d)
		}, prove.MaxLength(2))
	}},
	"sorted the wrong way round": {"type *any", func(t testing.TB) {
		prove.ForAll(t, func(items []int8) bool {
			sort.Slice(items, func(i, j int) bool { return items[i] > items[j] })
			return slices.IsSorted(items)
		}, prove.MaxLength(3))
	}},
	"nil pointer": {"parameter 1 is *bugs_test.account", func(t testing.TB) {
		prove.ForAll(t, func(a *account) bool { return a.Balance == a.Balance+0 })
	}},
	"no error to read": {"parameter 1 is error", func(t testing.TB) {
		prove.ForAll(t, func(err error) bool { return err.Error() == err.Error()+"" })
	}},
	"unexported field": {"field code is unexported", func(t testing.TB) {
		prove.ForAll(t, func(s secret) bool { return s.code >= 0 })
	}},
	"table test": {"uses limit from outside it", func(t testing.TB) {
		for _, limit := range []int{10, 20} {
			prove.ForAll(t, func(n int) bool { return min(n, limit) < limit })
		}
	}},
}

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
