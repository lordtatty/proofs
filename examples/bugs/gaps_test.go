package bugs_test

import (
	"fmt"
	"slices"
	"sort"
	"strconv"
	"strings"
	"testing"
	"time"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/internal/prooftest"
)

type account struct{ Balance int }

type secret struct{ code int }

var discount = 10

// These have bugs that provably can't see yet, and why. One that starts to
// fail is ready to move in with the others.
var gaps = map[string]struct {
	why   string
	prove func(testing.TB)
}{
	"prices as floats lose a penny": {"type float64", func(t testing.TB) {
		provably.ForAll(t, func(pence uint16) bool { return int(float64(pence)/100*100) == int(pence) })
	}},
	"not a number isn't equal to itself": {"parameter 1 is float64", func(t testing.TB) {
		provably.ForAll(t, func(x float64) bool { same := x; return x == same })
	}},
	"hours lose minutes": {"type float64", func(t testing.TB) {
		provably.ForAll(t, func(minutes uint8) bool {
			return int((time.Duration(minutes) * time.Minute).Hours()) == int(minutes)/60+1
		})
	}},
	"formatted keys clash": {"package-level variable ppFree", func(t testing.TB) {
		provably.ForAll(t, func(a, b, c, d string) bool {
			return a == c || fmt.Sprintf("%s-%s", a, b) != fmt.Sprintf("%s-%s", c, d)
		}, provably.MaxLength(2))
	}},
	"negative numbers are numbers too": {"built-in function String", func(t testing.TB) {
		provably.ForAll(t, func(text string) bool {
			n, err := strconv.Atoi(text)
			return err != nil || n >= 0
		}, provably.MaxLength(3))
	}},
	"sorted the wrong way round": {"type *any", func(t testing.TB) {
		provably.ForAll(t, func(items []int8) bool {
			sort.Slice(items, func(i, j int) bool { return items[i] > items[j] })
			return slices.IsSorted(items)
		}, provably.MaxLength(3))
	}},
	"path leaves its folder": {"package-level variable MaxLen", func(t testing.TB) {
		provably.ForAll(t, func(path string) bool { return !strings.Contains(path, "..") }, provably.MaxLength(3))
	}},
	"no comma to split at": {"calling internal/bytealg.CountString", func(t testing.TB) {
		provably.ForAll(t, func(pair string) bool { return len(strings.Split(pair, ",")) == 2 }, provably.MaxLength(3))
	}},
	"names in capitals": {"package-level variable", func(t testing.TB) {
		provably.ForAll(t, func(name string) bool { return strings.ToLower(name) == name }, provably.MaxLength(3))
	}},
	"blank text has no first word": {"package-level variable asciiSpace", func(t testing.TB) {
		provably.ForAll(t, func(text string) bool { return strings.Fields(text)[0] != "" }, provably.MaxLength(3))
	}},
	"spaces around a name": {"package-level variable asciiSpace", func(t testing.TB) {
		provably.ForAll(t, func(name string) bool { return strings.TrimSpace(name) == name }, provably.MaxLength(3))
	}},
	"joined with one comma too many": {"type *strings.Builder", func(t testing.TB) {
		provably.ForAll(t, func(a, b string) bool {
			var list strings.Builder
			for _, item := range []string{a, b} {
				list.WriteString(item + ",")
			}
			return list.String() == a+","+b
		}, provably.MaxLength(3))
	}},
	"text that isn't UTF-8": {"package-level variable first", func(t testing.TB) {
		provably.ForAll(t, func(text string) bool { return utf8.ValidString(text) }, provably.MaxLength(3))
	}},
	"garbled first letter": {"conversion from string to []rune", func(t testing.TB) {
		provably.ForAll(t, func(text string) bool { return text == "" || string([]rune(text)[0]) == text[:1] }, provably.MaxLength(3))
	}},
	"discount is more than the price": {"package-level variable discount", func(t testing.TB) {
		provably.ForAll(t, func(price uint8) bool { return int(price)-discount >= 0 })
	}},
	"nil pointer": {"parameter 1 is *bugs_test.account", func(t testing.TB) {
		provably.ForAll(t, func(a *account) bool { return a.Balance == a.Balance+0 })
	}},
	"no error to read": {"parameter 1 is error", func(t testing.TB) {
		provably.ForAll(t, func(err error) bool { return err.Error() == err.Error()+"" })
	}},
	"unexported field": {"field code is unexported", func(t testing.TB) {
		provably.ForAll(t, func(s secret) bool { return s.code >= 0 })
	}},
	"table test": {"uses limit from outside it", func(t testing.TB) {
		for _, limit := range []int{10, 20} {
			provably.ForAll(t, func(n int) bool { return min(n, limit) < limit })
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
