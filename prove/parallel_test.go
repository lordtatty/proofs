package prove_test

import (
	"slices"
	"strconv"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/lordtatty/proofs/prove"
)

// Proofs share the source of the packages they call, which is put in SSA form
// the first time that one needs it. CI runs this with -race, which finds one
// that reads a package while another is still working on it.
func TestProofsAtTheSameTime(t *testing.T) {
	t.Parallel()
	for _, prop := range []func(testing.TB){
		func(t testing.TB) { prove.ForAll(t, func(x int8) { prove.Check(strings.Fields("a b")[0] == "a") }) },
		func(t testing.TB) { prove.ForAll(t, func(x int8) { prove.Check(strconv.Itoa(5) == "5") }) },
		func(t testing.TB) { prove.ForAll(t, func(x int8) { prove.Check(utf8.RuneLen('a') == 1) }) },
		func(t testing.TB) { prove.ForAll(t, func(x int8) { prove.Check(slices.Max([]int{1, 2}) == 2) }) },
		func(t testing.TB) { prove.ForAll(t, func(x int8) { prove.Check(strings.EqualFold("a", "A")) }) },
		func(t testing.TB) { prove.ForAll(t, func(x int8) { prove.Check(strings.TrimLeft("ab", "a") == "b") }) },
		func(t testing.TB) { prove.ForAll(t, func(x int8) { prove.Check(strings.LastIndex("ab", "b") == 1) }) },
		func(t testing.TB) { prove.ForAll(t, func(x int8) { prove.Check(strings.Count("aa", "a") == 2) }) },
	} {
		t.Run("", func(t *testing.T) {
			t.Parallel()
			prop(t)
		})
	}
}
