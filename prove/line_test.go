package prove_test

import (
	"context"
	"fmt"
	"os"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

func home() string { return os.Getenv("HOME") } // the line for messages about home

var shell = os.Getenv("SHELL") // the line for messages about shell

func biggest(xs []int) int { return slices.Max(xs) } // the line for messages about biggest

// What happens inside Go's own library is reported at the line of the user's code
// that led there, as that is the one the user knows and can change.
func TestMessagesNameTheLineThatCallsTheLibrary(t *testing.T) {
	const moveItOut = `; to prove the rest, move that call out of the code being proved$`
	for name, c := range map[string]struct {
		prove func(t testing.TB)
		line  string // what is on the line that the message should name
		want  string
	}{
		"unsupported code": {
			func(t testing.TB) { prove.ForAll(t, func(s string) { prove.Check(home() != s) }) },
			"messages about home",
			`^cannot prove: LINE:\d+: unsupported in the call to os\.Getenv \([a-z/]+\.go:\d+\): .*` + moveItOut,
		},
		"a function that the library calls back": {
			func(t testing.TB) {
				prove.ForAll(t, func(xs []string) {
					prove.Check(!slices.ContainsFunc(xs, func(x string) bool {
						return x == os.Getenv(x) // called back
					}))
				})
			},
			"called back",
			`^cannot prove: LINE:\d+: unsupported in the call to os\.Getenv \([a-z/]+\.go:\d+\): .*` + moveItOut,
		},
		"a package-level variable": {
			func(t testing.TB) { prove.ForAll(t, func(s string) { prove.Check(shell != s) }) },
			"messages about shell",
			`^cannot prove: LINE:\d+: unsupported in the call to os\.Getenv \([a-z/]+\.go:\d+\): .*` + moveItOut,
		},
		"a loop that runs too often": {
			func(t testing.TB) {
				prove.ForAll(t, func(a, b, c, d int) {
					xs := []int{a, b, c, d}
					prove.Check(biggest(xs) >= a)
				}, prove.MaxIterations(2))
			},
			"messages about biggest",
			`^cannot prove: LINE:\d+: loop runs more than 2 times, in the call to slices\.Max \(slices/sort\.go:\d+\), for example with .*; limit the inputs`,
		},
		"a panic": {
			func(t testing.TB) {
				prove.ForAll(t, func(xs []int) { prove.Check(biggest(xs) >= xs[0]) }, prove.MaxLength(2))
			},
			"messages about biggest",
			`^panics with xs = \[\]: panic: slices\.Max: empty list, in the call to slices\.Max \(slices/sort\.go:\d+\) at LINE:\d+$`,
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			c.prove(r)
			require.Len(t, r.errors, 1)
			assert.Regexp(t, atLine(t, "line_test.go", c.line, c.want), r.errors[0])
		})
	}
}

func TestValueFromOutsideThatTheLibraryCantWorkOutNamesTheTestsLine(t *testing.T) {
	r := newRecorder(t)
	ctx, cancel := context.WithTimeout(context.Background(), time.Second) // sets ctx
	defer cancel()
	prove.ForAll(r, func(x int) { prove.Check(ctx.Err() == nil || x == x+0) })

	require.Len(t, r.errors, 1)
	assert.Regexp(t, atLine(t, "line_test.go", "// sets ctx", `in the call to context\.WithTimeout \(at LINE\)`), r.errors[0])
}

// atLine returns want with LINE replaced by the place of the first line of file
// that ends with text.
func atLine(t *testing.T, file, text, want string) string {
	t.Helper()
	src, err := os.ReadFile(file)
	require.NoError(t, err)
	i := slices.IndexFunc(strings.Split(string(src), "\n"), func(line string) bool { return strings.HasSuffix(line, text) })
	require.GreaterOrEqual(t, i, 0)
	return strings.ReplaceAll(want, "LINE", fmt.Sprintf(`%s:%d`, regexp.QuoteMeta(file), i+1))
}
