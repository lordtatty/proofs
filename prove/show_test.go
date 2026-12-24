package prove_test

import (
	"errors"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/prove"
)

type shelf struct {
	Label string
	Books []string
	Next  *shelf
	Held  any
}

func (s shelf) isNamed(label string) bool { return s.Label == label }

// takeAll reports whether there was anything to take.
func (s *shelf) takeAll() bool {
	had := len(s.Books) > 0
	s.Books = nil
	return had
}

type named interface{ isNamed(string) bool }

func zeroed(xs []int8) bool {
	clear(xs)
	return len(xs) > 1
}

func hasLength(n int, xs ...int8) bool { return len(xs) == n }

func TestFailedCheckShowsWhatItCallsAFunctionWith(t *testing.T) {
	tests := map[string]struct {
		proof func(testing.TB)
		want  string // after the check
	}{
		"slices": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				got := []int8{x, 7}
				prove.Check(slices.Equal(got, []int8{x}))
			})
		}, "got is [0 7]\n[]int8{x} is [0]"},
		"text, but not a constant": {func(t testing.TB) {
			prove.ForAll(t, func(s string) { prove.Check(!strings.Contains(strings.ToUpper(s), "AB")) }, prove.MaxLength(2))
		}, `strings.ToUpper(s) is "AB"`},
		"text compared with ==": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				label := "a" + "bc"[:1+x&1]
				prove.Check(label == "abc")
			})
		}, `label is "ab"`},
		"a method's receiver": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				s := shelf{Label: "a", Next: &shelf{Books: []string{"b"}}, Held: x}
				prove.Check(s.Next.isNamed(s.Label))
			})
		}, "s.Next is {Books:[\"b\"]}\ns.Label is \"a\""},
		"what is held": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				var s named = shelf{Label: "a", Held: x}
				prove.Check(s.isNamed("b"))
			})
		}, `s is prove_test.shelf{Label:"a" Held:int8(0)}`},
		"before the call changes it": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				s := shelf{Books: []string{"b"}}
				prove.Check(!s.takeAll())
			})
		}, `s is {Books:["b"]}`},
		"elements before the call changes them": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				xs := []int8{3, x}
				prove.Check(!zeroed(xs))
			})
		}, "xs is [3 0]"},
		"not what is passed one by one": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) { prove.Check(hasLength(int(x), 1, 2)) })
		}, "int(x) is 0"},
		"not a function written there": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				xs := []int8{x}
				prove.Check(slices.ContainsFunc(xs, func(x int8) bool { return x == 5 }))
			})
		}, "xs is [0]"},
		"nothing for a call made elsewhere": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				found := slices.Contains([]int8{x}, 5)
				prove.Check(found)
			})
		}, ""},
		"nothing for a call inside a conversion": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) { prove.Check(bool(zeroed([]int8{x}))) })
		}, ""},
		"a circle": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				s := &shelf{Label: "a"}
				s.Next = s
				prove.Check(s == nil)
			})
		}, `s is &{Label:"a" Next:&...}`},
		"a time zone": {func(t testing.TB) {
			prove.ForAll(t, func(at time.Time) {
				prove.Given(at.Location() == time.Local)
				prove.Check(at.Location() == time.UTC)
			})
		}, "at.Location() is time.Local"},
		"an error": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				err := errors.New("bad")
				prove.Check(err == nil)
			})
		}, `err is errors.New("bad")`},
		"the start of code on several lines": {func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				prove.Check(slices.Equal([]int8{x}, []int8{
					1,
				}))
			})
		}, "[]int8{x} is [0]\n[]int8{...} is [1]"},
	}
	for name, test := range tests {
		t.Run(name, func(t *testing.T) {
			failures := prooftest.FailuresOf(t, test.proof)
			require.Len(t, failures, 1)
			_, shown, _ := strings.Cut(failures[0], "\n        ")
			assert.Equal(t, test.want, strings.ReplaceAll(shown, "\n        ", "\n"), failures[0])
		})
	}
}

// Inputs are shown by code of their own, from the real values.
func TestCheckShowsAnInputAsTheInputsDo(t *testing.T) {
	type all struct {
		Text   string
		Small  uint8
		Float  float32
		List   []bool
		Grid   [2]int8
		ByName map[string]int8
		To     *[]string
		At     time.Time
		Err    error
	}
	isAny := func(all) bool { return true }
	line := regexp.MustCompile(`(?s)^fails when a = (.*)\n    show_test.*\n        a is (.*)$`)
	tests := map[string]func(testing.TB){
		"zero": func(t testing.TB) {
			prove.ForAll(t, func(a all) { prove.Check(!isAny(a)) }, prove.MaxLength(2))
		},
		"full": func(t testing.TB) {
			prove.ForAll(t, func(a all) {
				prove.Given(a.Text != "" && a.Small > 200 && a.Float < -1 && len(a.List) == 2 && a.Grid[1] < 0)
				prove.Given(len(a.ByName) == 2 && a.To != nil && len(*a.To) == 1)
				prove.Given(a.At.After(time.Unix(1e9, 5)) && a.At.Location() == time.Local && a.At != a.At.Round(0))
				prove.Check(!isAny(a))
			}, prove.MaxLength(2))
		},
		"zero fields left out": func(t testing.TB) {
			type inner struct {
				Text  string
				Float float64
				At    time.Time
				List  []int8
				Grid  [2]struct{ A, B int8 }
				Err   error
			}
			type outer struct{ None, Some inner }
			isAny := func(outer) bool { return true }
			prove.ForAll(t, func(a outer) {
				prove.Given(a.None.Text == "" && a.None.At.IsZero() && a.Some.Float == 0 && 1/a.Some.Float < 0)
				prove.Given(a.Some.Grid[1].B == 4 && a.Some.List != nil)
				prove.Check(!isAny(a))
			}, prove.MaxLength(2))
		},
		"nil": func(t testing.TB) {
			prove.ForAll(t, func(a all) {
				prove.Given(a.List == nil && a.ByName == nil && a.To == nil && a.Err == nil && a.Float != a.Float)
				prove.Check(!isAny(a))
			}, prove.MaxLength(2))
		},
	}
	for name, proof := range tests {
		t.Run(name, func(t *testing.T) {
			failures := prooftest.FailuresOf(t, proof)
			require.Len(t, failures, 1)
			found := line.FindStringSubmatch(failures[0])
			require.NotNil(t, found, failures[0])
			assert.Equal(t, found[1], found[2])
		})
	}
}
