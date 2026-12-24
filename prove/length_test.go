package prove_test

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

func countOf(statuses []string, want string) int {
	n := 0
	for _, s := range statuses {
		if s == want {
			n++
		}
	}
	return n
}

type claim struct{ ID, Status string }

type batch struct{ IDs []string }

// settled reports whether every claim in batches is decided, and there is one.
func settled(batches []batch, claims []claim) bool {
	n := 0
	for _, b := range batches {
		for _, id := range b.IDs {
			for _, c := range claims {
				if c.ID == id {
					if c.Status != "approved" && c.Status != "rejected" {
						return false
					}
					n++
				}
			}
		}
	}
	return n > 0
}

func TestMaxTextLengthLimitsTextAndNotLists(t *testing.T) {
	for name, test := range map[string]struct {
		prove func(testing.TB)
		want  string
	}{
		"both leave some out": {func(t testing.TB) {
			prove.ForAll(t, func(xs []string) bool { return len(xs) <= 2 && (len(xs) == 0 || len(xs[0]) <= 9) }, prove.MaxLength(2), prove.MaxTextLength(9))
		}, "proved for all inputs up to length 2, with text up to length 9"},
		"a check that needs long text": {func(t testing.TB) {
			prove.ForAll(t, func(statuses []string) {
				if countOf(statuses, "approved") > 0 {
					prove.Check(len(statuses) > 0)
				}
			}, prove.MaxLength(3), prove.MaxTextLength(8))
		}, "proved for all inputs up to length 3, with text up to length 8"},
		"text shorter than lists": {func(t testing.TB) {
			prove.ForAll(t, func(s string, xs []int8) bool { return len(s) <= 1 && len(xs) <= 4 }, prove.MaxLength(4), prove.MaxTextLength(1))
		}, "proved for all inputs up to length 4, with text up to length 1"},
		"only text is left out": {func(t testing.TB) {
			prove.ForAll(t, func(s string, xs []int8) bool {
				prove.Given(len(xs) <= 2)
				return len(s) <= 5
			}, prove.MaxLength(3), prove.MaxTextLength(5))
		}, "proved for all inputs with text up to length 5"},
		"only lists are left out": {func(t testing.TB) {
			prove.ForAll(t, func(s string, xs []int8) bool {
				prove.Given(len(s) <= 2)
				return len(xs) <= 3
			}, prove.MaxLength(3), prove.MaxTextLength(5))
		}, "proved for all inputs up to length 3"},
		"nothing is left out": {func(t testing.TB) {
			prove.ForAll(t, func(s string) bool {
				prove.Given(len(s) <= 2)
				return len(s) <= 2
			}, prove.MaxTextLength(5))
		}, "proved for all inputs"},
		"no limit on lists that are short": {func(t testing.TB) {
			prove.ForAll(t, func(s string, xs []int8) bool {
				prove.Given(len(xs) <= len(s))
				return len(s) <= 5
			}, prove.MaxTextLength(5))
		}, "proved for all inputs with text up to length 5"},
		"keys and values of a map": {func(t testing.TB) {
			prove.ForAll(t, func(m map[string]string) bool { return m["pending"] != "approved" || len(m) == 1 }, prove.MaxLength(1), prove.MaxTextLength(8))
		}, "proved for all inputs up to length 1, with text up to length 8"},
		"an error": {func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return err == nil || len(err.Error()) <= 4 }, prove.MaxLength(1), prove.MaxTextLength(4))
		}, "proved for all inputs with text up to length 4"},
		"two functions": {func(t testing.TB) {
			prove.Same(t, func(s string) bool { return s == "approved" }, func(s string) bool { return len(s) == 8 && s[:4] == "appr" && s[4:] == "oved" }, prove.MaxLength(1), prove.MaxTextLength(8))
		}, "proved for all inputs with text up to length 8"},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			test.prove(r)
			assert.Empty(t, r.errors)
			assert.Equal(t, []string{test.want}, r.logs)
		})
	}
}

func TestMaxTextLengthStillFindsAndRefusesInputs(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		`counterexample: statuses = ["approved"]`: func(t testing.TB) {
			prove.ForAll(t, func(statuses []string) bool { return countOf(statuses, "approved") == 0 }, prove.MaxLength(1), prove.MaxTextLength(8))
		},
		"slice xs may have more than 8 elements; say how long to cover with prove.MaxLength": func(t testing.TB) {
			prove.ForAll(t, func(xs []string) bool { return len(xs) >= 0 }, prove.MaxTextLength(3))
		},
		"string s may have more than 3 bytes; say how long to cover with prove.MaxTextLength": func(t testing.TB) {
			prove.ForAll(t, func(s string) bool {
				prove.Given(len(s) == 5)
				return s == ""
			}, prove.MaxLength(8), prove.MaxTextLength(3))
		},
		"slice b may have more than 2 elements": func(t testing.TB) { // bytes in a slice are not text
			prove.ForAll(t, func(b []byte) bool {
				prove.Given(len(b) == 5)
				return b == nil
			}, prove.MaxLength(2), prove.MaxTextLength(8))
		},
	})
}

func TestShortListsOfLongTextAreProvedInTime(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(batches []batch, claims []claim) {
		if settled(batches, claims) {
			prove.Check(len(claims) > 0)
		}
	}, prove.MaxLength(2), prove.MaxTextLength(8))
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs up to length 2, with text up to length 8"}, r.logs)
}

func TestCheckThatOnlyLongerTextGetsToSaysSo(t *testing.T) {
	const nothing = "no input gets to this check, so it says nothing"
	const long = "a status that is longer than anyone would want to read"
	for name, test := range map[string]struct {
		prove func(testing.TB)
		want  string
	}{
		"the longest that is compared": {func(t testing.TB) {
			prove.ForAll(t, func(statuses []string) {
				if countOf(statuses, "approved")+countOf(statuses, "no") > 0 && countOf(statuses, "withdrawn") > 0 {
					prove.Check(len(statuses) > 0)
				}
			}, prove.MaxLength(3))
		}, nothing + `; the code compares text with "withdrawn", so try prove.MaxTextLength(9)`},
		"ignoring case": {func(t testing.TB) {
			prove.ForAll(t, func(s string) {
				if strings.EqualFold(s, "approved") {
					prove.Check(s != "")
				}
			}, prove.MaxLength(3))
		}, nothing + `; the code compares text with "approved", so try prove.MaxTextLength(8)`},
		"too long to quote": {func(t testing.TB) {
			prove.ForAll(t, func(s string) {
				if s == long {
					prove.Check(s != "")
				}
			}, prove.MaxTextLength(3))
		}, nothing + "; the code compares text with some of length 54, so try prove.MaxTextLength(54)"},
		"another reason": {func(t testing.TB) {
			prove.ForAll(t, func(s string) {
				if s == "abc" && len(s) > 3 {
					prove.Check(s != "")
				}
			}, prove.MaxLength(3))
		}, nothing},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			test.prove(r)
			if assert.Len(t, r.errors, 1) {
				assert.True(t, strings.HasSuffix(r.errors[0], test.want), r.errors[0])
			}
		})
	}
}

func TestGivingUpOnTextSaysHowLongATextIsProved(t *testing.T) {
	const remedy = "limit the inputs with prove.Given, or allow more time with prove.Timeout"
	for name, test := range map[string]struct {
		prove func(testing.TB)
		want  string
	}{
		"only text": {func(t testing.TB) {
			prove.ForAll(t, func(s string) bool { return len(s) >= 0 }, outOfTime(9), prove.MaxTextLength(3))
		}, "proved up to length 2 of 3; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxTextLength(2)"},
		"lists are made shorter, and text isn't": {func(t testing.TB) {
			prove.ForAll(t, func(statuses []string) {
				if countOf(statuses, "approved") > 0 {
					prove.Check(len(statuses) > 0)
				}
			}, outOfTime(3), prove.MaxTextLength(8))
		}, "proved up to length 2 of 3; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxLength(2)"},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			test.prove(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], test.want)
			}
		})
	}
}
