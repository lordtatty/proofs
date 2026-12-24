package prove_test

import (
	"errors"
	"maps"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/prove"
)

type chapter struct {
	Title string
	Pages []int8
	Due   time.Time
}

func isSameChapter(a, b chapter) bool {
	if a.Title != b.Title || a.Due != b.Due || (a.Pages == nil) != (b.Pages == nil) || len(a.Pages) != len(b.Pages) {
		return false
	}
	for i := range a.Pages {
		if a.Pages[i] != b.Pages[i] {
			return false
		}
	}
	return true
}

func copied(c chapter) chapter {
	if c.Pages != nil {
		c.Pages = append([]int8{}, c.Pages...)
	}
	return c
}

func TestDeepEqualIsProved(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(c chapter) {
		prove.Check(reflect.DeepEqual(copied(c), c))
	}, prove.MaxLength(2))

	prove.ForAll(t, func(a, b chapter) {
		if isSameChapter(a, b) {
			prove.Check(reflect.DeepEqual(a, b))
		} else if a.Due.Location() == b.Due.Location() {
			prove.Check(!reflect.DeepEqual(a, b))
		}
	}, prove.MaxLength(2))

	prove.ForAll(t, func(a int8, b *step) {
		prove.Check(!reflect.DeepEqual(a, int(a)))
		prove.Check(!reflect.DeepEqual([]int8(nil), []int8{}))
		prove.Check(reflect.DeepEqual(b, b))
	}, prove.MaxLength(2))
}

func TestDeepEqualOfMapsWithTextKeys(t *testing.T) {
	prove.ForAll(t, func(m map[string]int8, gone string) {
		c := maps.Clone(m)
		prove.Check(reflect.DeepEqual(c, m))
		_, had := m[gone]
		delete(c, gone)
		prove.Check(reflect.DeepEqual(c, m) == !had)
	}, prove.MaxLength(2))

	prove.ForAll(t, func(a, b map[string]int8) {
		prove.Check(reflect.DeepEqual(a, b) == ((a == nil) == (b == nil) && maps.Equal(a, b)))
	}, prove.MaxLength(2))
}

func TestDeepEqualSaysWhatDiffers(t *testing.T) {
	tests := map[string]func(testing.TB){
		"\n        got.Pages is [1]\n        c.Pages is nil": func(t testing.TB) {
			prove.ForAll(t, func(c chapter) {
				got := c
				got.Pages = append(got.Pages, 1)
				prove.Check(reflect.DeepEqual(got, c))
			}, prove.MaxLength(2))
		},
		"\n        got.Next.Label is \"b\"\n        want.Next.Label is \"a\"": func(t testing.TB) {
			prove.ForAll(t, func(title string) {
				got, want := shelf{Next: &shelf{Label: "b"}}, shelf{Next: &shelf{Label: title}}
				prove.Given(title == "a" || title == "b")
				prove.Check(reflect.DeepEqual(got, want))
			}, prove.MaxLength(1))
		},
		"\n        (*got)[1] is 0\n        (*want)[1] is 1": func(t testing.TB) {
			prove.ForAll(t, func(x bool) {
				got, want := &[]int8{5, 0}, &[]int8{5, 1}
				if x {
					want = got
				}
				prove.Check(reflect.DeepEqual(got, want))
			})
		},
		"\n        *got is 3\n        *want is 4": func(t testing.TB) {
			prove.ForAll(t, func(int8) {
				a, b := 3, 4
				got, want := &a, &b
				prove.Check(reflect.DeepEqual(got, want))
			})
		},
		"\n        got[\"b\"] is 1\n        want[\"b\"] is 2": func(t testing.TB) {
			prove.ForAll(t, func(int8) {
				got, want := map[string]int{"b": 1, "a": 1}, map[string]int{"a": 1, "b": 2}
				prove.Check(reflect.DeepEqual(got, want))
			})
		},
		"\n        rate is NaN": func(t testing.TB) {
			prove.ForAll(t, func(rate float32) { prove.Check(reflect.DeepEqual(rate, rate)) })
		},
		"\n        a is int8(0)\n        int(a) is 0": func(t testing.TB) {
			prove.ForAll(t, func(a int8) { prove.Check(reflect.DeepEqual(a, int(a))) })
		},
		"\n        a is 0\n        b is 0": func(t testing.TB) {
			prove.ForAll(t, func(a, b int8) { prove.Check(!reflect.DeepEqual(a, b)) })
		},
	}
	for want, proof := range tests {
		t.Run(want, func(t *testing.T) {
			failures := prooftest.FailuresOf(t, proof)
			if assert.Len(t, failures, 1) {
				assert.Contains(t, failures[0], "fails when ")
				_, shown, _ := strings.Cut(failures[0], "prove.Check")
				_, shown, _ = strings.Cut(shown, "\n")
				assert.Equal(t, want, "\n"+shown)
			}
		})
	}
}

func TestDeepEqualInsideErrorsAndTimeZonesIsNotProved(t *testing.T) {
	tests := map[string]func(testing.TB){
		"compares what is in two errors, .*; compare them with errors.Is": func(t testing.TB) {
			prove.ForAll(t, func(a, b string) {
				prove.Check(!reflect.DeepEqual(errors.New(a), errors.New(b)))
			}, prove.MaxLength(1))
		},
		"compares what is in two time zones": func(t testing.TB) {
			prove.ForAll(t, func(a, b time.Time) {
				prove.Given(a.Equal(b) && a.Location() != b.Location())
				prove.Check(!reflect.DeepEqual(a, b))
			})
		},
	}
	for want, proof := range tests {
		t.Run(want, func(t *testing.T) {
			failures := prooftest.FailuresOf(t, proof)
			if assert.Len(t, failures, 1) {
				assert.Regexp(t, `^cannot prove: .*reflect\.DeepEqual `+want, failures[0])
			}
		})
	}
}
