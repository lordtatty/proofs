package prove_test

import (
	"reflect"
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

func joined(lists [][]int) []int {
	var all []int
	for _, list := range lists {
		all = append(all, list...)
	}
	return all
}

func TestListsJoinedWithAppendAreProved(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(lists [][]int) {
		prove.Check(reflect.DeepEqual(joined(lists), joined(lists)))
	}, prove.MaxLength(2))

	prove.ForAll(t, func(lists [][]int) {
		all := joined(lists)
		prove.Check((all == nil) == (len(all) == 0))
	}, prove.MaxLength(3))

	prove.ForAll(t, func(first, second []int8) {
		all := append(append([]int8(nil), first...), second...)
		prove.Check(slices.Equal(all, slices.Concat(first, second)))
		prove.Check((all == nil) == (len(first)+len(second) == 0))
	}, prove.MaxLength(3))
}

func TestAppendToANilSliceNeverSharesMemory(t *testing.T) {
	t.Parallel()
	// given a slice that is nil when xs is empty
	prove.ForAll(t, func(xs []int8) {
		start := append([]int8(nil), xs...)
		// when it is appended to twice
		one, two := append(start, 1), append(start, 2)
		// then the second leaves the first alone
		if start == nil {
			prove.Check(one[0] == 1 && two[0] == 2)
		}
	}, prove.MaxLength(2))
}

// isKeptByAppend reports whether appending to s twice leaves the first result
// as it was.
func isKeptByAppend(s []int8) bool {
	one := append(s, 1)
	_ = append(s, 2)
	return one[len(s)] == 1
}

func TestAppendAfterAppendingNothingMayShareMemory(t *testing.T) {
	t.Parallel()
	// given slices that may have spare room, though nothing was added to
	// some of them, and rules that say appending twice shares no memory
	rules := map[string]func(r testing.TB){
		"a copy": func(r testing.TB) {
			prove.ForAll(r, func(xs, _ []int8) {
				start := append([]int8(nil), xs...)
				prove.Check(isKeptByAppend(start))
			}, prove.MaxLength(2))
		},
		"a copy with nothing added": func(r testing.TB) {
			prove.ForAll(r, func(xs, none []int8) {
				prove.Given(len(none) == 0)
				start := append(append([]int8(nil), xs...), none...)
				prove.Check(isKeptByAppend(start))
			}, prove.MaxLength(2))
		},
		"an empty slice that isn't nil": func(r testing.TB) {
			prove.ForAll(r, func(xs, none []int8) {
				prove.Given(none != nil && len(none) == 0)
				start := append(none, xs[:0]...)
				prove.Check(isKeptByAppend(start))
			}, prove.MaxLength(2))
		},
		"an empty slice that may be nil": func(r testing.TB) {
			prove.ForAll(r, func(xs, none []int8) {
				prove.Given(len(xs) == 0 && len(none) == 0)
				start := append(none, xs...)
				prove.Check(isKeptByAppend(start))
			}, prove.MaxLength(2))
		},
	}
	for name, attempt := range rules {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			attempt(r)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], "how much spare capacity append leaves")
			}
			assert.Empty(t, r.logs)
		})
	}
}

// errand is an errand of a plan. Each points at one before it.
type errand struct {
	Name  int
	After *errand
	Any   any
}

func TestAppendToASliceThatItsElementsPointInto(t *testing.T) {
	t.Parallel()
	// given slices whose elements are the only thing that still points at the
	// array that append may leave behind, and rules that say it always does
	rules := map[string]func(r testing.TB){
		"what is added points at an element": func(r testing.TB) {
			prove.ForAll(r, func(name, later int) {
				errands := append(make([]errand, 0, 4), errand{Name: name})
				errands = append(errands, errand{After: &errands[0]})
				errands[0].Name = later
				prove.Check(errands[1].After.Name == name)
			})
		},
		"what is added holds an interface that points at an element": func(r testing.TB) {
			prove.ForAll(r, func(name, later int) {
				errands := append([]errand(nil), errand{Name: name})
				errands = append(errands, errand{Any: &errands[0]})
				errands[0].Name = later
				prove.Check(errands[1].Any.(*errand).Name == name)
			})
		},
		"an element points at itself": func(r testing.TB) {
			prove.ForAll(r, func(name, later int) {
				errands := make([]errand, 1, 4)
				errands[0] = errand{Name: name, After: &errands[0]}
				errands = append(errands, errand{})
				errands[0].Name = later
				prove.Check(errands[0].After.Name == name)
			})
		},
	}
	for name, attempt := range rules {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			attempt(r)
			assert.Len(t, r.errors, 1)
			assert.Empty(t, r.logs)
		})
	}

	// but those that hold either way are proved
	prove.ForAll(t, func(name int) {
		errands := append([]errand(nil), errand{Name: name})
		errands = append(errands, errand{After: &errands[0]})
		prove.Check(errands[1].After.Name == name)
	})
}
