package prove_test

import (
	"slices"
	"sort"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

func TestSliceSortedWithSortSliceIsProvedSorted(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		sort.Slice(items, func(i, j int) bool { return items[i] < items[j] })
		return slices.IsSorted(items)
	}, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestPropertyRelyingOnTheOrderSortSliceLeavesEqualElementsInIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(people []person) bool {
		sort.Slice(people, func(i, j int) bool { return people[i].Age < people[j].Age })
		return len(people) < 2 || people[0].Age != people[1].Age || people[0].ID <= people[1].ID
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: sort_test\.go:\d+:\d+: the result depends on the order sort\.Slice leaves equal elements in, which Go doesn't promise, for example with people = \[.*\]; use sort\.SliceStable, or make the result the same for every order$`, r.errors[0])
	}
}

func TestSortSliceStableIsProvedToKeepEqualElementsInOrder(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(people []person) bool {
		prove.Given(len(people) == 3 && people[0].ID == 0 && people[1].ID == 1 && people[2].ID == 2)
		sort.SliceStable(people, func(i, j int) bool { return people[i].Age < people[j].Age })
		for i := 1; i < len(people); i++ {
			if people[i-1].Age == people[i].Age && people[i-1].ID > people[i].ID {
				return false
			}
		}
		return true
	}, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestLessThatReadsAnotherSliceIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items, keys []int8) bool {
		prove.Given(len(items) == len(keys))
		sort.Slice(items, func(i, j int) bool { return keys[i] < keys[j] })
		return true
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: sort_test\.go:\d+:\d+: sort\.Slice with a less function that reads more than the two elements it compares, for example with items = \[.*\], keys = \[.*\]; compare only the elements at i and j of the slice being sorted$`, r.errors[0])
	}
}

func TestLessThatReadsTheIndexesIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		sort.Slice(items, func(i, j int) bool { return i < j })
		return true
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "sort.Slice with a less function that reads more than the two elements it compares")
	}
}

func TestLessThatReadsOneElementWhateverItComparesIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		prove.Given(len(items) == 3)
		sort.Slice(items, func(i, j int) bool {
			if items[2] > 0 {
				return items[i] < items[j]
			}
			return items[i] > items[j]
		})
		return true
	}, prove.MaxLength(3))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "sort.Slice with a less function that reads more than the two elements it compares")
	}
}

func TestLessThatReadsTheNextElementIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		prove.Given(len(items) == 3)
		next := items[1:]
		sort.Slice(items[:2], func(i, j int) bool { return next[i] < next[j] })
		return true
	}, prove.MaxLength(3))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "sort.Slice with a less function that reads more than the two elements it compares")
	}
}

func TestLessThatIsntAConsistentOrderingIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		sort.Slice(items, func(i, j int) bool { return items[i] <= items[j] })
		return true
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: sort_test\.go:\d+:\d+: sort\.Slice with a less function that isn't a consistent ordering of these elements, for example with items = \[.*\]; make less a strict ordering, such as < rather than <=$`, r.errors[0])
	}
}

func TestLessThatGoesRoundInACircleIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(hands []uint8) bool {
		prove.Given(len(hands) == 4 && hands[0] == 0 && hands[1] == 1 && hands[2] == 2 && hands[3] == 3)
		sort.Slice(hands, func(i, j int) bool { return beats(hands[j], hands[i]) })
		return true
	}, prove.MaxLength(4))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "sort.Slice with a less function that isn't a consistent ordering of these elements")
	}
}

// beats reports whether a beats b, where 2 beats 1, 3 beats 2 and 1 beats 3,
// and all of them beat 0.
func beats(a, b uint8) bool { return a != b && (b == 0 || a != 0 && a%3 == (b+1)%3) }

func TestLessMayReadTheLengthOfTheSlice(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		sort.Slice(items, func(i, j int) bool {
			if len(items) == 2 {
				return items[i] > items[j]
			}
			return items[i] < items[j]
		})
		return len(items) == 2 && items[0] >= items[1] || len(items) != 2 && slices.IsSorted(items)
	}, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestSortByLessThatReadsTheLengthIsNotProvedToIgnoreIt(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		sort.Slice(items, func(i, j int) bool {
			if len(items) == 2 {
				return items[i] > items[j]
			}
			return items[i] < items[j]
		})
		return slices.IsSorted(items)
	}, prove.MaxLength(3))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^counterexample: items = \[-?\d+ -?\d+\]$`, r.errors[0])
	}
}

func TestLessWrittenDifferentlyForSomeIndexesIsProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		sort.Slice(items, func(i, j int) bool {
			if i < j {
				return items[i] < items[j]
			}
			return !(items[j] <= items[i])
		})
		return slices.IsSorted(items)
	}, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestSortingSlicesOfTheDefaultLengthIsProved(t *testing.T) {
	t.Parallel()
	cases := map[string]func(testing.TB){
		"of ints, smallest first": func(r testing.TB) {
			prove.ForAll(r, func(items []int8) bool {
				if len(items) == 0 {
					return true
				}
				smallest := slices.Min(items)
				sort.Slice(items, func(i, j int) bool { return items[i] < items[j] })
				return items[0] == smallest
			}, prove.MaxLength(8))
		},
		"of structs, by two fields": func(r testing.TB) {
			prove.ForAll(r, func(people []person) bool {
				sort.Slice(people, func(i, j int) bool {
					if people[i].Age != people[j].Age {
						return people[i].Age > people[j].Age
					}
					return people[i].ID < people[j].ID
				})
				for i := 1; i < len(people); i++ {
					if people[i-1].Age < people[i].Age {
						return false
					}
				}
				return true
			}, prove.MaxLength(8))
		},
		"of pointers, stably": func(r testing.TB) {
			prove.ForAll(r, func(people []*person) bool {
				for _, p := range people {
					prove.Given(p != nil)
				}
				sort.SliceStable(people, func(i, j int) bool { return people[i].Age < people[j].Age })
				return len(people) < 2 || people[0].Age <= people[len(people)-1].Age
			}, prove.MaxLength(8))
		},
	}
	for name, run := range cases {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			run(r)
			assert.Equal(t, []string{"proved for all inputs up to length 8"}, r.logs)
			assert.Empty(t, r.errors)
		})
	}
}

func TestLessThatCanPanicIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		sort.Slice(items, func(i, j int) bool { return 100/items[i] < 100/items[j] })
		return true
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: sort_test\.go:\d+:\d+: sort\.Slice with a less function that can panic: integer divide by zero, for example with items = \[.*\]; make less true or false for every pair of elements, without panicking$`, r.errors[0])
	}
}

func TestSortWithoutLessIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(item int8) (panics bool) { // it doesn't, with nothing to compare
		defer func() { panics = recover() != nil }()
		sort.Slice([]int8{item}, nil)
		return false
	}, prove.Recheck(false))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "sort.Slice with a less function that can panic: nil pointer dereference")
	}
}

func TestLessThatChangesAnythingIsUnsupported(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		calls := 0
		sort.Slice(items, func(i, j int) bool {
			calls++
			return items[i] < items[j]
		})
		return calls >= 0
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: sort_test\.go:\d+:\d+: unsupported: sort\.Slice with a less function that changes anything$`, r.errors[0])
	}
}

func TestSortSliceIsProvedToGiveWhatSlicesSortGives(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(items []int8) bool {
		want := slices.Sorted(slices.Values(items))
		sort.Slice(items, func(i, j int) bool { return items[i] < items[j] })
		return slices.Equal(items, want)
	}, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestSortSliceStableIsProvedToGiveWhatSlicesSortStableFuncGives(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(people []person) bool {
		want := slices.Clone(people)
		slices.SortStableFunc(want, func(a, b person) int { return int(a.Age) - int(b.Age) })
		sort.SliceStable(people, func(i, j int) bool { return people[i].Age < people[j].Age })
		return slices.Equal(people, want)
	}, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestGivenInsideLessIsUnsupported(t *testing.T) {
	cases := map[string]func(testing.TB){
		"on the indexes": func(r testing.TB) {
			prove.ForAll(r, func(all []int8) bool {
				sort.Slice(all, func(i, j int) bool { prove.Given(i != j); return all[i] < all[j] })
				return len(all) == 0
			}, prove.MaxLength(2))
		},
		"on the elements": func(r testing.TB) {
			prove.ForAll(r, func(all []int8) bool {
				sort.Slice(all, func(i, j int) bool { prove.Given(all[i] != all[j]); return all[i] < all[j] })
				return len(all) < 2
			}, prove.MaxLength(2))
		},
		"that is false": func(r testing.TB) {
			prove.ForAll(r, func(all []int8) bool {
				sort.Slice(all, func(i, j int) bool { prove.Given(false); return all[i] < all[j] })
				return len(all) == 0
			}, prove.MaxLength(2))
		},
		"in a helper": func(r testing.TB) {
			prove.ForAll(r, func(all []int8) bool {
				sort.Slice(all, func(i, j int) bool { return lessGiven(all[i], all[j]) })
				return len(all) < 2
			}, prove.MaxLength(2))
		},
		"after a sort inside less": func(r testing.TB) {
			prove.ForAll(r, func(all []int8) bool {
				sort.Slice(all, func(i, j int) bool {
					pair := []int8{all[j], all[i]}
					sort.Slice(pair, func(a, b int) bool { return pair[a] < pair[b] })
					prove.Given(i != j)
					return all[i] < all[j]
				})
				return len(all) == 0
			}, prove.MaxLength(2))
		},
	}
	for name, run := range cases {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			run(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Regexp(t, `^cannot prove: sort_test\.go:\d+:\d+: unsupported: sort\.Slice with a less function that calls prove\.Given$`, r.errors[0])
			}
		})
	}
}

func TestGivenInsideLessOfSliceStableIsUnsupported(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(all []int8) bool {
		sort.SliceStable(all, func(i, j int) bool { prove.Given(i != j); return all[i] < all[j] })
		return len(all) == 0
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: sort_test\.go:\d+:\d+: unsupported: sort\.SliceStable with a less function that calls prove\.Given$`, r.errors[0])
	}
}

// lessGiven is a < b, given they differ.
func lessGiven(a, b int8) bool {
	prove.Given(a != b)
	return a < b
}
