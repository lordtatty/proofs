package provably_test

import (
	"cmp"
	"maps"
	"slices"
	"testing"
	"time"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably"
)

type person struct{ Age, ID int8 }

func TestShortListsAreSorted(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(people []person) bool {
		slices.SortFunc(people, func(a, b person) int { return cmp.Compare(a.Age, b.Age) })
		return slices.IsSortedFunc(people, func(a, b person) int { return cmp.Compare(a.Age, b.Age) })
	}, provably.MaxLength(3))
	provably.ForAll(r, func(people []person) bool {
		slices.SortFunc(people, func(a, b person) int { return cmp.Compare(a.Age, b.Age) })
		return len(people) < 2 || people[0].ID <= people[1].ID
	}, provably.MaxLength(2))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Equal(t, []string{"counterexample: people = [{Age:0 ID:0} {Age:0 ID:-1}]"}, r.errors)
}

func fact(n uint8) int {
	if n == 0 {
		return 1
	}
	return int(n) * fact(n-1)
}

// isLongAfter takes n calls to report whether s has more than 8 bytes.
func isLongAfter(s string, n int) bool {
	if n > 0 {
		return isLongAfter(s, n-1)
	}
	return len(s) > 8 && isLongAfterAll(s, 1)
}

func isLongAfterAll(s string, n int) bool { return n == 0 || isLongAfterAll(s, n-1) }

func TestInputsTooLongToFollowAreNotRuledOutByGiven(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(s string) bool {
		provably.Given(s == "" || isLongAfter(s, 2))
		return s == "" // wrong for every other string that Given lets through
	})
	provably.ForAll(r, func(m map[int8]bool) bool {
		entries := 0
		for range m {
			entries++
		}
		provably.Given(len(m) == 0 || entries > 8)
		return len(m) == 0
	})
	provably.ForAll(r, func(m map[int8]bool) bool {
		found := 0
		for i := range int8(9) {
			if m[i] {
				found++
			}
		}
		provably.Given(len(m) == 0 || found > 8)
		return len(m) == 0
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 3) {
		assert.Regexp(t, `^cannot prove: func_test\.go:\d+:\d+: string s may have more than 8 bytes; `, r.errors[0])
		assert.Regexp(t, `^cannot prove: func_test\.go:\d+:\d+: map m may have more than 8 entries; `, r.errors[1])
		assert.Regexp(t, `^cannot prove: func_test\.go:\d+:\d+: map m may have more than 8 entries; `, r.errors[2])
	}
}

func TestCodeForLongerInputsThanAreCoveredTakesNoTime(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(s string) bool { // follows several loops that need at least 9 bytes
		return !utf8.ValidString(s) || s == "" || utf8.RuneStart(s[0])
	}, provably.MaxLength(3), provably.Timeout(3*time.Second))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestRecursionIsFollowedAsDeepAsLoops(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(n uint8) bool {
		provably.Given(n > 0 && n <= 15)
		return fact(n) == int(n)*fact(n-1)
	})
	provably.ForAll(r, func(n uint8) bool { return fact(n) > 0 })
	provably.ForAll(r, func(n uint8) bool {
		provably.Given(n <= 20)
		return fact(n) > 0
	}, provably.MaxIterations(21))
	provably.ForAll(r, func(n uint8) bool { return fact(n) != 120 })
	assert.Equal(t, []string{"proved for all inputs", "proved for all inputs"}, r.logs)
	assert.Equal(t, "counterexample: n = 5", r.errors[len(r.errors)-1])
	if assert.Len(t, r.errors, 2) {
		assert.Regexp(t, `^cannot prove: func_test\.go:\d+:\d+: fact calls itself more than 16 deep, for example with n = \d+; limit the inputs with provably\.Given, or raise the limit with provably\.MaxIterations$`, r.errors[0])
	}
}

func TestClonedMapIsItsOwn(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(m map[int8]int8) bool {
		c := maps.Clone(m)
		if m == nil {
			return c == nil
		}
		same := maps.Equal(m, c)
		c[1]++
		return same && c[1] == m[1]+1
	}, provably.MaxLength(2))
	assert.Equal(t, []string{"proved for all inputs up to length 2"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestPropertyUsesFixedVariablesAroundIt(t *testing.T) {
	r := newRecorder(t)
	limit := int8(10)
	capped := func(x int8) int8 { return min(x, limit) }
	provably.ForAll(r, func(x int8) bool { return capped(x) <= limit })
	provably.ForAll(r, func(x int8) bool { return capped(x) < limit })
	t.Run("in a subtest", func(t *testing.T) {
		offset := int8(1)
		provably.ForAll(r, func(x int8) bool { return capped(x)-offset < limit })
		provably.Same(r, func(x int8) int8 { return capped(x) }, func(x int8) int8 { return min(limit, x) })
	})
	assert.Equal(t, []string{"proved for all inputs", "proved for all inputs"}, r.logs)
	assert.Equal(t, []string{"counterexample: x = 10", "counterexample: x = -128"}, r.errors)
}

func TestPropertyUsingVariablesThatMayChangeIsNotProved(t *testing.T) {
	setTwice, setInClosure, addressTaken, changedByProperty := 1, 1, 1, 1
	var setSometimes int
	computed := len(t.Name())
	r := newRecorder(t)
	provably.ForAll(r, func(x int) bool { return setTwice == 1 })
	setTwice = 2
	func() { setInClosure = 2 }()
	provably.ForAll(r, func(x int) bool { return setInClosure == 1 })
	p := &addressTaken
	*p = 2
	provably.ForAll(r, func(x int) bool { return addressTaken == 1 })
	if t.Name() == "" {
		setSometimes = 1
	}
	provably.ForAll(r, func(x int) bool { return setSometimes == 1 })
	provably.ForAll(r, func(x int) bool { return computed > 0 })
	provably.ForAll(r, func(x int) bool { changedByProperty++; return changedByProperty == 2 })
	for i := range 2 {
		provably.ForAll(r, func(x int) bool { return i == 0 })
	}
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 8)
	for _, e := range r.errors {
		assert.Regexp(t, `^cannot prove: func_test\.go:\d+:\d+: unsupported: a property that uses \w+ from outside it, which isn't set just once, before it, to a constant or function$`, e)
	}
}

func TestSliceHeldByAClosureMayShareMemoryWhenAppendedToTwice(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(a, b int8) bool {
		grow := grower(append([]int8{a, a}, b))
		first := grow(1)
		second := grow(2)
		return first[3] == 1 && second[3] == 2
	})
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
}

func grower(list []int8) func(int8) []int8 {
	return func(x int8) []int8 { return append(list, x) }
}

func TestPropertyMayUseAHelperThatCallsItself(t *testing.T) {
	r := newRecorder(t)
	var countdown func(n int8) int8
	countdown = func(n int8) int8 {
		if n <= 0 {
			return 0
		}
		return countdown(n - 1)
	}
	provably.ForAll(r, func(n int8) bool {
		provably.Given(n <= 0)
		return countdown(n) == 0
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestSortingFollowsOnlyLengthsThatWereGiven(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(xs []int8) bool {
		provably.Given(len(xs) <= 2)
		slices.Sort(xs)
		return slices.IsSorted(xs)
	}, provably.MaxLength(13)) // one more than Go sorts without recursion
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

type endless func(endless) int

func layer(inner endless) endless {
	return func(next endless) int {
		_ = inner
		return layer(next)(next)
	}
}

func TestClosuresNestedWithoutEndAreNotProved(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(x int) bool { return x != 5 || layer(nil)(nil) == 0 })
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
}
