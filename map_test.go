package provably_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably"
)

func lastKey(m map[int8]bool) int8 {
	last := int8(0)
	for k := range m {
		last = k
	}
	return last
}

func largestKey(m map[int8]bool) int8 {
	largest := int8(-128)
	for k := range m {
		largest = max(largest, k)
	}
	return largest
}

func TestResultThatDependsOnTheOrderOfAMapIsNotProved(t *testing.T) {
	for range 20 { // the real order varies too
		r := newRecorder(t)
		provably.ForAll(r, func(a, b int8) bool {
			provably.Given(a < b)
			return lastKey(map[int8]bool{a: true, b: true}) == b
		})
		assert.Empty(t, r.logs)
		if assert.Len(t, r.errors, 1) {
			assert.Regexp(t, `^cannot prove: .*: the result depends on the order in which range visits a map, .* for example with a = `, r.errors[0])
		}
	}
}

func TestBugInEveryOrderOfAMapIsACounterexample(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(a, b int8) bool {
		provably.Given(a < b)
		last := lastKey(map[int8]bool{a: true, b: true})
		return a >= 0 || last != a && last != b
	})
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: a = -1, b = 0"}, r.errors)
}

func TestPanicInOnlySomeOrdersOfAMapIsAlwaysReportedTheSameWay(t *testing.T) {
	for range 20 {
		r := newRecorder(t)
		provably.ForAll(r, func(a, b int8) bool {
			provably.Given(a < b)
			if lastKey(map[int8]bool{a: true, b: true}) == a {
				panic("a is last")
			}
			return false
		})
		assert.Empty(t, r.logs)
		if assert.Len(t, r.errors, 1) {
			assert.Regexp(t, `^cannot prove: .*: the result depends on the order in which range visits a map, .* for example with a = `, r.errors[0])
		}
	}
}

func TestLongLoopInOnlySomeOrdersOfAMapIsAlwaysReportedTheSameWay(t *testing.T) {
	for range 20 {
		r := newRecorder(t)
		provably.ForAll(r, func(a, b int8) bool {
			provably.Given(a < b)
			if lastKey(map[int8]bool{a: true, b: true}) == b {
				return false
			}
			n := 0
			for n < 20 {
				n++
			}
			return n == 20
		})
		assert.Empty(t, r.logs)
		if assert.Len(t, r.errors, 1) {
			assert.Regexp(t, `^cannot prove: .*: the result depends on the order in which range visits a map, .* for example with a = `, r.errors[0])
		}
	}
}

func TestResultThatIsTheSameInEveryOrderIsProved(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(a, b, c int8) bool {
		return largestKey(map[int8]bool{a: true, b: true, c: false}) == max(a, b, c)
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func total(prices map[string]uint8) int {
	sum := 0
	for _, p := range prices {
		sum += int(p)
	}
	return sum
}

func TestMapsCanBeInputs(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(m map[int8]int8, k, v int8) bool {
		before := len(m)
		_, had := m[k]
		if m == nil {
			return !had && before == 0
		}
		m[k] = v
		return m[k] == v && (len(m) == before) == had
	}, provably.MaxLength(3))
	provably.ForAll(r, func(prices map[string]uint8) bool {
		return total(prices) != 7
	}, provably.MaxLength(2))
	provably.ForAll(r, func(m map[int8]int8) bool {
		return len(m) != 2 || m[1] != 5 || m[2] != 6
	}, provably.MaxLength(2))
	provably.ForAll(r, func(m map[int8]int8) bool { return m != nil }, provably.MaxLength(2))
	provably.ForAll(r, func(m map[int8]int8) bool { m[1] = 2; return true }, provably.MaxLength(2))

	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Equal(t, []string{
		`counterexample: prices = map["":7]`,
		"counterexample: m = map[1:5 2:6]",
		"counterexample: m = nil",
	}, r.errors[:3])
	assert.Regexp(t, `^panics with m = nil: assignment to entry in nil map at map_test\.go:`, r.errors[3])
}

func TestMapsOfUnlimitedLengthCannotBeProved(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(m map[int8]int8) bool { return len(m) >= 0 })

	// a condition that only larger maps meet doesn't hide them
	provably.ForAll(r, func(m map[int8]int8) bool {
		provably.Given(len(m) == 9 && m[9] == 9)
		return false
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 2) {
		for _, e := range r.errors {
			assert.Contains(t, e, "map m may have more than 8 entries; say how long to cover with provably.MaxLength")
		}
	}
}

func TestSameGivesEachFunctionItsOwnMap(t *testing.T) {
	r := newRecorder(t)
	provably.Same(r,
		func(m map[int8]int8) int { clear(m); return 0 },
		func(m map[int8]int8) int { return len(m) }, provably.MaxLength(1))
	provably.Same(r, func(x int) map[int]int { return nil }, func(x int) map[int]int { return nil })
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{
		"counterexample: m = map[0:0]",
		"provably.Same: can't compare results of type map[int]int; use ForAll and compare them there",
	}, r.errors)
}

func TestLoopThatAddsToItsMapIsNotProved(t *testing.T) {
	for range 20 { // Go may visit the new entry or not
		r := newRecorder(t)
		provably.ForAll(r, func(a int8) bool {
			m := map[int8]bool{a: true}
			rounds := 0
			for range m {
				rounds++
				m[a+1] = true
			}
			return rounds == 1
		})
		assert.Empty(t, r.logs)
		if assert.Len(t, r.errors, 1) {
			assert.Regexp(t, `^cannot prove: .*: the result depends on the order in which range visits a map, .* for example with a = `, r.errors[0])
		}
	}
}

func TestLoopThatAddsToItsMapMayVisitTheNewEntry(t *testing.T) {
	for range 20 {
		r := newRecorder(t)
		provably.ForAll(r, func(a int8) bool {
			m := map[int8]bool{a: true}
			rounds := 0
			for range m {
				rounds++
				if rounds == 1 {
					m[a+1] = true
				}
			}
			return rounds == 2
		})
		assert.Empty(t, r.logs)
		assert.Len(t, r.errors, 1)
	}
}

func TestMapInputHasEachKeyOnce(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(m map[string]int8, key string) bool {
		found := 0
		for k := range m {
			if k == key {
				found++
			}
		}
		return found <= 1
	}, provably.MaxLength(2))
	assert.Equal(t, []string{"proved for all inputs up to length 2"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestNilMapIsNeverTooLong(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(m map[int8]bool) bool {
		provably.Given(m == nil)
		return len(m) == 0
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestLongKeysThatStartTheSameAreNotForgotten(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(m map[string]bool) bool {
		for k := range m {
			provably.Given(len(m) == 2 && len(k) == 9)
			for i := range 8 {
				provably.Given(k[i] == 'a')
			}
		}
		return len(m) == 0
	})
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
}

func TestSliceInMapMayShareMemoryWhenAppendedToTwice(t *testing.T) {
	r := newRecorder(t)
	provably.ForAll(r, func(a, b int8) bool {
		groups := map[int8][]int8{1: append([]int8{a, a}, b)}
		first := append(groups[1], 1)
		second := append(groups[1], 2)
		return first[3] == 1 && second[3] == 2
	})
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
}

func TestSameGivesEachFunctionItsOwnSlicesInAMap(t *testing.T) {
	r := newRecorder(t)
	provably.Same(r,
		func(m map[int8][]int8) int8 {
			for _, s := range m {
				for i := range s {
					s[i]++
				}
			}
			return 0
		},
		func(m map[int8][]int8) int8 {
			for _, s := range m {
				if len(s) == 1 && s[0] == 5 {
					return 1
				}
			}
			return 0
		}, provably.MaxLength(1))
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: m = map[0:[5]]"}, r.errors)
}

func TestLoopOverEitherOfTwoMapsMayMissANewEntry(t *testing.T) {
	for range 20 {
		r := newRecorder(t)
		provably.ForAll(r, func(long bool) bool {
			short := map[int8]bool{1: true}
			m := short
			if long {
				m = map[int8]bool{1: true, 2: true, 3: true}
			}
			rounds := 0
			for range m {
				rounds++
				if rounds == 1 {
					short[9] = true
				}
			}
			return long || rounds == 2
		})
		assert.Empty(t, r.logs)
		assert.Len(t, r.errors, 1)
	}
}
