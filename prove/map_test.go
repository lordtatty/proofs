package prove_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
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
		prove.ForAll(r, func(a, b int8) bool {
			prove.Given(a < b)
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
	prove.ForAll(r, func(a, b int8) bool {
		prove.Given(a < b)
		last := lastKey(map[int8]bool{a: true, b: true})
		return a >= 0 || last != a && last != b
	})
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: a = -1, b = 0"}, r.errors)
}

func TestPanicInOnlySomeOrdersOfAMapIsAlwaysReportedTheSameWay(t *testing.T) {
	for range 20 {
		r := newRecorder(t)
		prove.ForAll(r, func(a, b int8) bool {
			prove.Given(a < b)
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
		prove.ForAll(r, func(a, b int8) bool {
			prove.Given(a < b)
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
	prove.ForAll(r, func(a, b, c int8) bool {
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
	prove.ForAll(r, func(m map[int8]int8, k, v int8) bool {
		before := len(m)
		_, had := m[k]
		if m == nil {
			return !had && before == 0
		}
		m[k] = v
		return m[k] == v && (len(m) == before) == had
	}, prove.MaxLength(3))
	prove.ForAll(r, func(prices map[string]uint8) bool {
		return total(prices) != 7
	}, prove.MaxLength(2))
	prove.ForAll(r, func(m map[int8]int8) bool {
		return len(m) != 2 || m[1] != 5 || m[2] != 6
	}, prove.MaxLength(2))
	prove.ForAll(r, func(m map[int8]int8) bool { return m != nil }, prove.MaxLength(2))
	prove.ForAll(r, func(m map[int8]int8) bool { m[1] = 2; return true }, prove.MaxLength(2))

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
	prove.ForAll(r, func(m map[int8]int8) bool { return len(m) >= 0 })

	// a condition that only larger maps meet doesn't hide them
	prove.ForAll(r, func(m map[int8]int8) bool {
		prove.Given(len(m) == 9 && m[9] == 9)
		return false
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 2) {
		for _, e := range r.errors {
			assert.Contains(t, e, "map m may have more than 8 entries; say how long to cover with prove.MaxLength")
		}
	}
}

func TestSameGivesEachFunctionItsOwnMap(t *testing.T) {
	r := newRecorder(t)
	prove.Same(r,
		func(m map[int8]int8) int { clear(m); return 0 },
		func(m map[int8]int8) int { return len(m) }, prove.MaxLength(1))
	prove.Same(r, func(x int) map[int]int { return nil }, func(x int) map[int]int { return nil })
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{
		"counterexample: m = map[0:0]",
		"prove.Same: can't compare results of type map[int]int; use ForAll and compare them there",
	}, r.errors)
}

func TestLoopThatAddsToItsMapIsNotProved(t *testing.T) {
	for range 20 { // Go may visit the new entry or not
		r := newRecorder(t)
		prove.ForAll(r, func(a int8) bool {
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
		prove.ForAll(r, func(a int8) bool {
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
	prove.ForAll(r, func(m map[string]int8, key string) bool {
		found := 0
		for k := range m {
			if k == key {
				found++
			}
		}
		return found <= 1
	}, prove.MaxLength(2))
	assert.Equal(t, []string{"proved for all inputs up to length 2"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestNilMapIsNeverTooLong(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(m map[int8]bool) bool {
		prove.Given(m == nil)
		return len(m) == 0
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestLongKeysThatStartTheSameAreNotForgotten(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(m map[string]bool) bool {
		for k := range m {
			prove.Given(len(m) == 2 && len(k) == 9)
			for i := range 8 {
				prove.Given(k[i] == 'a')
			}
		}
		return len(m) == 0
	})
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
}

func TestSliceInMapMayShareMemoryWhenAppendedToTwice(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a, b int8) bool {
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
	prove.Same(r,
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
		}, prove.MaxLength(1))
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: m = map[0:[5]]"}, r.errors)
}

func TestLoopOverEitherOfTwoMapsMayMissANewEntry(t *testing.T) {
	for range 20 {
		r := newRecorder(t)
		prove.ForAll(r, func(long bool) bool {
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

func TestAppendToAnArrayThatALaterRoundOfARangeOverAMapReads(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		shared := []int{x, x}
		m := map[int][]int{0: shared, 1: shared}
		sum := 0
		for _, s := range m { // the first round changes what the second reads
			sum += s[1]
			sum += len(append(s[:1], x+1))
		}
		return sum == x+x+4
	})
	assert.Equal(t, []string{"counterexample: x = 0"}, r.errors)
	assert.Empty(t, r.logs)
}

func TestCheckSeesAnAppendInAnEarlierRoundOfARangeOverAMap(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) {
		shared := []int{x, x}
		m := map[int][]int{0: shared, 1: shared}
		for _, s := range m {
			prove.Check(s[1] == x)
			prove.Check(len(append(s[:1], x+1)) == 2)
		}
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "prove.Check(s[1] == x)")
	}
}

func equalKeysInALiteral(k string) int { return map[string]int{k: 1, "k": 2}["k"] }

// firstTable has equal keys too, which the compiler can't see.
var firstTable = map[int]int{equalKeysInALiteral(""): 1, 2: 5}

func TestWhichOfTwoEqualKeysInAMapLiteralGoSetsLastIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(k string) bool { return equalKeysInALiteral(k) == 2 }, prove.MaxLength(2)) // Go's compiler sets it first
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: map_test\.go:\d+:\d+: the result depends on which of two equal keys in a map literal Go sets last, which Go doesn't promise, for example with k = "k"; set one of them in a statement of its own afterwards$`, r.errors[0])
	}

	r = newRecorder(t)
	prove.ForAll(r, func(x int) bool { return firstTable[2] == 5 })
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "package-level variable firstTable, whose first value isn't certain")
	}
}

func TestLaterEntryOfAMapReplacesOneInItsLiteral(t *testing.T) {
	prove.ForAll(t, func(k int) bool {
		m := map[int]int{k: 1, k + 1: 5}
		m[3] = 2
		return m[3] == 2
	})
}
