package prove_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

var sharedLimits = []struct{ limit int8 }{{10}, {20}}

func TestPropertiesCanUseTheRowsOfATable(t *testing.T) {
	r := newRecorder(t)
	for _, tc := range []struct {
		name  string
		limit int8
		cut   func(int8) int8
		extra []int8
	}{
		{"ten", 10, func(x int8) int8 { return min(x, 10) }, nil},
		{"twenty", 20, func(x int8) int8 { return min(x, 20) }, []int8{1, 2}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prove.ForAll(r, func(x int8) bool { return tc.cut(x) <= tc.limit })
			prove.ForAll(r, func(x int8) bool { return len(tc.extra) == 0 || tc.extra[1] == 2 })
		})
	}
	for name, limit := range map[string]int8{"ten": 10, "twenty": 20} {
		prove.ForAll(r, func(x int8) bool { return len(name) >= 3 && min(x, limit) <= 20 })
	}
	for _, tc := range sharedLimits {
		limit := tc.limit
		prove.ForAll(r, func(x int8) bool { return min(x, limit) <= tc.limit })
		prove.Same(r, func(x int8) int8 { return min(x, limit) }, func(x int8) int8 { return min(tc.limit, x) })
	}
	for _, limit := range [...]int8{10, 20} {
		tc := limit
		prove.ForAll(r, func(x int8) bool { return min(x, tc) <= limit })
	}
	fixed := []int8{10, 20}
	first := fixed[0]
	prove.ForAll(r, func(x int8) bool { return min(x, first) <= 10 })
	var double func(int8) int8
	if t.Name() == "" {
		t.Skip()
	}
	two := int8(2)
	double = func(x int8) int8 { return x * two }
	prove.ForAll(r, func(x int8) bool { return double(x) == 2*x })
	limits, highest := []int8{10, 20}, int8(20)
	t.Run("in a subtest", func(t *testing.T) {
		for _, limit := range limits {
			most := highest
			prove.ForAll(r, func(x int8) bool { return min(x, limit) <= most })
		}
	})
	assert.Empty(t, r.errors)
	assert.Len(t, r.logs, 16)
}

func TestACounterexampleSaysWhichRowItIsFor(t *testing.T) {
	r := newRecorder(t)
	for _, tc := range []struct{ limit int8 }{{10}, {20}} {
		prove.ForAll(r, func(x int8) bool { return min(x, 15) != tc.limit })
	}
	for _, limit := range []int8{10, 20} {
		prove.ForAll(r, func(x int8) bool { return x != limit })
	}
	for _, limit := range map[string]int8{"a": 3, "b": 4} {
		prove.ForAll(r, func(x int8) bool { return x/limit < 127/limit })
	}
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{
		"counterexample: x = 10",
		"cannot prove: tc may be any row of its table, and one breaks this, for example with x = 10, tc = row 1 of its table; to prove one row at a time, run each with t.Run, under a name from the row that no other has",
		"counterexample: x = 10",
		"counterexample: x = 20",
	}, r.errors[:4])
	assert.Len(t, r.errors, 6)
}

func TestARowThatBreaksThePropertyIsFoundPastOneThatMayNot(t *testing.T) {
	r := newRecorder(t)
	for _, tc := range []int8{1, 2} {
		prove.ForAll(r, func(x int8) bool {
			if tc == 1 && x == 6 {
				for _, first := range map[int8]bool{1: true, 2: false} {
					return first // Go may visit either first
				}
			}
			return tc != 2 || x != 5
		})
	}
	assert.Len(t, r.errors, 2)
	assert.Contains(t, r.errors[0], "cannot prove: ")
	assert.Contains(t, r.errors[0], "map")
	assert.Equal(t, "counterexample: x = 5", r.errors[1])
}

func TestARowThatCoversNoInputsIsNotProved(t *testing.T) {
	r := newRecorder(t)
	for _, limit := range []int8{-128, 5} {
		prove.ForAll(r, func(x int8) bool {
			prove.Given(x < limit)
			return x < limit
		})
	}
	assert.Empty(t, r.logs)
	const want = "cannot prove: the Given conditions can never all be true with limit = row 1 of its table, so no input is covered"
	assert.Equal(t, []string{want, want}, r.errors)
}

func TestRowsThatMayChangeAreNotProved(t *testing.T) {
	r := newRecorder(t)
	changedLater := []int8{1, 1}
	for i, limit := range changedLater {
		prove.ForAll(r, func(x int8) bool { return limit == 1 })
		changedLater[1-i] = 2
	}
	changedBefore := []int8{1, 1}
	if t.Name() != "" {
		changedBefore[0] = 2
	}
	for _, limit := range changedBefore {
		prove.ForAll(r, func(x int8) bool { return limit == 1 })
	}
	changedElsewhere := []int8{1, 1}
	func() { changedElsewhere[0] = 2 }()
	for _, limit := range changedElsewhere {
		prove.ForAll(r, func(x int8) bool { return limit == 1 })
	}
	for _, list := range [][]int8{{1}, {1}} {
		func() { list[0] = 2 }()
		prove.ForAll(r, func(x int8) bool { return list[0] == 1 })
	}
	for _, list := range [][]int8{{1}, {1}} {
		prove.ForAll(r, func(x int8) bool { list[0]++; return list[0] == 2 })
	}
	changedInside := []int8{1, 1}
	t.Run("in a subtest", func(t *testing.T) {
		for i, limit := range changedInside {
			prove.ForAll(r, func(x int8) bool { return limit == 1 })
			changedInside[1-i] = 2
		}
	})
	var shared int8
	for _, limit := range []int8{1, 2} {
		shared = limit
		prove.ForAll(r, func(x int8) bool { return shared == limit })
	}
	for _, limit := range []int{1, len(t.Name())} {
		prove.ForAll(r, func(x int8) bool { return limit == 1 })
	}
	for _, row := range []struct{ limit int8 }{{1}, {1}} {
		row.limit++
		prove.ForAll(r, func(x int8) bool { return row.limit == 1 })
	}
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 18)
	for _, e := range r.errors {
		assert.Contains(t, e, "from outside it, which isn't set just once, before it, to a value worked out from constants, a function or a row of a table of them")
	}
}

// These take an int, as running the property on every int8 would find the
// mistake however the proof went wrong.
func TestARowReadBeforeItsTableChangesIsNotTakenForTheNewOne(t *testing.T) {
	r := newRecorder(t)
	limits := []int8{10, 20}
	first := limits[0]
	limits[0] = 99
	second := limits[0]
	prove.ForAll(r, func(x int) bool { return second == 99 }) // so the table is known
	prove.ForAll(r, func(x int) bool { return first == 99 })
	prove.ForAll(r, func(x int) bool { return second == 99 && first == 99 })
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Len(t, r.errors, 2)
}

func TestPointersFromOneTableAreEqualWhereverTheyAreRead(t *testing.T) {
	r := newRecorder(t)
	pointers := []*int8{new(int8), new(int8)}
	first, again, second := pointers[0], pointers[0], pointers[1]
	prove.ForAll(r, func(x int) bool { return first == again && first != second })
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	for _, a := range pointers {
		for _, b := range pointers {
			prove.ForAll(r, func(x int) bool { return a != b })
		}
	}
	shared := new(int8)
	some, others := []*int8{shared}, []*int8{shared}
	for _, a := range some {
		for _, b := range others {
			prove.ForAll(r, func(x int) bool { return a != b })
		}
	}
	assert.Len(t, r.logs, 1)
	assert.Len(t, r.errors, 5)
}

func counter() func() int {
	calls := 0
	return func() int { calls++; return calls }
}

func TestARowMadeByAClosureIsNotProved(t *testing.T) {
	r := newRecorder(t)
	calls := 0
	count, next := func() int { calls++; return calls }, counter()
	count()
	next()
	for _, limit := range []int{count()} {
		prove.ForAll(r, func(x int) bool { return limit == 1 }) // it is 2
	}
	for _, limit := range []int{next()} {
		prove.ForAll(r, func(x int) bool { return limit == 1 }) // so is this
	}
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 2)
}
