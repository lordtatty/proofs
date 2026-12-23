package prove_test

import (
	"fmt"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

// safely runs f, and returns any panic as an error.
func safely(f func()) (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panicked: %v", r)
		}
	}()
	f()
	return nil
}

func TestRecoveredPanicsAreNotReported(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		err := safely(func() { _ = 10 / x })
		return (err != nil) == (x == 0)
	})
	prove.ForAll(r, func(x int) bool {
		return safely(func() { _ = 10 / x }) == nil
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Equal(t, []string{"counterexample: x = 0"}, r.errors)
}

func TestPanicsThatAreNotRecoveredAreReported(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		defer func() { x++ }()
		return 10/x < 11
	})
	prove.ForAll(r, func(x int) bool {
		defer func() {
			if recover() != nil {
				panic("worse")
			}
		}()
		return 10/x < 11
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 2) {
		assert.Regexp(t, `^panics with x = 0: integer divide by zero at defer_test\.go:\d+:\d+$`, r.errors[0])
		assert.Regexp(t, `^panics with x = 0: panic: worse at defer_test\.go:\d+:\d+$`, r.errors[1])
	}
}

func TestLimitsInDeferredCallsAfterAPanicCount(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) (ok bool) {
		defer func() {
			_ = recover()
			n := 0
			for n < x {
				n++
			}
			ok = n < 1000
		}()
		panic("always")
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "loop runs more than 16 times")
	}
}

func TestSliceUsedOnlyAfterAPanicMayStillShareMemory(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a, b int8) (ok bool) {
		base := append([]int8{a, a}, b)
		first := append(base, 1)
		defer func() {
			_ = recover()
			ok = first[3] == 1
		}()
		_ = append(base, 2)
		panic("always")
	})
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
}

type holder struct{ items []int }

func TestAppendToAnArrayThatOnlyAPanicStillHolds(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) (same bool) {
		h := &holder{}
		defer func() {
			first := h.items[:1]
			h.items = nil
			grown := append(first, x+1) // changes what recover returns
			held := recover().([]int)
			same = len(grown) == 2 && held[1] == x
		}()
		func() {
			items := []int{x, x}
			h.items = items
			panic(items)
		}()
		return true
	})
	assert.Equal(t, []string{"counterexample: x = 0"}, r.errors)
	assert.Empty(t, r.logs)
}
