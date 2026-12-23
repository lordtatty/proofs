package prove_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

func TestLoopWithTwoWaysInIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		rounds := 0
		if x == 0 {
			return true
		}
		if x > 10 {
			goto second
		}
	first:
		rounds++
		if rounds > 3 {
			return false
		}
	second:
		rounds++
		if rounds > 5 {
			return false
		}
		goto first
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "unsupported: a loop that goto can enter in more than one place")
	}
}

func TestLoopWrittenWithGotoIsProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		rounds := 0
	again:
		rounds++
		if rounds < 3 || x < 0 && rounds < 5 {
			goto again
		}
		return rounds == 3 || rounds == 5
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestCheckInALoopWithTwoWaysInIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) {
		prove.Check(lowBit(x))
		rounds := 0
		if x == 0 {
			return
		}
		if x > 10 {
			goto second
		}
	first:
		rounds++
		prove.Check(rounds < 3)
	second:
		rounds++
		if rounds > 5 {
			return
		}
		goto first
	})
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
}
