package prove_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type digest [3]byte

type numbers []int

var primes = []int{2, 3, 5}

func holdsWhatTheSliceDoes(b []byte) bool {
	if len(b) < 3 {
		return true
	}
	a := [3]byte(b)
	return a[0] == b[0] && a[1] == b[1] && a[2] == b[2]
}

func sameByWayOfAPointer(b []byte) bool {
	return len(b) < 3 || *(*[3]byte)(b) == digest(b)
}

func arrayIsACopy(b []byte) bool {
	if len(b) < 2 {
		return true
	}
	was := b[1]
	a := [2]byte(b)
	b[1]++
	return a[1] == was && b[1] != was
}

func arrayFromTheMiddle(b []byte) bool {
	return len(b) < 3 || [2]byte(b[1:]) == [2]byte{b[1], b[2]}
}

func arrayOfNothing(b []byte) bool { return [0]byte(b) == [0]byte{} }

func panicsOnlyIfTooShort(b []byte) (ok bool) {
	defer func() { ok = (recover() != nil) == (len(b) < 2) }()
	return [2]byte(b)[0] == b[0]
}

func spareRoomIsNotEnough(b []byte) (ok bool) {
	defer func() { ok = recover() != nil }()
	return [2]byte(append(make([]byte, 0, 8), b[:min(len(b), 1)]...))[0] == 1
}

func pointerIsNilIfTheSliceIs(b []byte) (ok bool) {
	defer func() { ok = (recover() != nil) == (b == nil) }()
	return *(*[0]byte)(b) == [0]byte{}
}

func TestTurningASliceIntoAnArray(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, holdsWhatTheSliceDoes, prove.MaxLength(4))
	prove.ForAll(r, sameByWayOfAPointer, prove.MaxLength(4))
	prove.ForAll(r, arrayIsACopy, prove.MaxLength(4))
	prove.ForAll(r, arrayFromTheMiddle, prove.MaxLength(4))
	prove.ForAll(r, arrayOfNothing, prove.MaxLength(4))
	prove.ForAll(r, panicsOnlyIfTooShort, prove.MaxLength(4))
	prove.ForAll(r, spareRoomIsNotEnough, prove.MaxLength(4))
	prove.ForAll(r, pointerIsNilIfTheSliceIs, prove.MaxLength(4))
	prove.ForAll(r, func(x int) bool { return [2]int(numbers{x, 1, 2}) == [2]int{x, 1} })
	prove.ForAll(r, func(x int) bool { return x != 5 || [3]int(primes)[2] == x })
	assert.Empty(t, r.errors)
	assert.Len(t, r.logs, 10)

	for _, rule := range []func([]byte) bool{
		holdsWhatTheSliceDoes, sameByWayOfAPointer, arrayIsACopy, arrayFromTheMiddle, arrayOfNothing,
		panicsOnlyIfTooShort, spareRoomIsNotEnough, pointerIsNilIfTheSliceIs,
	} {
		for _, b := range [][]byte{nil, {}, {1}, {1, 2}, {1, 2, 3}, {4, 3, 2, 1}} {
			assert.True(t, rule(b), "%v", b)
		}
	}
}

func TestSliceTooShortForAnArrayFails(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(b []byte) { prove.Check([4]byte(b)[0] == b[0]) }, prove.MaxLength(4))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `slice is shorter than the array of 4 it is converted to`, r.errors[0])
	}
}

func TestArrayLongerThanTheSlicesCoveredIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(b []byte) {
		if len(b) >= 4 {
			prove.Check([4]byte(b)[3] == 0)
		}
	}, prove.MaxLength(3))
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
}

func TestPointerToAnArrayInsideASliceIsNotSupported(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(b []byte) {
		if len(b) >= 2 {
			(*[2]byte)(b)[0] = 1
			prove.Check(b[0] == 1)
		}
	}, prove.MaxLength(3))
	prove.ForAll(r, func(b []byte) {
		if len(b) >= 2 {
			a := (*[2]byte)(b)
			b[0]++
			prove.Check(*a != [2]byte{b[0], b[1]})
		}
	}, prove.MaxLength(3))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 2) {
		assert.Contains(t, r.errors[0], "unsupported: a pointer to an array inside a slice")
		assert.Contains(t, r.errors[1], "unsupported: a pointer to an array inside a slice")
	}
}
