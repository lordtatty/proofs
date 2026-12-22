package prove_test

import (
	"fmt"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

// evenHalf panics, saying why, for odd x.
func evenHalf(x int8) int8 {
	if x%2 != 0 {
		panic(fmt.Sprintf("evenHalf: %d is odd", x))
	}
	return x / 2
}

func TestPanicWithAWorkedOutMessageThatCantHappenIsProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int8) bool {
		return evenHalf(x&^1)*2 == x&^1
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestPanicWithAWorkedOutMessageIsReportedWithTheInputThatCausesIt(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int8) bool {
		prove.Given(x >= 0 && x <= 1)
		return evenHalf(x) == 0
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with x = 1: panic at message_test\.go:\d+:\d+$`, r.errors[0])
	}
}

func TestPanicMessageThatIsRecoveredAndReadIsNotSkipped(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int8) (ok bool) {
		defer func() {
			if msg := recover(); msg != nil {
				ok = msg == "evenHalf: 1 is odd"
			}
		}()
		prove.Given(x >= 0 && x <= 3)
		evenHalf(x)
		return true
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: .*fmt/print\.go:\d+:\d+: unsupported: type unsafe\.Pointer$`, r.errors[0])
	}
}

// counted adds one to *n each time it is printed.
type counted struct{ n *int }

func (c counted) String() string {
	*c.n++
	return "counted"
}

func TestMessageWorkedOutBeforeTheCodeIsSureToPanicIsNotSkipped(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		prove.Given(x >= 0)
		printed := 0
		msg := fmt.Sprintf("%v", counted{&printed})
		if x < 0 {
			panic(msg)
		}
		return printed == 0
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: .*fmt/print\.go:\d+:\d+: unsupported: type unsafe\.Pointer$`, r.errors[0])
	}
}
