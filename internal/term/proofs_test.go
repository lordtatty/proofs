package term_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/internal/prooftest"
	"github.com/lordtatty/provably/internal/term"
)

// Provably relies on the code proved here, so a bug in it could hide itself.
// These add to the ordinary tests, and don't replace any. Each proof has a
// twin with a mistake in it, which must be found.

func validWidth(width int) bool { return width >= 1 && width <= 64 }

func TestProofSignedMatchesGosOwnConversions(t *testing.T) {
	provably.ForAll(t, func(v uint64) bool {
		return term.Signed(v, 8) == int64(int8(v)) &&
			term.Signed(v, 16) == int64(int16(v)) &&
			term.Signed(v, 32) == int64(int32(v)) &&
			term.Signed(v, 64) == int64(v)
	})
}

func TestProofSignedKeepsTheLowBitsAndRepeatsTheTopOne(t *testing.T) {
	provably.ForAll(t, func(v uint64, width int) bool {
		provably.Given(validWidth(width))
		s := term.Signed(v, width)
		above := s >> (width - 1) // the top bit and all above it
		return (uint64(s)^v)<<(64-width) == 0 && (above == 0 || above == -1)
	})
}

func brokenSigned(v uint64, width int) int64 {
	shift := 64 - width
	return int64(v << shift >> shift) // shifts back before the conversion
}

func TestBrokenTwinSignedThatLosesTheSign(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		provably.ForAll(t, func(v uint64) bool { return brokenSigned(v, 8) == int64(int8(v)) })
	})
	assert.Equal(t, []string{"counterexample: v = 128"}, failures)
}

func TestProofMaskHasExactlyTheLowBitsSet(t *testing.T) {
	provably.ForAll(t, func(width, bit int) bool {
		provably.Given(validWidth(width) && bit >= 0 && bit < 64)
		isSet := term.Mask(width)>>bit&1 == 1
		return isSet == (bit < width)
	})
}

func brokenMask(width int) uint64 { return 1<<(width-1) - 1 }

func TestBrokenTwinMaskThatIsABitShort(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		provably.ForAll(t, func(width, bit int) bool {
			provably.Given(validWidth(width) && bit >= 0 && bit < 64)
			isSet := brokenMask(width)>>bit&1 == 1
			return isSet == (bit < width)
		})
	})
	assert.Equal(t, []string{"counterexample: width = 1, bit = 0"}, failures)
}

func TestProofSignedDivisionMatchesGo(t *testing.T) {
	provably.ForAll(t, func(a, b int8) bool {
		provably.Given(b != 0)
		x, y := uint64(uint8(a)), uint64(uint8(b))
		return term.SignedDivRem(term.KindSdiv, x, y, 8) == uint64(uint8(a/b)) &&
			term.SignedDivRem(term.KindSrem, x, y, 8) == uint64(uint8(a%b))
	})
}

// Go panics when dividing by zero, but formulas need an answer: -1, or 1 for
// a negative number, and the remainder is the number itself.
func TestProofSignedDivisionByZeroHasAnAnswer(t *testing.T) {
	provably.ForAll(t, func(a int8) bool {
		x, want := uint64(uint8(a)), int8(-1)
		if a < 0 {
			want = 1
		}
		return term.SignedDivRem(term.KindSdiv, x, 0, 8) == uint64(uint8(want)) &&
			term.SignedDivRem(term.KindSrem, x, 0, 8) == x
	})
}

// brokenRem gives the remainder b's sign instead of a's.
func brokenRem(a, b uint64) uint64 {
	absA, absB := a, b
	if a&0x80 != 0 {
		absA = -a & 0xff
	}
	if b&0x80 != 0 {
		absB = -b & 0xff
	}
	r := absA % absB
	if b&0x80 != 0 {
		r = -r & 0xff
	}
	return r
}

func TestBrokenTwinRemainderWithTheWrongSign(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		provably.ForAll(t, func(a, b int8) bool {
			provably.Given(b != 0)
			return brokenRem(uint64(uint8(a)), uint64(uint8(b))) == uint64(uint8(a%b))
		})
	})
	assert.Equal(t, []string{"counterexample: a = 1, b = -2"}, failures)
}
