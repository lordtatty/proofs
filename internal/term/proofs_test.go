package term_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/internal/term"
	"github.com/lordtatty/proofs/prove"
)

// Package prove relies on the code proved here, so a bug in it could hide itself.
// These add to the ordinary tests, and don't replace any. Each proof has a
// twin with a mistake in it, which must be found.

func validWidth(width int) bool { return width >= 1 && width <= 64 }

func TestProofSignedMatchesGosOwnConversions(t *testing.T) {
	prove.ForAll(t, func(v uint64) bool {
		return term.Signed(v, 8) == int64(int8(v)) &&
			term.Signed(v, 16) == int64(int16(v)) &&
			term.Signed(v, 32) == int64(int32(v)) &&
			term.Signed(v, 64) == int64(v)
	})
}

func TestProofSignedKeepsTheLowBitsAndRepeatsTheTopOne(t *testing.T) {
	prove.ForAll(t, func(v uint64, width int) bool {
		prove.Given(validWidth(width))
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
		prove.ForAll(t, func(v uint64) bool { return brokenSigned(v, 8) == int64(int8(v)) })
	})
	assert.Equal(t, []string{"counterexample: v = 128"}, failures)
}

func TestProofMaskHasExactlyTheLowBitsSet(t *testing.T) {
	prove.ForAll(t, func(width, bit int) bool {
		prove.Given(validWidth(width) && bit >= 0 && bit < 64)
		isSet := term.Mask(width)>>bit&1 == 1
		return isSet == (bit < width)
	})
}

func brokenMask(width int) uint64 { return 1<<(width-1) - 1 }

func TestBrokenTwinMaskThatIsABitShort(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(width, bit int) bool {
			prove.Given(validWidth(width) && bit >= 0 && bit < 64)
			isSet := brokenMask(width)>>bit&1 == 1
			return isSet == (bit < width)
		})
	})
	assert.Equal(t, []string{"counterexample: width = 1, bit = 0"}, failures)
}

func TestProofSignedDivisionMatchesGo(t *testing.T) {
	prove.ForAll(t, func(a, b int8) bool {
		prove.Given(b != 0)
		x, y := uint64(uint8(a)), uint64(uint8(b))
		return term.SignedDivRem(term.KindSdiv, x, y, 8) == uint64(uint8(a/b)) &&
			term.SignedDivRem(term.KindSrem, x, y, 8) == uint64(uint8(a%b))
	})
}

// Go panics when dividing by zero, but formulas need an answer: -1, or 1 for
// a negative number, and the remainder is the number itself.
func TestProofSignedDivisionByZeroHasAnAnswer(t *testing.T) {
	prove.ForAll(t, func(a int8) bool {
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
		prove.ForAll(t, func(a, b int8) bool {
			prove.Given(b != 0)
			return brokenRem(uint64(uint8(a)), uint64(uint8(b))) == uint64(uint8(a%b))
		})
	})
	assert.Equal(t, []string{"counterexample: a = 1, b = -2"}, failures)
}

// Terms made only of constants are worked out at once. These check that the
// answers keep to their width, for every width.

func TestProofConstantsAddAndSubtractWrappingAtTheirWidth(t *testing.T) {
	prove.ForAll(t, func(a, b uint64, width int) bool {
		prove.Given(validWidth(width))
		x, y, mask := term.Const(term.BV(width), a), term.Const(term.BV(width), b), term.Mask(width)
		return term.Add(x, y).Value() == (a+b)&mask && term.Sub(x, y).Value() == (a-b)&mask
	})
}

// brokenSum keeps the bits above the width.
func brokenSum(a, b uint64) uint64 { return a + b }

func TestBrokenTwinSumThatDoesntWrap(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(a, b uint64, width int) bool {
			prove.Given(validWidth(width))
			return brokenSum(a, b) == (a+b)&term.Mask(width)
		})
	})
	assert.Equal(t, []string{"counterexample: a = 1, b = 1, width = 1"}, failures)
}

func TestProofConstantsShiftAsGoShiftsTheirBits(t *testing.T) {
	prove.ForAll(t, func(a, n uint64, width int) bool {
		prove.Given(validWidth(width))
		mask := term.Mask(width)
		x, by := term.Const(term.BV(width), a), term.Const(term.BV(width), n)
		return term.Shl(x, by).Value() == (a&mask)<<(n&mask)&mask &&
			term.Lshr(x, by).Value() == (a&mask)>>(n&mask)
	})
}

// brokenShl shifts by the count's low six bits, as some processors do.
func brokenShl(a, n uint64) uint64 { return a << (n & 63) }

func TestBrokenTwinShiftThatWrapsItsCount(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(a, n uint64) bool {
			prove.Given(n < 128)
			return brokenShl(a, n) == a<<n
		})
	})
	assert.Equal(t, []string{"counterexample: a = 1, n = 64"}, failures)
}

func TestProofResizingAConstantKeepsItsValue(t *testing.T) {
	prove.ForAll(t, func(a uint64, from, to int) bool {
		prove.Given(validWidth(from) && validWidth(to) && from <= to)
		x := term.Const(term.BV(from), a)
		return term.ZeroExt(x, to).Value() == a&term.Mask(from) &&
			term.SignExt(x, to).Value() == uint64(term.Signed(a, from))&term.Mask(to) &&
			term.Trunc(term.Const(term.BV(to), a), from).Value() == a&term.Mask(from)
	})
}

// brokenSignExt fills the new bits with zeros.
func brokenSignExt(a uint64, from int) uint64 { return a & term.Mask(from) }

func TestBrokenTwinSignExtensionThatZeroExtends(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(a uint64, from int) bool {
			prove.Given(validWidth(from))
			return brokenSignExt(a, from) == uint64(term.Signed(a, from))
		})
	})
	assert.Equal(t, []string{"counterexample: a = 1, from = 1"}, failures)
}

// The solver's answers are checked against Eval, so what Eval gives must be
// what Go gives. Multiplying and dividing take too long to prove at 64 bits.

func evalOf(op func(a, b *term.Term) *term.Term, a, b uint64) uint64 {
	x, y := term.Var("x", term.BV(64)), term.Var("y", term.BV(64))
	return term.Eval(op(x, y), term.Env{"x": a, "y": b})
}

func TestProofEvalMatchesGosOperators(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(a, b int64) {
		x, y := uint64(a), uint64(b)
		prove.Check(evalOf(term.Add, x, y) == uint64(a+b))
		prove.Check(evalOf(term.Sub, x, y) == uint64(a-b))
		prove.Check(evalOf(term.BvAnd, x, y) == uint64(a&b))
		prove.Check(evalOf(term.BvOr, x, y) == uint64(a|b))
		prove.Check(evalOf(term.BvXor, x, y) == uint64(a^b))
		prove.Check(evalOf(term.Shl, x, y) == x<<y)
		prove.Check(evalOf(term.Lshr, x, y) == x>>y)
		prove.Check(evalOf(term.Ashr, x, y) == uint64(a>>y))
	})
}

func TestProofEvalMatchesGosComparisons(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(a, b int64) {
		x, y := uint64(a), uint64(b)
		prove.Check(evalOf(term.Eq, x, y) == bit(a == b))
		prove.Check(evalOf(term.Slt, x, y) == bit(a < b))
		prove.Check(evalOf(term.Sle, x, y) == bit(a <= b))
		prove.Check(evalOf(term.Sgt, x, y) == bit(a > b))
		prove.Check(evalOf(term.Sge, x, y) == bit(a >= b))
		prove.Check(evalOf(term.Ult, x, y) == bit(x < y))
		prove.Check(evalOf(term.Ule, x, y) == bit(x <= y))
		prove.Check(evalOf(term.Ugt, x, y) == bit(x > y))
		prove.Check(evalOf(term.Uge, x, y) == bit(x >= y))
	})
}

func TestBrokenTwinSignedComparisonOfUnsignedNumbers(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(a, b uint64) bool { return evalOf(term.Slt, a, b) == bit(a < b) })
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "counterexample: ")
	}
}

// Conditions that are known, or repeated, are simplified as they are built.

// condition returns true, false, p or q.
func condition(n uint8) *term.Term {
	switch n {
	case 0:
		return term.True()
	case 1:
		return term.False()
	case 2:
		return term.Var("p", term.Bool)
	}
	return term.Var("q", term.Bool)
}

func TestProofSimplifyingAConditionKeepsItsMeaning(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(a, b, c uint8, p, q bool) {
		prove.Given(a < 4 && b < 4 && c < 4)
		x, y, cond := condition(a), condition(b), condition(c)
		is := func(t *term.Term) bool { return term.Eval(t, term.Env{"p": bit(p), "q": bit(q)}) == 1 }
		prove.Check(is(term.Not(x)) == !is(x))
		prove.Check(is(term.And(x, y)) == (is(x) && is(y)))
		prove.Check(is(term.Or(x, y)) == (is(x) || is(y)))
		prove.Check(is(term.Eq(x, y)) == (is(x) == is(y)))
		prove.Check(is(term.Ite(cond, x, y)) == (is(cond) && is(x) || !is(cond) && is(y)))
	})
}

// brokenAnd gives a where b is false.
func brokenAnd(a, b *term.Term) *term.Term {
	if a.IsFalse() || b.IsFalse() {
		return a
	}
	return term.And(a, b)
}

func TestBrokenTwinAndThatForgetsAFalse(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(a, b uint8) bool {
			prove.Given(a < 2 && b < 2)
			return brokenAnd(condition(a), condition(b)).IsTrue() == (a == 0 && b == 0)
		})
	})
	assert.Equal(t, []string{"counterexample: a = 0, b = 1"}, failures)
}
