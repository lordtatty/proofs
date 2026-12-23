package symex_test

import (
	"math"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
	"github.com/lordtatty/proofs/prove"
)

// Package prove relies on the code proved here, so a bug in it could hide itself.
// These add to the ordinary tests, and don't replace any. Each proof has a
// twin with a mistake in it, which must be found.
//
// The code proved works out the span of numbers a term can be in, and so which
// loops end and which conditions can't be true. A span that leaves a number
// out would leave out inputs too.

// ends is the lowest and highest number of a span.
type ends [2]int64

func (e ends) hold(x int64) bool { return e[0] <= x && x <= e[1] }

// knownOf returns what is known about op(x, y), for 64-bit x and y in spans.
func knownOf(op func(x, y *term.Term) *term.Term, inX, inY ends) symex.Known {
	x, y := term.Var("x", term.BV(64)), term.Var("y", term.BV(64))
	return symex.KnownOf(map[*term.Term][2]int64{x: inX, y: inY}, op(x, y))[0]
}

func spanOf(op func(x, y *term.Term) *term.Term, inX, inY ends) ends {
	is := knownOf(op, inX, inY)
	return ends{is.Low, is.High}
}

func TestProofSpanOfASumHoldsIt(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(x, y int64, inX, inY ends) {
		prove.Given(inX.hold(x) && inY.hold(y))
		prove.Check(spanOf(term.Add, inX, inY).hold(x + y))
	})
}

func TestBrokenTwinSpanOfASumThatWrapsRound(t *testing.T) {
	t.Parallel()
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x, y int64, inX, inY ends) bool {
			prove.Given(inX.hold(x) && inY.hold(y))
			return ends{inX[0] + inY[0], inX[1] + inY[1]}.hold(x + y)
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "counterexample: ")
	}
}

// As x - y is x + -y, this and the proof for sums show that the span of a
// difference holds it. Proving that directly takes much longer.
func TestProofSpanOfADifferenceIsThatOfASum(t *testing.T) {
	prove.ForAll(t, func(inX, inY ends) {
		prove.Given(inX[0] <= inX[1] && inY[0] <= inY[1])
		is := spanOf(term.Sub, inX, inY)
		if inY[0] == math.MinInt64 { // which has no negative
			prove.Check(is == ends{math.MinInt64, math.MaxInt64})
		} else {
			prove.Check(is == spanOf(term.Add, inX, ends{-inY[1], -inY[0]}))
		}
	})
}

func TestBrokenTwinDifferenceThatNegatesTheLowestNumber(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(inX, inY ends) bool {
			prove.Given(inX[0] <= inX[1] && inY[0] <= inY[1])
			return spanOf(term.Sub, inX, inY) == spanOf(term.Add, inX, ends{-inY[1], -inY[0]})
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "-9223372036854775808")
	}
}

func TestProofSpanOfMaskedBitsHoldsThem(t *testing.T) {
	prove.ForAll(t, func(x, y int64, inX, inY ends) {
		prove.Given(inX.hold(x) && inY.hold(y))
		prove.Check(spanOf(term.BvAnd, inX, inY).hold(x & y))
	})
}

func TestBrokenTwinMaskedBitsOfNegativeNumbers(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x, y int64, inX, inY ends) bool {
			prove.Given(inX.hold(x) && inY.hold(y))
			return ends{0, inX[1]}.hold(x & y) // right only if x isn't negative
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "counterexample: ")
	}
}

func TestProofSpanOfAConversionHoldsIt(t *testing.T) {
	prove.ForAll(t, func(x, low, high int32) {
		prove.Given(low <= x && x <= high)
		v := term.Var("v", term.BV(32))
		is := symex.KnownOf(map[*term.Term][2]int64{v: {int64(low), int64(high)}},
			term.Trunc(v, 8), term.ZeroExt(v, 64), term.SignExt(v, 64))
		prove.Check(ends{is[0].Low, is[0].High}.hold(int64(int8(x))))
		prove.Check(ends{is[1].Low, is[1].High}.hold(int64(uint32(x))))
		prove.Check(ends{is[2].Low, is[2].High}.hold(int64(x)))
	})
}

func TestBrokenTwinConversionThatKeepsItsSpan(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x, low, high int32) bool {
			prove.Given(low <= x && x <= high)
			return ends{int64(low), int64(high)}.hold(int64(int8(x)))
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "counterexample: ")
	}
}

// allows reports whether is lets a condition be what it was found to be.
func allows(is symex.Known, holds bool) bool { return holds && is.CanBeTrue || !holds && is.CanBeFalse }

func TestProofComparisonIsRuledOutOnlyWhereItCannotBe(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(x, y int64, inX, inY ends) {
		prove.Given(inX.hold(x) && inY.hold(y))
		prove.Check(allows(knownOf(term.Slt, inX, inY), x < y))
		prove.Check(allows(knownOf(term.Ult, inX, inY), uint64(x) < uint64(y)))
		prove.Check(allows(knownOf(term.Eq, inX, inY), x == y))
	})
}

// brokenLess forgets that the ends can be equal.
func brokenLess(a, b ends) symex.Known {
	return symex.Known{CanBeTrue: a[0] < b[1], CanBeFalse: a[1] > b[0]}
}

func TestBrokenTwinComparisonOfEqualEnds(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x, y int64, inX, inY ends) bool {
			prove.Given(inX.hold(x) && inY.hold(y))
			return allows(brokenLess(inX, inY), x < y)
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "counterexample: ")
	}
}
