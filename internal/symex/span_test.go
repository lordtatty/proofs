package symex_test

import (
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/provably/internal/symex"
	"github.com/lordtatty/provably/internal/term"
)

func TestKnownSpanHoldsEveryValueATermCanHave(t *testing.T) {
	a, b, cond := term.Var("a", term.BV(4)), term.Var("b", term.BV(4)), term.Var("cond", term.Bool)
	numbers := []*term.Term{
		term.Ite(cond, a, b), term.Add(a, b), term.Sub(a, b), term.Mul(a, b), term.BvAnd(a, b), term.BvOr(a, b),
		term.SignExt(a, 7), term.ZeroExt(a, 7), term.ZeroExt(a, 64), term.Trunc(a, 3),
		term.Add(term.SignExt(a, 7), term.ZeroExt(b, 7)),
	}
	low := term.Slt(b, term.Int(4, 3))
	conditions := []*term.Term{
		term.Slt(a, b), term.Ult(a, b), term.Eq(a, b), term.Sge(a, b),
		term.And(term.Slt(a, b), low), term.Or(term.Slt(a, b), low), term.Eq(cond, low),
	}
	eachSpan(func(inA [2]int64) {
		eachSpan(func(inB [2]int64) {
			known := symex.KnownOf(map[*term.Term][2]int64{a: inA, b: inB}, append(numbers, conditions...)...)
			for x := inA[0]; x <= inA[1]; x++ {
				for y := inB[0]; y <= inB[1]; y++ {
					for c := range uint64(2) {
						env := term.Env{"a": uint64(x) & 15, "b": uint64(y) & 15, "cond": c}
						for i, n := range numbers {
							v := term.Signed(term.Eval(n, env), n.Sort().Width())
							if v < known[i].Low || v > known[i].High {
								require.Failf(t, "outside the span", "%v is %d with a = %d, b = %d; known: %+v", n, v, x, y, known[i])
							}
						}
						for i, cnd := range conditions {
							holds, is := term.Eval(cnd, env) == 1, known[len(numbers)+i]
							if holds && !is.CanBeTrue || !holds && !is.CanBeFalse {
								require.Failf(t, "ruled out", "%v is %v with a = %d, b = %d; known: %+v", cnd, holds, x, y, is)
							}
						}
					}
				}
			}
		})
	})
}

func eachSpan(visit func(ends [2]int64)) {
	for low := int64(-8); low < 8; low++ {
		for high := low; high < 8; high++ {
			visit([2]int64{low, high})
		}
	}
}

func TestLengthOfWhatIsLeftOfATextIsKnownToShrink(t *testing.T) {
	length := term.Var("len", term.BV(64))
	rest := term.Sub(length, term.Int(64, 2))
	known := symex.KnownOf(map[*term.Term][2]int64{length: {0, 3}},
		rest, term.Slt(term.Int(64, 1), rest), term.Slt(term.Int(64, 0), rest))
	assert.Equal(t, []symex.Known{{Low: -2, High: 1}, {CanBeFalse: true}, {CanBeTrue: true, CanBeFalse: true}}, known)
}

func TestNothingIsKnownOfASumThatMayNotFitIn64Bits(t *testing.T) {
	x := term.Var("x", term.BV(64))
	known := symex.KnownOf(map[*term.Term][2]int64{x: {0, math.MaxInt64}},
		term.Add(x, x), term.Sub(term.Int(64, -2), x), term.Sub(x, term.Int(64, math.MinInt64)))
	anything := symex.Known{Low: math.MinInt64, High: math.MaxInt64}
	assert.Equal(t, []symex.Known{anything, anything, anything}, known)
}
