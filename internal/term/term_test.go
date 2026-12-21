package term_test

import (
	"math"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/go-proof/internal/term"
)

func TestSorts(t *testing.T) {
	assert.True(t, term.Bool.IsBool())
	assert.Equal(t, 0, term.Bool.Width())
	assert.Equal(t, 8, term.BV(8).Width())
	assert.Equal(t, "bv64", term.BV(64).String())
	assert.Panics(t, func() { term.BV(0) })
	assert.Panics(t, func() { term.BV(65) })
}

func TestConstantsWrap(t *testing.T) {
	assert.Equal(t, uint64(255), term.Int(8, -1).Value())
	assert.Equal(t, uint64(0x80), term.Int(8, math.MinInt8).Value())
	assert.Equal(t, uint64(1), term.Const(term.BV(8), 257).Value())
	assert.Equal(t, uint64(1), term.Const(term.Bool, 7).Value())
}

func TestSigned(t *testing.T) {
	assert.Equal(t, int64(-1), term.Signed(0xff, 8))
	assert.Equal(t, int64(127), term.Signed(0x7f, 8))
	assert.Equal(t, int64(math.MinInt64), term.Signed(1<<63, 64))
}

func TestSortMismatchPanics(t *testing.T) {
	x8 := term.Var("x", term.BV(8))
	x16 := term.Var("y", term.BV(16))
	b := term.Var("b", term.Bool)
	assert.Panics(t, func() { term.Add(x8, x16) })
	assert.Panics(t, func() { term.Add(b, b) })
	assert.Panics(t, func() { term.And(x8, b) })
	assert.Panics(t, func() { term.Ite(x8, x8, x8) })
}

func TestEvalMissingVariablePanics(t *testing.T) {
	assert.Panics(t, func() { term.Eval(term.Var("x", term.Bool), term.Env{}) })
}

// TestEvalMatchesGo checks every 8-bit operation against Go's own int8 and
// uint8 arithmetic, for all 65,536 pairs of inputs.
func TestEvalMatchesGo(t *testing.T) {
	x := term.Var("x", term.BV(8))
	y := term.Var("y", term.BV(8))
	ops := []struct {
		name string
		t    *term.Term
		want func(a, b int8) uint64
	}{
		{"add", term.Add(x, y), func(a, b int8) uint64 { return uint64(uint8(a + b)) }},
		{"sub", term.Sub(x, y), func(a, b int8) uint64 { return uint64(uint8(a - b)) }},
		{"mul", term.Mul(x, y), func(a, b int8) uint64 { return uint64(uint8(a * b)) }},
		{"neg", term.Neg(x), func(a, b int8) uint64 { return uint64(uint8(-a)) }},
		{"eq", term.Eq(x, y), func(a, b int8) uint64 { return bit(a == b) }},
		{"slt", term.Slt(x, y), func(a, b int8) uint64 { return bit(a < b) }},
		{"sle", term.Sle(x, y), func(a, b int8) uint64 { return bit(a <= b) }},
		{"sgt", term.Sgt(x, y), func(a, b int8) uint64 { return bit(a > b) }},
		{"sge", term.Sge(x, y), func(a, b int8) uint64 { return bit(a >= b) }},
		{"ult", term.Ult(x, y), func(a, b int8) uint64 { return bit(uint8(a) < uint8(b)) }},
		{"ule", term.Ule(x, y), func(a, b int8) uint64 { return bit(uint8(a) <= uint8(b)) }},
		{"ugt", term.Ugt(x, y), func(a, b int8) uint64 { return bit(uint8(a) > uint8(b)) }},
		{"uge", term.Uge(x, y), func(a, b int8) uint64 { return bit(uint8(a) >= uint8(b)) }},
	}
	for _, op := range ops {
		t.Run(op.name, func(t *testing.T) {
			for a := math.MinInt8; a <= math.MaxInt8; a++ {
				for b := math.MinInt8; b <= math.MaxInt8; b++ {
					env := term.Env{"x": uint64(uint8(a)), "y": uint64(uint8(b))}
					got := term.Eval(op.t, env)
					if got != op.want(int8(a), int8(b)) {
						t.Fatalf("%s(%d, %d) = %d, want %d", op.name, a, b, got, op.want(int8(a), int8(b)))
					}
				}
			}
		})
	}
}

func TestEvalBooleans(t *testing.T) {
	p := term.Var("p", term.Bool)
	q := term.Var("q", term.Bool)
	for _, pv := range []bool{false, true} {
		for _, qv := range []bool{false, true} {
			env := term.Env{"p": bit(pv), "q": bit(qv)}
			assert.Equal(t, bit(!pv), term.Eval(term.Not(p), env))
			assert.Equal(t, bit(pv && qv), term.Eval(term.And(p, q), env))
			assert.Equal(t, bit(pv || qv), term.Eval(term.Or(p, q), env))
			assert.Equal(t, bit(!pv || qv), term.Eval(term.Implies(p, q), env))
			assert.Equal(t, bit(pv == qv), term.Eval(term.Eq(p, q), env))
		}
	}
}

func TestEvalIte(t *testing.T) {
	c := term.Var("c", term.Bool)
	ite := term.Ite(c, term.Int(8, 1), term.Int(8, 2))
	assert.Equal(t, uint64(1), term.Eval(ite, term.Env{"c": 1}))
	assert.Equal(t, uint64(2), term.Eval(ite, term.Env{"c": 0}))
}

func TestString(t *testing.T) {
	x := term.Var("x", term.BV(8))
	assert.Equal(t, "(<s x 0:bv8)", term.Slt(x, term.Int(8, 0)).String())
}

func bit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}
