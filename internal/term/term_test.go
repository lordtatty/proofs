package term_test

import (
	"math"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/term"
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
		{"sdiv", term.Sdiv(x, y), func(a, b int8) uint64 { return ifNonZero(b, func() int8 { return a / b }) }},
		{"srem", term.Srem(x, y), func(a, b int8) uint64 { return ifNonZero(b, func() int8 { return a % b }) }},
		{"udiv", term.Udiv(x, y), func(a, b int8) uint64 { return udiv(uint8(a), uint8(b)) }},
		{"urem", term.Urem(x, y), func(a, b int8) uint64 { return urem(uint8(a), uint8(b)) }},
		{"and", term.BvAnd(x, y), func(a, b int8) uint64 { return u(a & b) }},
		{"or", term.BvOr(x, y), func(a, b int8) uint64 { return u(a | b) }},
		{"xor", term.BvXor(x, y), func(a, b int8) uint64 { return u(a ^ b) }},
		{"not", term.BvNot(x), func(a, b int8) uint64 { return u(^a) }},
		{"shl", term.Shl(x, y), func(a, b int8) uint64 { return u(a << uint8(b)) }},
		{"lshr", term.Lshr(x, y), func(a, b int8) uint64 { return uint64(uint8(a) >> uint8(b)) }},
		{"ashr", term.Ashr(x, y), func(a, b int8) uint64 { return u(a >> uint8(b)) }},
		{"sext", term.Trunc(term.SignExt(x, 16), 8), func(a, b int8) uint64 { return u(int8(int16(a))) }},
		{"sext-high", term.Trunc(term.Lshr(term.SignExt(x, 16), term.Int(16, 8)), 8),
			func(a, b int8) uint64 { return uint64(uint8(uint16(int16(a)) >> 8)) }},
		{"zext-high", term.Trunc(term.Lshr(term.ZeroExt(x, 16), term.Int(16, 8)), 8),
			func(a, b int8) uint64 { return 0 }},
		{"resize", term.Resize(term.Mul(term.Resize(x, 32, true), term.Resize(y, 32, false)), 8, true),
			func(a, b int8) uint64 { return u(int8(int32(a) * int32(uint8(b)))) }},
	}
	for _, op := range ops {
		t.Run(op.name, func(t *testing.T) {
			steps := term.StepsOf(op.t, y)
			for a := math.MinInt8; a <= math.MaxInt8; a++ {
				for b := math.MinInt8; b <= math.MaxInt8; b++ {
					env := term.Env{"x": uint64(uint8(a)), "y": uint64(uint8(b))}
					if b == 0 && (op.name == "sdiv" || op.name == "srem") {
						continue // Go panics; see TestDivisionByZero
					}
					got := term.Eval(op.t, env)
					if inSteps := steps.EvalAll(env); inSteps[0] != got || inSteps[1] != env["y"] {
						t.Fatalf("%s(%d, %d) = %d, and %d in steps", op.name, a, b, got, inSteps[0])
					}
					if got != op.want(int8(a), int8(b)) {
						t.Fatalf("%s(%d, %d) = %d, want %d", op.name, a, b, got, op.want(int8(a), int8(b)))
					}
				}
			}
		})
	}
}

// 8-bit shifts can't tell a count of 64 or more from its low bits.
func TestEvalShiftsBy64BitCounts(t *testing.T) {
	x, n := term.Var("x", term.BV(64)), term.Var("n", term.BV(64))
	const v = 0x8000_0000_0000_0f01
	for _, by := range []uint64{0, 1, 31, 32, 33, 63, 64, 65, 128, 1 << 32, 1 << 63, math.MaxUint64} {
		env := term.Env{"x": v, "n": by}
		signed := term.Signed(v, 64)
		assert.Equal(t, uint64(v)<<by, term.Eval(term.Shl(x, n), env), by)
		assert.Equal(t, uint64(v)>>by, term.Eval(term.Lshr(x, n), env), by)
		assert.Equal(t, uint64(signed>>by), term.Eval(term.Ashr(x, n), env), by)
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

func u(v int8) uint64 { return uint64(uint8(v)) }

// ifNonZero runs a signed division, or gives the value term.Eval defines
// for division by zero (which Go would panic on): checked separately.
func ifNonZero(b int8, f func() int8) uint64 {
	if b == 0 {
		return ^uint64(0) // placeholder; see TestDivisionByZero
	}
	return u(f())
}

func udiv(a, b uint8) uint64 {
	if b == 0 {
		return 0xff
	}
	return uint64(a / b)
}

func urem(a, b uint8) uint64 {
	if b == 0 {
		return uint64(a)
	}
	return uint64(a % b)
}

func TestDivisionByZero(t *testing.T) {
	x := term.Var("x", term.BV(8))
	zero := term.Int(8, 0)
	for _, v := range []int8{-128, -5, 0, 7, 127} {
		env := term.Env{"x": u(v)}
		assert.Equal(t, uint64(0xff), term.Eval(term.Udiv(x, zero), env))
		assert.Equal(t, u(v), term.Eval(term.Urem(x, zero), env))
		assert.Equal(t, u(v), term.Eval(term.Srem(x, zero), env))
		wantQ := u(-1)
		if v < 0 {
			wantQ = 1
		}
		assert.Equal(t, wantQ, term.Eval(term.Sdiv(x, zero), env), "%d / 0", v)
	}
}

func bit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func TestOperationsOnConstantsGiveAConstant(t *testing.T) {
	sum := term.Add(term.Int(8, 100), term.Int(8, 100))
	assert.Equal(t, term.Int(8, -56), sum)
	assert.Equal(t, term.True(), term.Slt(sum, term.Int(8, 0)))
}

func TestKnownSideDecidesTheFormula(t *testing.T) {
	p, x, y := term.Var("p", term.Bool), term.Var("x", term.BV(8)), term.Var("y", term.BV(8))
	cases := []struct {
		name      string
		got, want *term.Term
	}{
		{"false && p", term.And(term.False(), p), term.False()},
		{"p && false", term.And(p, term.False()), term.False()},
		{"true && p", term.And(term.True(), p), p},
		{"p && true", term.And(p, term.True()), p},
		{"true || p", term.Or(term.True(), p), term.True()},
		{"p || true", term.Or(p, term.True()), term.True()},
		{"false || p", term.Or(term.False(), p), p},
		{"p || false", term.Or(p, term.False()), p},
		{"if true", term.Ite(term.True(), x, y), x},
		{"if false", term.Ite(term.False(), x, y), y},
		{"both sides the same", term.Ite(p, x, x), x},
		{"both sides the same constant", term.Ite(p, term.Int(8, 5), term.Int(8, 5)), term.Int(8, 5)},
		{"x == x", term.Eq(x, x), term.True()},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) { assert.Equal(t, c.want, c.got) })
	}
}
