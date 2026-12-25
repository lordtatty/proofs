package solve_test

import (
	"fmt"
	"math"
	"math/rand"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/term"
)

// abs builds the formula for
//
//	func Abs(x int) int {
//		if x < 0 {
//			return -x
//		}
//		return x
//	}
func abs(x *term.Term) *term.Term {
	zero := term.Int(64, 0)
	return term.Ite(term.Slt(x, zero), term.Neg(x), x)
}

// TestAbsCounterexample asks: is there an x where Abs(x) >= 0 is false?
// There is exactly one, the most negative int64, whose negation overflows
// back to itself.
func TestAbsCounterexample(t *testing.T) {
	x := term.Var("x", term.BV(64))
	property := term.Sge(abs(x), term.Int(64, 0))

	model, found := check(term.Not(property))

	require.True(t, found, "expected a counterexample")
	assert.Equal(t, int64(math.MinInt64), term.Signed(model["x"], 64))
}

// TestAbsFixedPropertyIsProved asks the same question about the corrected
// property "x == MinInt64 || Abs(x) >= 0". No x breaks it, so it is proved
// for all 2^64 inputs.
func TestAbsFixedPropertyIsProved(t *testing.T) {
	x := term.Var("x", term.BV(64))
	property := term.Or(
		term.Eq(x, term.Int(64, math.MinInt64)),
		term.Sge(abs(x), term.Int(64, 0)),
	)

	_, found := check(term.Not(property))

	assert.False(t, found, "expected no counterexample")
}

func TestSimpleEquation(t *testing.T) {
	// x + 3 == 10 has the single answer 7.
	x := term.Var("x", term.BV(8))
	model, found := check(term.Eq(term.Add(x, term.Int(8, 3)), term.Int(8, 10)))
	require.True(t, found)
	assert.Equal(t, uint64(7), model["x"])
}

func TestMultiplicationWraps(t *testing.T) {
	// Find a non-zero 8-bit x with x * 2 == 0: only 128 works, by overflow.
	x := term.Var("x", term.BV(8))
	model, found := check(
		term.Not(term.Eq(x, term.Int(8, 0))),
		term.Eq(term.Mul(x, term.Int(8, 2)), term.Int(8, 0)),
	)
	require.True(t, found)
	assert.Equal(t, uint64(128), model["x"])
}

func TestContradiction(t *testing.T) {
	x := term.Var("x", term.BV(16))
	_, found := check(
		term.Slt(x, term.Int(16, 0)),
		term.Sgt(x, term.Int(16, 0)),
	)
	assert.False(t, found)
}

func TestBooleanVariables(t *testing.T) {
	p := term.Var("p", term.Bool)
	q := term.Var("q", term.Bool)
	model, found := check(term.Or(p, q), term.Not(p))
	require.True(t, found)
	assert.Equal(t, uint64(0), model["p"])
	assert.Equal(t, uint64(1), model["q"])
}

func TestPanicsOnBadInput(t *testing.T) {
	assert.Panics(t, func() { check(term.Var("x", term.BV(8))) }, "non-boolean assertion")
	assert.Panics(t, func() {
		check(term.Eq(term.Var("x", term.Bool), term.Eq(term.Var("x", term.BV(8)), term.Int(8, 0))))
	}, "same name, different sorts")
}

// TestAgreesWithEval is the main correctness check for the circuits. It
// builds thousands of random formulas, picks random inputs, and works out
// the right answer with term.Eval. Then it asks the solver two questions:
// "with these inputs, can the formula equal the right answer?" (must be
// yes) and "can it equal anything else?" (must be no).
func TestAgreesWithEval(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	for iter := range 2000 {
		width := 1 + rng.Intn(8)
		names := []string{"a", "b", "c"}
		f := randomTerm(rng, term.BV(width), names, 4)

		env := term.Env{}
		var fixed []*term.Term
		for _, n := range names {
			env[n] = rng.Uint64() & (1<<width - 1)
			fixed = append(fixed, term.Eq(term.Var(n, term.BV(width)), term.Const(term.BV(width), env[n])))
		}
		want := term.Const(term.BV(width), term.Eval(f, env))

		_, found := check(append(fixed, term.Eq(f, want))...)
		require.True(t, found, "iteration %d: %v should be able to equal %v with %v", iter, f, want, env)

		_, found = check(append(fixed, term.Not(term.Eq(f, want)))...)
		require.False(t, found, "iteration %d: %v should only equal %v with %v", iter, f, want, env)
	}
}

// randomTerm builds a random bit-vector formula of sort s over the named
// variables, all of which have sort s.
func randomTerm(rng *rand.Rand, s term.Sort, names []string, depth int) *term.Term {
	if depth <= 0 || rng.Intn(4) == 0 {
		if rng.Intn(3) == 0 {
			return term.Const(s, rng.Uint64())
		}
		return term.Var(names[rng.Intn(len(names))], s)
	}
	x := randomTerm(rng, s, names, depth-1)
	y := randomTerm(rng, s, names, depth-1)
	switch rng.Intn(19) {
	case 0:
		return term.Add(x, y)
	case 1:
		return term.Sub(x, y)
	case 2:
		return term.Mul(x, y)
	case 3:
		return term.Neg(x)
	case 4:
		return term.Ite(randomCondition(rng, s, names, depth-1), x, y)
	case 5:
		return term.Ite(term.Slt(x, y), y, x)
	case 6:
		return term.Udiv(x, y)
	case 7:
		return term.Urem(x, y)
	case 8:
		return term.Sdiv(x, y)
	case 9:
		return term.Srem(x, y)
	case 10:
		return term.BvAnd(x, y)
	case 11:
		return term.BvOr(x, y)
	case 12:
		return term.BvXor(x, y)
	case 13:
		return term.BvNot(x)
	case 14:
		return term.Shl(x, y)
	case 15:
		return term.Lshr(x, y)
	case 16:
		return term.Ashr(x, y)
	case 17:
		// Round trip through a wider width.
		w := s.Width() + 1 + rng.Intn(4)
		return term.Trunc(term.Add(term.SignExt(x, w), term.ZeroExt(y, w)), s.Width())
	default:
		return term.Trunc(term.Lshr(term.SignExt(x, s.Width()+3), term.Int(s.Width()+3, 2)), s.Width())
	}
}

// randomCondition builds a random boolean formula comparing terms of sort s.
func randomCondition(rng *rand.Rand, s term.Sort, names []string, depth int) *term.Term {
	x := randomTerm(rng, s, names, depth-1)
	y := randomTerm(rng, s, names, depth-1)
	switch rng.Intn(5) {
	case 0:
		return term.Eq(x, y)
	case 1:
		return term.Ult(x, y)
	case 2:
		return term.Slt(x, y)
	case 3:
		return term.And(term.Sle(x, y), term.Not(term.Eq(x, y)))
	default:
		return term.Or(term.Ule(x, y), term.Sgt(x, y))
	}
}

// The tests below ask about 64-bit calculations that are only quick to
// settle if the circuits are built well. Otherwise they run until the test
// times out.

func TestTheSameCalculationMadeTwiceIsEqual(t *testing.T) {
	// given (a+b)*c, built from scratch each time
	calculation := func() *term.Term {
		a, b, c := term.Var("a", term.BV(64)), term.Var("b", term.BV(64)), term.Var("c", term.BV(64))
		return term.Mul(term.Add(a, b), c)
	}

	// when looking for values where two of them differ
	_, found := check(term.Not(term.Eq(calculation(), calculation())))

	// then there are none
	assert.False(t, found)
}

func TestMultiplyingInEitherOrderIsEqual(t *testing.T) {
	a, b := term.Var("a", term.BV(64)), term.Var("b", term.BV(64))

	_, found := check(term.Not(term.Eq(term.Mul(a, b), term.Mul(b, a))))

	assert.False(t, found)
}

func TestQuotientAndRemainderMakeUpTheNumberDivided(t *testing.T) {
	x, y := term.Var("x", term.BV(64)), term.Var("y", term.BV(64))
	whole := term.Add(term.Mul(term.Udiv(x, y), y), term.Urem(x, y))

	_, found := check(term.Not(term.Eq(y, term.Int(64, 0))), term.Not(term.Eq(whole, x)))

	assert.False(t, found)
}

func TestSignedQuotientAndRemainderMakeUpTheNumberDivided(t *testing.T) {
	x, y := term.Var("x", term.BV(64)), term.Var("y", term.BV(64))
	whole := term.Add(term.Mul(term.Sdiv(x, y), y), term.Srem(x, y))

	_, found := check(term.Not(term.Eq(y, term.Int(64, 0))), term.Not(term.Eq(whole, x)))

	assert.False(t, found)
}

func TestQuotientAndRemainderAreNeverMoreThanTheNumberDivided(t *testing.T) {
	x, y := term.Var("x", term.BV(64)), term.Var("y", term.BV(64))
	more := term.Or(term.Ugt(term.Udiv(x, y), x), term.Ugt(term.Urem(x, y), x))

	_, found := check(term.Not(term.Eq(y, term.Int(64, 0))), more)

	assert.False(t, found)
}

// TestDivisionHasExactlyOneAnswer covers every pair of 4-bit numbers, and
// the extremes at 64 bits. Division is described to the solver by a rule
// about its answers, so the rule must allow the right one and no other.
func TestDivisionHasExactlyOneAnswer(t *testing.T) {
	t.Parallel()
	ops := map[string]func(a, b *term.Term) *term.Term{
		"Udiv": term.Udiv, "Urem": term.Urem, "Sdiv": term.Sdiv, "Srem": term.Srem,
	}
	numbers := map[int][]int64{
		4:  {-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7},
		64: {math.MinInt64, -1, 0, 10},
	}
	for width, values := range numbers {
		x, y := term.Var("x", term.BV(width)), term.Var("y", term.BV(width))
		for name, op := range ops {
			t.Run(fmt.Sprintf("%s/%d", name, width), func(t *testing.T) {
				t.Parallel()
				for _, a := range values {
					for _, b := range values {
						given := term.And(term.Eq(x, term.Int(width, a)), term.Eq(y, term.Int(width, b)))
						right := term.Eq(op(x, y), op(term.Int(width, a), term.Int(width, b)))

						_, found := check(given, right)
						assert.True(t, found, "%d, %d can't have the right answer", a, b)
						_, found = check(given, term.Not(right))
						assert.False(t, found, "%d, %d can have a wrong answer", a, b)
					}
				}
			})
		}
	}
}

func TestSimplestPrefersEarlierPreferencesToLater(t *testing.T) {
	// given x + y == 10
	x, y := term.Var("x", term.BV(8)), term.Var("y", term.BV(8))
	sum := term.Eq(term.Add(x, y), term.Int(8, 10))

	// when x would best be 3, and y would best be 1 or 7
	model, found := simplest([]*term.Term{
		term.Eq(x, term.Int(8, 3)),
		term.Eq(y, term.Int(8, 1)),
		term.Eq(y, term.Int(8, 7)),
	}, sum)

	// then x gets its way, and y as far as it still can
	require.True(t, found)
	assert.Equal(t, term.Env{"x": 3, "y": 7}, model)
}

func TestNoAnswerAfterTheDeadline(t *testing.T) {
	x := term.Var("x", term.BV(8))
	past := time.Now().Add(-time.Second)
	for _, f := range []*term.Term{
		term.Eq(x, term.Int(8, 3)),
		term.And(term.Eq(x, term.Int(8, 3)), term.Eq(x, term.Int(8, 4))),
		term.False(),
	} {
		model, found, err := solve.Check(past, f)
		assert.Nil(t, model)
		assert.False(t, found)
		assert.ErrorIs(t, err, solve.ErrOutOfTime)
	}
}

// check is solve.Check with no deadline.
func check(assertions ...*term.Term) (term.Env, bool) { return simplest(nil, assertions...) }

// simplest is solve.Simplest with no deadline.
func simplest(prefer []*term.Term, assertions ...*term.Term) (term.Env, bool) {
	model, found, err := solve.Simplest(time.Time{}, prefer, assertions...)
	if err != nil {
		panic(err)
	}
	return model, found
}

func TestValuesAreAllThatATermCanBe(t *testing.T) {
	x := term.Var("x", term.BV(8))
	below := func(limit int64) *term.Term { return term.Ult(x, term.Int(8, limit)) }
	twice := term.Mul(x, term.Int(8, 2))
	tests := map[string]struct {
		given *term.Term
		want  []uint64
	}{
		"none":        {below(0), nil},
		"one":         {below(1), []uint64{0}},
		"as many":     {below(3), []uint64{0, 2, 4}},
		"one more":    {below(4), nil},
		"any of them": {term.True(), nil},
	}
	for name, tt := range tests {
		t.Run(name, func(t *testing.T) {
			got, ok := solve.Values(time.Time{}, 3, twice, tt.given)
			assert.Equal(t, name == "none" || tt.want != nil, ok)
			if ok {
				assert.ElementsMatch(t, tt.want, got)
			}
		})
	}
}
