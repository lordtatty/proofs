package float_test

import (
	"math"
	"math/rand/v2"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/float"
	"github.com/lordtatty/proofs/internal/term"
)

// The hardware these tests run on says what each answer should be. Constants
// are worked out as terms are built, so no solver is needed.

const randomTries = 10_000

// awkward64 are the float64s where mistakes hide: around zero, the smallest
// and largest numbers, whole numbers and halves.
func awkward64() []float64 {
	some := []float64{
		0, 1, 1.5, 2, 2.5, 3, 0.1, 0.2, 0.3, 0.5, 100, 1.0 / 3, 4.35, 1e16, 1e-300, 1e300,
		math.SmallestNonzeroFloat64, 3 * math.SmallestNonzeroFloat64, 0x1p-1022, 0x1.fffffffffffffp-1023,
		math.MaxFloat64, math.MaxFloat64 / 2, math.Inf(1), math.NaN(),
		1 << 52, 1<<52 + 0.5, 1 << 53, 1<<53 + 2, 1 << 62, 1 << 63, 1<<63 - 1024, 1 << 64, 1<<64 - 2048,
		127, 127.5, 128, 255, 255.9, 256, 0.9999999999999999, 1.0000000000000002,
		math.MaxFloat32, math.SmallestNonzeroFloat32, math.SmallestNonzeroFloat32 / 2, 0x1.000001p0, 0x1.000003p0, 0x1.fffffefp127,
	}
	for _, x := range some {
		some = append(some, -x)
	}
	return some
}

func awkward32() []float32 {
	some := []float32{math.MaxFloat32, math.SmallestNonzeroFloat32, 3 * math.SmallestNonzeroFloat32, 0x1p-126, 0x1.fffffcp-127, 1 << 23, 1<<23 + 0.5, 1 << 24}
	for _, x := range awkward64() {
		some = append(some, float32(x), -float32(x))
	}
	return some
}

// near64 returns a random float64 of any size, or one close in size to x.
func near64(r *rand.Rand, x float64) float64 {
	if r.IntN(2) == 0 {
		return math.Float64frombits(r.Uint64())
	}
	return math.Float64frombits(math.Float64bits(x) + r.Uint64N(1<<55) - 1<<54)
}

func near32(r *rand.Rand, x float32) float32 {
	if r.IntN(2) == 0 {
		return math.Float32frombits(r.Uint32())
	}
	return math.Float32frombits(math.Float32bits(x) + r.Uint32N(1<<26) - 1<<25)
}

func eachPair64(do func(x, y float64)) {
	for _, x := range awkward64() {
		for _, y := range awkward64() {
			do(x, y)
		}
	}
	r := rand.New(rand.NewPCG(1, 2))
	for range randomTries {
		x := math.Float64frombits(r.Uint64())
		do(x, near64(r, x))
	}
}

func eachPair32(do func(x, y float32)) {
	for _, x := range awkward32() {
		for _, y := range awkward32() {
			do(x, y)
		}
	}
	r := rand.New(rand.NewPCG(1, 2))
	for range randomTries {
		x := math.Float32frombits(r.Uint32())
		do(x, near32(r, x))
	}
}

func bits64(x float64) *term.Term { return term.Const(term.BV(64), math.Float64bits(x)) }
func bits32(x float32) *term.Term { return term.Const(term.BV(32), uint64(math.Float32bits(x))) }

// same64 reports whether got is want, down to the sign of a zero. Go doesn't
// promise the bits of a NaN.
func same64(got *term.Term, want float64) bool {
	f := math.Float64frombits(got.Value())
	return math.Float64bits(f) == math.Float64bits(want) || f != f && want != want
}

func same32(got *term.Term, want float32) bool {
	f := math.Float32frombits(uint32(got.Value()))
	return math.Float32bits(f) == math.Float32bits(want) || f != f && want != want
}

func TestArithmeticRoundsAsInGo(t *testing.T) {
	t.Parallel()
	type operation struct {
		name  string
		term  func(f float.Format, a, b *term.Term) *term.Term
		exact func(x, y float64) float64
		less  func(x, y float32) float32
	}
	for _, op := range []operation{
		{"+", float.Format.Add, func(x, y float64) float64 { return x + y }, func(x, y float32) float32 { return x + y }},
		{"-", float.Format.Sub, func(x, y float64) float64 { return x - y }, func(x, y float32) float32 { return x - y }},
		{"*", float.Format.Mul, func(x, y float64) float64 { return x * y }, func(x, y float32) float32 { return x * y }},
		{"/", float.Format.Div, func(x, y float64) float64 { return x / y }, func(x, y float32) float32 { return x / y }},
	} {
		t.Run("float64 "+op.name, func(t *testing.T) {
			t.Parallel()
			eachPair64(func(x, y float64) {
				if got := op.term(float.Float64, bits64(x), bits64(y)); !same64(got, op.exact(x, y)) {
					t.Fatalf("%x %s %x = %x, want %x", x, op.name, y, math.Float64frombits(got.Value()), op.exact(x, y))
				}
			})
		})
		t.Run("float32 "+op.name, func(t *testing.T) {
			t.Parallel()
			eachPair32(func(x, y float32) {
				if got := op.term(float.Float32, bits32(x), bits32(y)); !same32(got, op.less(x, y)) {
					t.Fatalf("%x %s %x = %x, want %x", x, op.name, y, math.Float32frombits(uint32(got.Value())), op.less(x, y))
				}
			})
		})
	}
}

func TestComparisonsAreAsInGo(t *testing.T) {
	t.Parallel()
	eachPair64(func(x, y float64) {
		a, b := bits64(x), bits64(y)
		got := [...]bool{float.Float64.Eq(a, b).IsTrue(), float.Float64.Less(a, b).IsTrue(), float.Float64.LessEq(a, b).IsTrue(), float.Float64.IsNaN(a).IsTrue()}
		if want := [...]bool{x == y, x < y, x <= y, x != x}; got != want {
			t.Fatalf("%x and %x: ==, <, <=, NaN are %v, want %v", x, y, got, want)
		}
	})
	eachPair32(func(x, y float32) {
		a, b := bits32(x), bits32(y)
		got := [...]bool{float.Float32.Eq(a, b).IsTrue(), float.Float32.Less(a, b).IsTrue(), float.Float32.LessEq(a, b).IsTrue(), float.Float32.IsNaN(a).IsTrue()}
		if want := [...]bool{x == y, x < y, x <= y, x != x}; got != want {
			t.Fatalf("%x and %x: ==, <, <=, NaN are %v, want %v", x, y, got, want)
		}
	})
}

func TestMinAndMaxAreAsInGo(t *testing.T) {
	t.Parallel()
	eachPair64(func(x, y float64) {
		if a, b := bits64(x), bits64(y); !same64(float.Float64.Min(a, b), min(x, y)) || !same64(float.Float64.Max(a, b), max(x, y)) {
			t.Fatalf("min or max of %x and %x", x, y)
		}
	})
}

func TestFunctionsOfOneFloatAreAsInGo(t *testing.T) {
	t.Parallel()
	eachPair64(func(_, x float64) {
		for name, f := range map[string]struct{ got, want any }{
			"neg":     {same64(float.Float64.Neg(bits64(x)), -x), true},
			"float32": {same32(float.Float64.To(float.Float32, bits64(x)), float32(x)), true},
			"trunc":   {same64(float.Float64.Trunc(bits64(x)), math.Trunc(x)), true},
			"floor":   {same64(float.Float64.Floor(bits64(x)), math.Floor(x)), true},
			"ceil":    {same64(float.Float64.Ceil(bits64(x)), math.Ceil(x)), true},
			"sqrt":    {same64(float.Float64.Sqrt(bits64(x)), math.Sqrt(x)), true},
		} {
			if f.got != f.want {
				t.Fatalf("%s of %x", name, x)
			}
		}
	})
	eachPair32(func(_, x float32) {
		if !same64(float.Float32.To(float.Float64, bits32(x)), float64(x)) {
			t.Fatalf("float64 of %x", x)
		}
	})
}

func TestIntegersBecomeTheNearestFloat(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(1, 2))
	try := func(u uint64) {
		i, a := int64(u), term.Const(term.BV(64), u)
		if !same64(float.Float64.OfInt(a, true), float64(i)) || !same64(float.Float64.OfInt(a, false), float64(u)) ||
			!same32(float.Float32.OfInt(a, true), float32(i)) || !same32(float.Float32.OfInt(a, false), float32(u)) {
			t.Fatalf("%d or %d as a float", i, u)
		}
		if !same64(float.Float64.OfInt(term.Const(term.BV(8), u), true), float64(int8(u))) {
			t.Fatalf("int8 %d as a float", int8(u))
		}
	}
	for shift := range 64 {
		for _, near := range []uint64{0, 1, 2, 3} {
			try(1<<shift + near)
			try(1<<shift - near)
			try(-(1<<shift + near))
		}
	}
	for range randomTries {
		try(r.Uint64() >> r.IntN(64))
	}
}

// whole returns x without its fraction, if it is from low up to, but not
// including, end.
func whole(x, low, end float64) (float64, bool) {
	n := math.Trunc(x)
	return n, n >= low && n < end
}

func TestFloatsBecomeIntegersOnlyIfTheyFit(t *testing.T) {
	t.Parallel()
	eachPair64(func(_, x float64) {
		for _, width := range []int{8, 16, 32, 64} {
			end := math.Ldexp(1, width)
			got, ok := float.Float64.ToInt(bits64(x), width, false)
			if want, fits := whole(x, 0, end); ok.IsTrue() != fits || fits && got.Value() != uint64(want) {
				t.Fatalf("%x as a uint%d is %v, %v", x, width, got, ok)
			}
			got, ok = float.Float64.ToInt(bits64(x), width, true)
			if want, fits := whole(x, -end/2, end/2); ok.IsTrue() != fits || fits && term.Signed(got.Value(), width) != int64(want) {
				t.Fatalf("%x as an int%d is %v, %v", x, width, got, ok)
			}
		}
	})
	got, ok := float.Float32.ToInt(bits32(-7.75), 32, true)
	assert.Equal(t, int64(-7), term.Signed(got.Value(), 32))
	assert.True(t, ok.IsTrue())
}
