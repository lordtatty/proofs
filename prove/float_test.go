package prove_test

import (
	"math"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

// provesAll expects each to prove something for all inputs.
func provesAll(t *testing.T, proofs map[string]func(testing.TB)) {
	t.Helper()
	for name, proof := range proofs {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			proof(r)
			assert.Empty(t, r.errors)
			assert.Equal(t, []string{"proved for all inputs"}, r.logs)
		})
	}
}

// findsAll expects each to fail with the message it is listed under.
func findsAll(t *testing.T, proofs map[string]func(testing.TB)) {
	t.Helper()
	for message, proof := range proofs {
		t.Run(message, func(t *testing.T) {
			t.Parallel()
			finds(t, message, proof)
		})
	}
}

// finds expects proof to fail with message.
func finds(t *testing.T, message string, proof func(testing.TB)) {
	t.Helper()
	r := newRecorder(t)
	proof(r)
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], message)
	}
}

type reading struct {
	Celsius float64
	Rough   float32
}

func TestFloatsCompareAsInGo(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"one of four": func(t testing.TB) {
			prove.ForAll(t, func(x, y float64) bool {
				return x < y || x > y || x == y || math.IsNaN(x) || math.IsNaN(y)
			})
		},
		"at least": func(t testing.TB) {
			prove.ForAll(t, func(x, y float32) bool { return (x <= y) == (y >= x) && (x < y || x == y) == (x <= y) })
		},
		"minus zero": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return x != 0 || -x == 0 })
		},
		"structs": func(t testing.TB) {
			prove.ForAll(t, func(a, b reading) bool { return (a == b) == (a.Celsius == b.Celsius && a.Rough == b.Rough) })
		},
		"min and max": func(t testing.TB) {
			prove.ForAll(t, func(x, y float64) bool {
				low, high := min(x, y), max(x, y)
				return low <= high && low <= x && y <= high || low != low && high != high
			})
		},
		"in an interface": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return (any(x) == any(x)) == (x == x) })
		},
		"constants": func(t testing.TB) {
			prove.ForAll(t, func(x float32) bool { return x != 1.5 || x > 1.25 && x < 1e10 && x > -0.5 })
		},
	})
	findsAll(t, map[string]func(testing.TB){
		"counterexample: x = NaN": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return x == x })
		},
		"counterexample: x = 0.5": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return x <= 0 || x >= 1 || math.IsNaN(x) })
		},
		"counterexample: x = 0.375": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return !(x > 0.3 && x < 0.4) })
		},
		"in their keys": func(t testing.TB) {
			prove.ForAll(t, func(m map[float64]int) bool { return len(m) >= 0 })
		},
		"counterexample: r = {Celsius:-1}": func(t testing.TB) {
			prove.ForAll(t, func(r reading) bool { return r.Celsius != -1 })
		},
		"counterexample: xs = [+Inf]": func(t testing.TB) {
			prove.ForAll(t, func(xs [1]float64) bool { return xs[0] <= math.MaxFloat64 || xs[0] != xs[0] })
		},
		"unsupported: maps with floats in their keys": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool {
				m := map[[1]float64]int{}
				m[[1]float64{x}]++
				return len(m) == 1
			})
		},
	})
}

func TestFloatArithmeticIsAsInGo(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"adding positive numbers": func(t testing.TB) {
			prove.ForAll(t, func(x, y float64) bool { return !(x > 0 && y > 0) || x+y >= x })
		},
		"doubling": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return x*2 == x+x || x != x })
		},
		"halving": func(t testing.TB) {
			prove.ForAll(t, func(x float32) bool { return x/2 == x*0.5 || x != x })
		},
		"constants": func(t testing.TB) {
			prove.ForAll(t, func(skip bool) bool {
				tenth, fifth := 0.1, 0.2
				return skip || tenth+fifth != 0.3 && float32(tenth)+float32(fifth) == float32(0.3)
			})
		},
		"dividing by zero": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool {
				zero := x - x
				return x <= 0 || x > math.MaxFloat64 || x != x || math.IsInf(x/zero, 1)
			})
		},
	})
	findsAll(t, map[string]func(testing.TB){
		"counterexample: x = 9.007199254740992e+15": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool {
				prove.Given(x > 1 && x < 1e300)
				return x+1 != x
			})
		},
		"counterexample: n = -3": func(t testing.TB) {
			prove.ForAll(t, func(n int8) bool { return float64(n)*0.1 == float64(n)/10 })
		},
	})
}

func TestFloatConversionsAreAsInGo(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"int32 and back": func(t testing.TB) {
			prove.ForAll(t, func(n int32) bool { return int32(float64(n)) == n })
		},
		"unsigned": func(t testing.TB) {
			prove.ForAll(t, func(n uint16) bool { return uint16(float32(n)) == n && float32(n) >= 0 })
		},
		"float32 and back": func(t testing.TB) {
			prove.ForAll(t, func(x float32) bool { return float32(float64(x)) == x || x != x })
		},
		"dropping the fraction": func(t testing.TB) {
			prove.ForAll(t, func(n int16) bool { return int(float64(n)/2) == int(n)/2 })
		},
	})
	findsAll(t, map[string]func(testing.TB){
		"counterexample: n = 9007199254740993": func(t testing.TB) {
			prove.ForAll(t, func(n int64) bool {
				prove.Given(n >= 0 && n < 1<<54)
				return int64(float64(n)) == n
			})
		},
		"the result depends on converting a float that doesn't fit in int8, which Go doesn't promise": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return x < 200 || int8(x) == 0 })
		},
	})
}

func TestMathFunctionsAreAsInGo(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"floor and ceil": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool {
				whole := math.Ceil(x)
				if x >= 0 {
					whole = math.Floor(x)
				}
				return math.Floor(x) <= x && x <= math.Ceil(x) && math.Trunc(x) == whole || x != x
			})
		},
		"round": func(t testing.TB) {
			prove.ForAll(t, func(n int16) bool {
				half := float64(n) + 0.5
				return math.Round(half) == float64(n)+1 == (n >= 0)
			})
		},
		"abs": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return math.Abs(x) == max(x, -x) || x != x })
		},
		"abs of NaN": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return math.IsNaN(math.Abs(x)) == math.IsNaN(x) })
		},
		"sqrt": func(t testing.TB) {
			prove.ForAll(t, func(n uint8) bool { return math.Sqrt(float64(n)*float64(n)) == float64(n) })
		},
		"max with infinity": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool {
				return math.Max(x, math.Inf(1)) > math.MaxFloat64 && math.Min(math.Inf(-1), x) < -math.MaxFloat64 &&
					(math.Max(x, 1) == max(x, 1) || x != x) && (math.Min(1, x) == min(x, 1) || x != x)
			})
		},
		"bits": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool {
				return math.Float64frombits(math.Float64bits(x)) == x || x != x && math.Float64bits(x) != 0
			})
		},
		"the bits of a NaN are those of a NaN": func(t testing.TB) {
			prove.ForAll(t, func(x float64, y float32) bool {
				return (x == x || math.Float64bits(x)<<1 > math.Float64bits(math.Inf(1))<<1) &&
					(y == y || math.Float32bits(y)<<1 > math.Float32bits(float32(math.Inf(1)))<<1)
			})
		},
		"bits of a float32": func(t testing.TB) {
			prove.ForAll(t, func(b uint32) bool {
				x := math.Float32frombits(b)
				return x != x || math.Float32bits(x) == b
			})
		},
		"sign": func(t testing.TB) {
			prove.ForAll(t, func(x, y float64) bool {
				return x != x || y != y || math.Signbit(math.Copysign(x, y)) == math.Signbit(y)
			})
		},
	})
	findsAll(t, map[string]func(testing.TB){
		"the result depends on the bits of a NaN, which Go doesn't promise": func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return x == x || math.Float64bits(x-x) == math.Float64bits(x) })
		},
	})
	// A NaN need not be a quiet one: these bits come back as they went in.
	const quiet64, quiet32 = 1 << 51, 1 << 22
	assert.Zero(t, math.Float64bits(unchanged(math.Float64frombits(0x7ff0000000000001)))&quiet64)
	assert.Zero(t, math.Float32bits(unchanged(math.Float32frombits(0x7f800001)))&quiet32)
	const unpromised = "the result depends on the bits of a NaN, which Go doesn't promise"
	t.Run("the bits of a NaN that isn't quiet", func(t *testing.T) {
		t.Parallel()
		finds(t, unpromised, func(t testing.TB) {
			prove.ForAll(t, func(b uint64) bool {
				x := unchanged(math.Float64frombits(b))
				return x == x || math.Float64bits(x)&quiet64 != 0
			})
		})
	})
	t.Run("the bits of a float32 NaN that isn't quiet", func(t *testing.T) {
		t.Parallel()
		finds(t, unpromised, func(t testing.TB) {
			prove.ForAll(t, func(b uint32) bool {
				x := unchanged(math.Float32frombits(b))
				return x == x || math.Float32bits(x)&quiet32 != 0
			})
		})
	})
}

// unchanged returns x, by way of a call that the compiler keeps.
//
//go:noinline
func unchanged[T float32 | float64](x T) T { return x }

func twice(x float32) float32 { return x + x }

func timesTwo(x float32) float32 { return x * 2 }

func twiceAsPair(x float32) (float64, [1]float32) { return float64(x), [1]float32{twice(x)} }

func TestSameCountsTwoNaNsAsTheSame(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.Same(r, twice, timesTwo)
	prove.Same(r, twiceAsPair, twiceAsPair)
	assert.Equal(t, []string{"proved for all inputs", "proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
	prove.Same(r, twice, func(x float32) float32 { return twice(x) * (x / x) })
	assert.Equal(t, []string{"counterexample: x = 0"}, r.errors)
}
