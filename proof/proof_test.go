package proof_test

import (
	"fmt"
	"math"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/go-proof/proof"
)

// recorder stands in for *testing.T, so these tests can check what
// ForAll reports without failing themselves.
type recorder struct {
	testing.TB
	errors []string
	logs   []string
	fatal  bool
}

func (r *recorder) Errorf(format string, args ...any) {
	r.errors = append(r.errors, fmt.Sprintf(format, args...))
}

func (r *recorder) Fatalf(format string, args ...any) {
	r.Errorf(format, args...)
	r.fatal = true
}

func (r *recorder) Logf(format string, args ...any) {
	r.logs = append(r.logs, fmt.Sprintf(format, args...))
}

func newRecorder(t *testing.T) *recorder { return &recorder{TB: t} }

func abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

func TestProvesTrueProperty(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(x int) bool {
		return abs(x) == abs(-x)
	})
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}

func TestReportsCounterexample(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(x int) bool {
		return abs(x) >= 0
	})
	assert.Equal(t, []string{"counterexample: x = -9223372036854775808"}, r.errors)
}

func TestSeveralParameters(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(a int8, b uint8, flag bool) bool {
		// Fails only for one exact combination of all three.
		return !(a == -3 && b == 200 && flag)
	})
	assert.Equal(t, []string{"counterexample: a = -3, b = 200, flag = true"}, r.errors)
}

func nonNegativeSquareish(x int16) bool {
	return x*x >= 0 || x < 0 || x > 0
}

func TestNamedFunctionProperty(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, nonNegativeSquareish)
	assert.Empty(t, r.errors)
}

func TestUnsupportedCodeFailsWithReason(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(x int) bool {
		return float64(x) > 0 || x <= 0
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "cannot prove")
		assert.Contains(t, r.errors[0], "float64")
	}
}

func TestDivisionCounterexample(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(x int) bool {
		return x/2 <= x // false for negative odd... and every negative x
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "counterexample: x = -")
	}
}

func half(total, parts int) int {
	return total / parts
}

func TestReportsPanics(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(total, parts int) bool {
		return half(total, parts) <= total || total < 0
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "panics with")
		assert.Contains(t, r.errors[0], "parts = 0")
		assert.Contains(t, r.errors[0], "integer divide by zero at")
		assert.Contains(t, r.errors[0], "proof_test.go:")
	}
}

func TestGivenRulesOutPanics(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(total, parts int) bool {
		proof.Given(parts > 0 && total >= 0)
		return half(total, parts) <= total
	})
	assert.Empty(t, r.errors)
}

func sumTo(n int) int {
	s := 0
	for i := 1; i <= n; i++ {
		s += i
	}
	return s
}

func TestLoopLimitIsReported(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(n int) bool {
		proof.Given(n >= 0)
		return sumTo(n) >= 0
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "cannot prove")
		assert.Contains(t, r.errors[0], "loop runs more than 16 times")
		assert.Contains(t, r.errors[0], "proof.MaxIterations")
	}
}

func TestLoopProvedWithinGivenRange(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(n int) bool {
		proof.Given(n >= 0 && n <= 20)
		return sumTo(n)*2 == n*(n+1)
	}, proof.MaxIterations(21))
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}

func TestLoopCounterexampleWithinLimit(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(n int8) bool {
		return sumTo(int(n)) != 10 // false at n = 4
	})
	assert.Equal(t, []string{"counterexample: n = 4"}, r.errors)
}

func TestCapturedVariablesAreRejected(t *testing.T) {
	r := newRecorder(t)
	limit := 10
	proof.ForAll(r, func(x int) bool {
		return x < limit || x >= limit
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "captures variables")
	}
}

func TestBadSignatures(t *testing.T) {
	cases := map[string]any{
		"not a function":  42,
		"returns int":     func(x int) int { return x },
		"string argument": func(s string) bool { return s == "" },
	}
	for name, prop := range cases {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			proof.ForAll(r, prop)
			assert.True(t, r.fatal)
		})
	}
}

func TestGivenExcludesInputs(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(x int) bool {
		proof.Given(x != math.MinInt)
		return abs(x) >= 0
	})
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}

func TestGuardClauseExcludesInputs(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(x int) bool {
		if x == math.MinInt {
			return true // not covered by this property
		}
		return abs(x) >= 0
	})
	assert.Empty(t, r.errors)
}

func TestGivenOnlyCountsWhenReached(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(x int8) bool {
		if x > 0 {
			proof.Given(x > 100) // leaves out 1..100
		}
		return x <= 0 || x > 100
	})
	assert.Empty(t, r.errors)

	r = newRecorder(t)
	proof.ForAll(r, func(x int8) bool {
		if x > 0 {
			proof.Given(x > 100)
		}
		return x >= 0 // still fails for negative x, where Given isn't reached
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "counterexample: x = -")
	}
}

func TestImpossibleGivensAreReported(t *testing.T) {
	r := newRecorder(t)
	proof.ForAll(r, func(x int) bool {
		proof.Given(x > 10)
		proof.Given(x < 5)
		return false
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "Given conditions can never all be true")
	}
}

func TestPanicInsideGivenIsReported(t *testing.T) {
	// given a precondition that itself panics for x = 0
	r := newRecorder(t)
	proof.ForAll(r, func(x int8) bool {
		proof.Given(10/x > 0)
		return x > 0
	})

	// then the panic is reported, not left out along with the input
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "panics with x = 0: integer divide by zero")
	}
}

func TestLoopLimitInsideGivenIsReported(t *testing.T) {
	// given a precondition whose loop runs too long for large n
	r := newRecorder(t)
	proof.ForAll(r, func(n int8) bool {
		proof.Given(sumTo(int(n)) == 10)
		return n == 4
	}, proof.MaxIterations(5))

	// then the inputs it couldn't follow are reported, not left out
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "loop runs more than 5 times")
	}
}
