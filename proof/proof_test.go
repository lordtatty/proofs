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

type Order struct {
	Qty, UnitPrice int8
}

func TestStructParameterCounterexampleShowsItsFields(t *testing.T) {
	// given a property taking a struct
	r := newRecorder(t)

	// when it is false for exactly one combination of fields
	proof.ForAll(r, func(o Order) bool {
		return !(o.Qty == 3 && o.UnitPrice == -5)
	})

	// then the counterexample names each field
	assert.Equal(t, []string{"counterexample: o = {Qty:3 UnitPrice:-5}"}, r.errors)
}

type sealedOrder struct {
	Qty   int8
	price int8
}

func TestStructParameterWithUnexportedFieldIsRejected(t *testing.T) {
	// given a struct that ForAll cannot fill in
	r := newRecorder(t)

	// when a property takes it
	proof.ForAll(r, func(o sealedOrder) bool {
		return o.Qty == o.Qty+o.price-o.price
	})

	// then ForAll names the field in the way
	assert.True(t, r.fatal)
	assert.Equal(t, []string{"proof.ForAll: property parameter 1 is proof_test.sealedOrder, " +
		"whose field price is unexported; take its fields as parameters and build it in the property"}, r.errors)
}

func TestEqualStructsHaveEqualFields(t *testing.T) {
	// given two structs
	r := newRecorder(t)

	// when compared with ==
	proof.ForAll(r, func(a, b Order) bool {
		return (a == b) == (a.Qty == b.Qty && a.UnitPrice == b.UnitPrice)
	})

	// then it means the same as comparing every field
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

type account struct{ balance int }

func (a *account) deposit(amount int) { a.balance += amount }

func TestMethodThroughPointerChangesTheCallersStruct(t *testing.T) {
	// given a method that changes its receiver and returns nothing
	r := newRecorder(t)

	// when the property calls it
	proof.ForAll(r, func(start, amount int) bool {
		a := account{balance: start}
		a.deposit(amount)
		return a.balance == start+amount
	})

	// then the caller sees the change
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func poorer(a, b *account) *account {
	if a.balance < b.balance {
		return a
	}
	return b
}

func TestStoreThroughPointerChangesOnlyTheVariableItPointsAt(t *testing.T) {
	// given a pointer to one of two accounts, depending on the inputs
	r := newRecorder(t)

	// when the property writes through it
	proof.ForAll(r, func(x, y int) bool {
		a, b := account{balance: x}, account{balance: y}
		poorer(&a, &b).balance = 0
		if x < y {
			return a.balance == 0 && b.balance == y
		}
		return a.balance == x && b.balance == 0
	})

	// then only the chosen account changes
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func newAccount(balance int) *account { return &account{balance: balance} }

func TestVariableCreatedOnOnePathKeepsItsValue(t *testing.T) {
	// given a pointer that is swapped for a new account on one path only
	r := newRecorder(t)

	// when the paths join and the property reads through it
	proof.ForAll(r, func(x int) bool {
		a := newAccount(x)
		if x < 0 {
			a = newAccount(0)
		}
		return a.balance >= 0
	})

	// then it reads the account from the path taken
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func findAccount(id int) *account {
	if id == 7 {
		return nil
	}
	return &account{balance: id}
}

func TestReadThroughNilPointerIsReportedAsPanic(t *testing.T) {
	// given a function that returns nil for one input
	r := newRecorder(t)

	// when the property reads through the result without checking it
	proof.ForAll(r, func(id int) bool {
		return findAccount(id).balance == id
	})

	// then ForAll finds that input and says where it panics
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with id = 7: nil pointer dereference at .*proof_test\.go:\d+:\d+$`, r.errors[0])
	}
}

func (a account) isEmpty() bool { return a.balance == 0 }

func TestNilPointerCopiedForAMethodCallIsReportedWithItsPosition(t *testing.T) {
	// given a method with a value receiver, called on a pointer
	r := newRecorder(t)

	// when the pointer can be nil
	proof.ForAll(r, func(id int) bool {
		return findAccount(id).isEmpty() == (id == 0)
	})

	// then the panic still points at a line of code
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with id = 7: nil pointer dereference at .*proof_test\.go:\d+:\d+$`, r.errors[0])
	}
}

func TestPointersAreEqualWhenTheyPointAtTheSameVariable(t *testing.T) {
	// given two accounts holding the same balance
	r := newRecorder(t)

	// when pointers to them are compared
	proof.ForAll(r, func(x, y int) bool {
		a, b := account{balance: x}, account{balance: x}
		p := &a
		if y > 0 {
			p = &b
		}
		return (p == &b) == (y > 0) && (p != &a) == (y > 0) && p != nil
	})

	// then only pointers to the same one are equal, and neither is nil
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestComparingPointersToEmptyStructsCannotBeProved(t *testing.T) {
	// given variables that take no space, which Go may place together
	r := newRecorder(t)

	// when a property relies on their addresses differing
	proof.ForAll(r, func(x int) bool {
		a, b := struct{}{}, struct{}{}
		return &a != &b
	})

	// then ForAll refuses, as Go doesn't say either way
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: .*proof_test\.go:\d+:\d+: unsupported: comparing pointers to zero-size variables$`, r.errors[0])
	}
}

func mustNotBeCalled(x int) int { panic("not implemented") }

func TestFunctionThatAlwaysPanicsIsReported(t *testing.T) {
	// given a function with no way to return
	r := newRecorder(t)

	// when the property uses its result
	proof.ForAll(r, func(x int8) bool {
		return x != 3 || mustNotBeCalled(int(x)) == 0
	})

	// then the panic is reported for the input that calls it
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "panics with x = 3: panic: not implemented")
	}
}
