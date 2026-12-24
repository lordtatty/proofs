package prove_test

import (
	"errors"
	"fmt"
	"io"
	"math"
	"math/bits"
	"slices"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/examples/bank"
	"github.com/lordtatty/proofs/examples/clamp"
	"github.com/lordtatty/proofs/examples/split"
	"github.com/lordtatty/proofs/prove"
)

// recorder stands in for *testing.T, so these tests can check what
// ForAll reports without failing themselves.
type recorder struct {
	testing.TB
	errors []string
	logs   []string
	fatal  bool
}

// Errorf fails the real test if the prover was wrong. A recheck may have caught
// that, which must not pass for a failure that the test expects.
func (r *recorder) Errorf(format string, args ...any) {
	r.Helper()
	text := fmt.Sprintf(format, args...)
	if strings.Contains(text, "internal error") {
		r.TB.Errorf("%s", text)
	}
	r.errors = append(r.errors, text)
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
	prove.ForAll(r, func(x int) bool {
		return abs(x) == abs(-x)
	})
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}

func TestReportsCounterexample(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		return abs(x) >= 0
	})
	assert.Equal(t, []string{"counterexample: x = -9223372036854775808"}, r.errors)
}

func TestSeveralParameters(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a int8, b uint8, flag bool) bool {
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
	prove.ForAll(r, nonNegativeSquareish)
	assert.Empty(t, r.errors)
}

func TestUnsupportedCodeFailsWithReason(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		return cap(make(chan int, 1)) == 1 || x <= 0
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "cannot prove")
		assert.Contains(t, r.errors[0], "channels")
	}
}

func TestDivisionCounterexample(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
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
	prove.ForAll(r, func(total, parts int) bool {
		return half(total, parts) <= total || total < 0
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "panics with")
		assert.Contains(t, r.errors[0], "parts = 0")
		assert.Contains(t, r.errors[0], "integer divide by zero at")
		assert.Contains(t, r.errors[0], "prove_test.go:")
	}
}

func TestGivenRulesOutPanics(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(total, parts int) bool {
		prove.Given(parts > 0 && total >= 0)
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
	prove.ForAll(r, func(n int) bool {
		prove.Given(n >= 0)
		return sumTo(n) >= 0
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "cannot prove")
		assert.Contains(t, r.errors[0], "loop runs more than 16 times")
		assert.Contains(t, r.errors[0], "prove.MaxIterations")
	}
}

func TestLoopProvedWithinGivenRange(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(n int) bool {
		prove.Given(n >= 0 && n <= 20)
		return sumTo(n)*2 == n*(n+1)
	}, prove.MaxIterations(21))
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}

func TestLoopCounterexampleWithinLimit(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(n int8) bool {
		return sumTo(int(n)) != 10 // false at n = 4
	})
	assert.Equal(t, []string{"counterexample: n = 4"}, r.errors)
}

func TestBadSignatures(t *testing.T) {
	cases := map[string]any{
		"not a function": 42,
		"returns int":    func(x int) int { return x },
		"channel":        func(c chan bool) bool { return c == nil },
	}
	for name, prop := range cases {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			prove.ForAll(r, prop)
			assert.True(t, r.fatal)
		})
	}
}

func TestGivenExcludesInputs(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		prove.Given(x != math.MinInt)
		return abs(x) >= 0
	})
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}

func TestGuardClauseExcludesInputs(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		if x == math.MinInt {
			return true // not covered by this property
		}
		return abs(x) >= 0
	})
	assert.Empty(t, r.errors)
}

func TestGivenOnlyCountsWhenReached(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int8) bool {
		if x > 0 {
			prove.Given(x > 100) // leaves out 1..100
		}
		return x <= 0 || x > 100
	})
	assert.Empty(t, r.errors)

	r = newRecorder(t)
	prove.ForAll(r, func(x int8) bool {
		if x > 0 {
			prove.Given(x > 100)
		}
		return x >= 0 // still fails for negative x, where Given isn't reached
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "counterexample: x = -")
	}
}

func TestImpossibleGivensAreReported(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		prove.Given(x > 10)
		prove.Given(x < 5)
		return false
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "Given conditions can never all be true")
	}
}

func TestPanicInsideGivenIsReported(t *testing.T) {
	// given a precondition that itself panics for x = 0
	r := newRecorder(t)
	prove.ForAll(r, func(x int8) bool {
		prove.Given(10/x > 0)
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
	prove.ForAll(r, func(n int8) bool {
		prove.Given(sumTo(int(n)) == 10)
		return n == 4
	}, prove.MaxIterations(5))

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
	prove.ForAll(r, func(o Order) bool {
		return !(o.Qty == 3 && o.UnitPrice == -5)
	})

	// then the counterexample names each field
	assert.Equal(t, []string{"counterexample: o = {Qty:3 UnitPrice:-5}"}, r.errors)
}

func TestEqualStructsHaveEqualFields(t *testing.T) {
	// given two structs
	r := newRecorder(t)

	// when compared with ==
	prove.ForAll(r, func(a, b Order) bool {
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
	prove.ForAll(r, func(start, amount int) bool {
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
	prove.ForAll(r, func(x, y int) bool {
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
	prove.ForAll(r, func(x int) bool {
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
	prove.ForAll(r, func(id int) bool {
		return findAccount(id).balance == id
	})

	// then ForAll finds that input and says where it panics
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with id = 7: nil pointer dereference at .*prove_test\.go:\d+:\d+$`, r.errors[0])
	}
}

func (a account) isEmpty() bool { return a.balance == 0 }

func TestNilPointerCopiedForAMethodCallIsReportedWithItsPosition(t *testing.T) {
	// given a method with a value receiver, called on a pointer
	r := newRecorder(t)

	// when the pointer can be nil
	prove.ForAll(r, func(id int) bool {
		return findAccount(id).isEmpty() == (id == 0)
	})

	// then the panic still points at a line of code
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with id = 7: nil pointer dereference at .*prove_test\.go:\d+:\d+$`, r.errors[0])
	}
}

func TestPointersAreEqualWhenTheyPointAtTheSameVariable(t *testing.T) {
	// given two accounts holding the same balance
	r := newRecorder(t)

	// when pointers to them are compared
	prove.ForAll(r, func(x, y int) bool {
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
	prove.ForAll(r, func(x int) bool {
		a, b := struct{}{}, struct{}{}
		return &a != &b
	})

	// then ForAll refuses, as Go doesn't say either way
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: .*prove_test\.go:\d+:\d+: unsupported: comparing pointers to zero-size variables$`, r.errors[0])
	}
}

func mustNotBeCalled(x int) int { panic("not implemented") }

func TestFunctionThatAlwaysPanicsIsReported(t *testing.T) {
	// given a function with no way to return
	r := newRecorder(t)

	// when the property uses its result
	prove.ForAll(r, func(x int8) bool {
		return x != 3 || mustNotBeCalled(int(x)) == 0
	})

	// then the panic is reported for the input that calls it
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "panics with x = 3: panic: not implemented")
	}
}

func TestPropertyThatAlwaysPanicsIsReported(t *testing.T) {
	// given a property that panics whatever x is, after dividing by x
	r := newRecorder(t)

	// when it is checked
	prove.ForAll(r, func(x int8) bool {
		return mustNotBeCalled(10/int(x)) == 0
	})

	// then ForAll reports a panic for some x
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with x = -?\d+: `, r.errors[0])
	}
}

func TestArrayParameterCounterexampleShowsItsElements(t *testing.T) {
	// given a property taking an array
	r := newRecorder(t)

	// when it is false for exactly one combination of elements
	prove.ForAll(r, func(a [3]int8) bool {
		return a != [3]int8{4, -5, 6}
	})

	// then the counterexample shows them all
	assert.Equal(t, []string{"counterexample: a = [4 -5 6]"}, r.errors)
}

func dayName(names [7]int8, day int) int8 { return names[day] }

func TestIndexOutsideAnArrayIsReportedAsPanic(t *testing.T) {
	// given a function indexing an array of 7
	r := newRecorder(t)

	// when the property allows 7 itself
	prove.ForAll(r, func(names [7]int8, day int) bool {
		prove.Given(day >= 0 && day <= 7)
		return dayName(names, day) == names[day]
	})

	// then ForAll finds the index one past the end
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with names = \[.*\], day = 7: index out of range at .*prove_test\.go:\d+:\d+$`, r.errors[0])
	}
}

func largest(xs []int8) int8 {
	most := int8(0) // wrong when every element is negative
	for _, x := range xs {
		if x > most {
			most = x
		}
	}
	return most
}

func contains(xs []int8, want int8) bool {
	for _, x := range xs {
		if x == want {
			return true
		}
	}
	return false
}

func TestSliceParameterCounterexampleShowsItsElements(t *testing.T) {
	// given a function with a bug for slices of negative numbers
	r := newRecorder(t)

	// when the property covers every slice of one element
	prove.ForAll(r, func(xs []int8) bool {
		prove.Given(len(xs) == 1 && xs[0] >= -1)
		return contains(xs, largest(xs))
	})

	// then ForAll finds the one that breaks it
	assert.Equal(t, []string{"counterexample: xs = [-1]"}, r.errors)
}

func TestMaxLengthLeavesOutLongerInputsAndSaysSo(t *testing.T) {
	// given a property that is only true up to length 3
	r := newRecorder(t)

	// when it is only claimed for those lengths
	prove.ForAll(r, func(xs []int8, s string) bool {
		return len(xs) <= 3 && len(s) <= 3
	}, prove.MaxLength(3))

	// then it is proved, and the result says how far
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestMaxLengthThatLeavesNothingOutIsNotMentioned(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(xs []int8, x int8) bool {
		prove.Given(len(xs) <= 2)
		return len(xs) <= 2
	}, prove.MaxLength(3))
	prove.ForAll(r, func(x int8) bool { return x == x+0 }, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs", "proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestSlicesOfUnlimitedLengthCannotBeProved(t *testing.T) {
	// given a true property that doesn't limit the slice's length
	r := newRecorder(t)

	// when it is checked without saying how long to cover
	prove.ForAll(r, func(xs []int8) bool {
		return contains(xs, largest(xs)) || largest(xs) == 0
	})

	// then ForAll says which lengths it did not cover
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: .*prove_test\.go:\d+:\d+: slice xs may have more than 8 elements; `+
			`say how long to cover with prove\.MaxLength, or limit the length with prove\.Given$`, r.errors[0])
	}
}

func TestSliceIsProvedForEveryLengthWithinTheGivenLimit(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(xs []int8) bool {
		prove.Given(len(xs) <= 4)
		return contains(xs, largest(xs)) || largest(xs) == 0
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestGivenReadingPastTheMaximumLengthDoesNotHideInputs(t *testing.T) {
	// given a precondition on an element beyond the maximum length
	r := newRecorder(t)

	// when it is only met by slices ForAll can't follow
	prove.ForAll(r, func(xs []int8) bool {
		prove.Given(len(xs) == 5 && xs[4] == 7)
		return false
	}, prove.MaxLength(3))

	// then it isn't proved
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "slice xs may have more than 3 elements")
	}
}

func TestNilSliceIsAnInputToo(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(xs []int8) bool {
		prove.Given(len(xs) == 0)
		return xs != nil
	})
	assert.Equal(t, []string{"counterexample: xs = nil"}, r.errors)
}

func TestSpareCapacityOfASliceInputCannotBeReliedOn(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(xs []int8) bool {
		prove.Given(len(xs) == 2)
		return cap(xs) == 2
	})
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "cap depends on spare capacity, for example with xs = [")
	}
}

func TestNestedSliceLengthsOnlyMatterWhereTheSliceExists(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(rows [][]int8) bool {
		prove.Given(len(rows) == 1 && len(rows[0]) <= 2)
		return len(rows[0]) != 2 || rows[0][1] != 9
	})
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^counterexample: rows = \[\[-?\d+ 9\]\]$`, r.errors[0])
	}
}

func TestSlicesInsideASliceAreProvedOnceEveryLengthIsLimited(t *testing.T) {
	// given a slice of slices with every length limited
	r := newRecorder(t)

	// when the property holds for all of them
	prove.ForAll(r, func(rows [][]int8) bool {
		prove.Given(len(rows) == 1 && len(rows[0]) <= 2)
		return len(rows[0]) < 3
	})

	// then rows that don't exist don't stand in the way
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func doubled(xs []int8) []int8 {
	out := make([]int8, len(xs))
	for i, x := range xs {
		out[i] = 2 * x
	}
	return out
}

func TestSliceMadeWithTheLengthOfAnInputIsFollowed(t *testing.T) {
	// given a function that makes a result as long as its input
	r := newRecorder(t)

	// when the property compares the two
	prove.ForAll(r, func(xs []int8, i int) bool {
		prove.Given(len(xs) <= 3 && i >= 0 && i < len(xs))
		out := doubled(xs)
		return len(out) == len(xs) && out[i] == xs[i]+xs[i]
	})

	// then it is proved
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestMakeWithANegativeLengthIsReportedAsPanic(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(n int8) bool {
		prove.Given(n <= 3)
		return len(make([]int8, n)) == int(n)
	})
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with n = -\d+: makeslice: len out of range at .*prove_test\.go:\d+:\d+$`, r.errors[0])
	}
}

func TestAppendingTwiceToTheSameSliceMayShareMemory(t *testing.T) {
	// given two results appended to the same slice, a classic Go bug
	r := newRecorder(t)

	// when the property expects the first to keep its value
	prove.ForAll(r, func(xs []int8) bool {
		prove.Given(len(xs) <= 2)
		a := append(xs, 1)
		b := append(a, 2)
		c := append(a, 3)
		return b[len(xs)+1] == 2 && c[len(xs)+1] == 3
	})

	// then it isn't proved: whether they share memory depends on the
	// capacity Go happened to leave
	assert.Len(t, r.errors, 1)
	assert.Empty(t, r.logs)
}

// secondAppendShows reports whether appending twice to the same slice
// changed the first result.
func secondAppendShows(x int) bool {
	a := append([]int(nil), x)
	b := append(a, 1)
	_ = append(a, 2)
	return b[1] == 2
}

func TestRelyingOnTheCapacityAppendLeavesCannotBeProved(t *testing.T) {
	// given code whose result depends on the capacity Go chooses
	r := newRecorder(t)

	// when the property expects Go to choose the same every time
	prove.ForAll(r, func(x int) bool {
		once, again := secondAppendShows(x), secondAppendShows(x)
		return once == again
	})

	// then ForAll says it depends on append, rather than blaming an input
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: .*prove_test\.go:\d+:\d+: the result depends on how much spare capacity append leaves, `+
			`which Go doesn't promise, for example with x = -?\d+; copy the slice before appending to it twice$`, r.errors[0])
	}
}

func TestPanicIsReportedRatherThanALimitPassedAfterIt(t *testing.T) {
	// given a slice cut out of range, then a loop as long as the cut
	r := newRecorder(t)

	// when the loop would go past its limit, had the code got that far
	prove.ForAll(r, func(n int) bool {
		prove.Given(n == 100)
		total := 0
		for _, x := range []int{1, 2, 3}[:n] {
			total += x
		}
		return total == 6
	})

	// then ForAll reports the panic
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "panics with n = 100: slice bounds out of range")
	}
}

func TestAppendToASliceThatIsTooLongDoesNotHideInputs(t *testing.T) {
	// given a precondition that appends to a slice past the maximum length
	r := newRecorder(t)

	// when the property is false for those slices only
	prove.ForAll(r, func(xs []int8) bool {
		clipped := xs[:len(xs):len(xs)] // no spare capacity
		prove.Given(len(xs) < 9 || len(xs) == 9 && append(clipped, 1)[9] == 1)
		return len(xs) < 9
	})

	// then ForAll says it can't follow them
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "slice xs may have more than 8 elements")
	}
}

func TestLimitOfARangeLoopIsReportedWithItsPosition(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(xs []int8) bool {
		prove.Given(len(xs) <= 5)
		return contains(xs, 0) || !contains(xs, 0)
	}, prove.MaxIterations(3))
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: .*prove_test\.go:\d+:\d+: loop runs more than 3 times`, r.errors[0])
	}
}

func isBlank(s string) bool {
	for i := range len(s) {
		if s[i] != ' ' {
			return false
		}
	}
	return true
}

func TestStringParameterCounterexampleIsQuoted(t *testing.T) {
	// given a property taking a string
	r := newRecorder(t)

	// when it is false for exactly one string
	prove.ForAll(r, func(s string) bool {
		prove.Given(len(s) == 3)
		return !isBlank(s)
	})

	// then the counterexample shows it in quotes
	assert.Equal(t, []string{`counterexample: s = "   "`}, r.errors)
}

func TestStringsInsideStructsAndSlicesAreQuotedToo(t *testing.T) {
	type tag struct {
		Name  string
		Codes []string
	}
	r := newRecorder(t)
	prove.ForAll(r, func(g tag) bool {
		prove.Given(len(g.Codes) == 1)
		return g.Name != "a b" || g.Codes[0] != "\x00"
	})
	assert.Equal(t, []string{`counterexample: g = {Name:"a b" Codes:["\x00"]}`}, r.errors)
}

func TestComparingWithAKnownStringLimitsTheLength(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(s string) bool {
		prove.Given(s == "ok" || s == "no")
		return len(s) == 2
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestGivenReadingPastTheMaximumLengthOfAStringDoesNotHideInputs(t *testing.T) {
	// given properties that are false only for a 9-byte string
	// when the usual 8 bytes are covered
	cases := map[string]func(t testing.TB){
		"index": func(t testing.TB) {
			prove.ForAll(t, func(s string) bool {
				prove.Given(len(s) < 9 || s[8] == 'x')
				return len(s) != 9
			})
		},
		"order": func(t testing.TB) {
			prove.ForAll(t, func(s string) bool {
				prove.Given(len(s) < 9 || s > "abcdefghw" && s < "abcdefghy")
				return len(s) != 9
			})
		},
		"join": func(t testing.TB) {
			prove.ForAll(t, func(s string) bool {
				prove.Given(len(s) < 9 || s+"y" == "abcdefghxy")
				return len(s) != 9
			})
		},
	}
	for name, prove := range cases {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			prove(r)

			// then they aren't proved
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], "string s may have more than 8 bytes")
			}
		})
	}
}

func atLeast(xs []int, least int) []int {
	var kept []int
	for _, x := range xs {
		if x >= least {
			kept = append(kept, x)
		}
	}
	return kept
}

func TestLoopThatAppendsIsProvedForEverySliceUpToTheDefaultLength(t *testing.T) {
	// given a loop that may keep or drop each of 8 elements
	r := newRecorder(t)

	// when a second loop goes over those it kept
	prove.ForAll(r, func(xs []int, least int) bool {
		prove.Given(len(xs) <= 8)
		for _, x := range atLeast(xs, least) {
			if x < least {
				return false
			}
		}
		return true
	})

	// then it is proved
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestCounterexampleUsesTheNumbersNearestZero(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a, b int, c uint8) bool { return a < 100 || b > -20 || c < 3 })
	assert.Equal(t, []string{"counterexample: a = 100, b = -20, c = 3"}, r.errors)
}

func TestCounterexampleUsesTheShortestSlice(t *testing.T) {
	r := newRecorder(t)
	// [0 0] breaks this too, with smaller numbers.
	prove.ForAll(r, func(xs []int) bool { return len(xs) == 0 || len(xs) == 1 && xs[0] < 100 })
	assert.Equal(t, []string{"counterexample: xs = [100]"}, r.errors)
}

func TestCounterexampleUsesPlainLetters(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(s string) bool { return len(s) != 3 || s[1] != '-' })
	assert.Equal(t, []string{`counterexample: s = "a-a"`}, r.errors)
}

func TestCounterexampleUsesTheFirstLetters(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a, b, c string) bool { return a == "" || b == "" || c == "" || a == b || b == c || a == c })
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^counterexample: a = "[abc]", b = "[abc]", c = "[abc]"$`, r.errors[0])
	}
}

func TestCounterexampleUsesCapitalsWhereSmallLettersWontDo(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(s string) bool { return len(s) != 1 || s[0] >= 'a' })
	assert.Equal(t, []string{`counterexample: s = "A"`}, r.errors)
}

type label struct{ Name, Value string }

type page struct{ Labels, Notes []label }

type post struct {
	ID, Status   string
	Pages, Older []page // nothing reads these
}

func statusOf(posts []post, id string) string {
	for _, p := range posts {
		if p.ID == id {
			return p.Status
		}
	}
	return ""
}

func TestCounterexampleIsPlainWhenManyFieldsAreNeverRead(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(posts []post, first, second string) bool {
		return statusOf(posts, first) != "approved" || statusOf(posts, second) != "rejected"
	}, prove.MaxLength(3), prove.MaxTextLength(8))
	if assert.Len(t, r.errors, 1) {
		// On a busy computer, time may run out before the letters are plain ones.
		assert.Regexp(t, `^counterexample: posts = \[({(ID:"[^"]*" )?Status:"(approved|rejected)"( Pages:\[\] Older:\[\])?} ?){2}\], first = "[^"]*", second = "[^"]*"$`, r.errors[0])
	}
}

func TestCounterexampleIsOnlyNegativeOrTrueWhereItMatters(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a, b int8, c, d bool) bool { return a >= 0 || !c })
	assert.Equal(t, []string{"counterexample: a = -1, b = 0, c = true, d = false"}, r.errors)
}

func TestCounterexampleIsShownEvenWhenSimplifyingItTakesTooLong(t *testing.T) {
	// given a product that is slow to simplify, and an input nothing uses
	r := newRecorder(t)
	prove.ForAll(r, func(a, b, unused int) bool { return a <= 1 || b <= 1 || a*b != 7000021 })

	// then the first counterexample found is reported
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^counterexample: a = \d+, b = \d+, unused = 0$`, r.errors[0])
	}
}

func TestPropertyWithNoInputsIsReportedAsFalse(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func() bool { return abs(-2) == 3 })
	assert.Equal(t, []string{"the property is false"}, r.errors)
}

func TestPropertyWithNoInputsThatPanicsIsReported(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func() bool {
		var p *int
		return *p == 0
	})
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics: nil pointer dereference at `, r.errors[0])
	}
}

func TestPlacesInTheCodeAreShownRelativeToTheTest(t *testing.T) {
	// given one property that panics, and one with code that isn't supported
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool { return 1/x < 2 })
	prove.ForAll(r, func(x int) bool { return cap(make(chan int, 1)) < x })

	if assert.Len(t, r.errors, 2) {
		assert.Regexp(t, `^panics with x = 0: integer divide by zero at prove_test\.go:\d+:\d+$`, r.errors[0])
		assert.Regexp(t, `^cannot prove: prove_test\.go:\d+:\d+: unsupported: channels$`, r.errors[1])
	}
}

func TestFollowsCallsIntoTheStandardLibrary(t *testing.T) {
	// given properties that call it, or are part of it
	r := newRecorder(t)
	prove.ForAll(r, func(x uint16) bool { return bits.Len16(x) <= 16 })
	prove.ForAll(r, func(s string) bool {
		prove.Given(len(s) <= 4)
		return strings.HasPrefix("go"+s, "go") && strings.TrimPrefix("go"+s, "go") == s
	})
	prove.ForAll(r, func(xs []int, x int) bool {
		prove.Given(len(xs) <= 4)
		i := slices.Index(xs, x)
		return slices.Contains(xs, x) == (i >= 0) && (i < 0 || xs[i] == x)
	})
	prove.ForAll(r, utf8.ValidRune)

	assert.Equal(t, []string{"counterexample: r = -1"}, r.errors)
	assert.Len(t, r.logs, 3)
}

func TestFollowsCallsIntoOtherPackagesOfTheModule(t *testing.T) {
	// given properties that call functions and methods of other packages
	r := newRecorder(t)
	prove.ForAll(r, func(x, lo, hi int) bool {
		prove.Given(clamp.ValidRange(lo, hi))
		y := clamp.Clamp(x, lo, hi)
		return lo <= y && y <= hi
	})
	prove.ForAll(r, func(a bank.Account) bool { return !a.Valid() || !a.CanPay(-1) })

	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs", "proved for all inputs"}, r.logs)
}

func TestPlacesInOtherPackagesAreShownByTheShorterPath(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(total int) bool { return split.Share(total, 0) == 0 })
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^panics with total = 0: integer divide by zero at \.\./examples/split/split\.go:\d+:\d+$`, r.errors[0])
	}
}

func withdraw(balance, amount int) (int, error) {
	if amount <= 0 {
		return balance, errors.New("amount must be positive")
	}
	if amount > balance {
		return balance, errors.New("not enough money")
	}
	return balance - amount, nil
}

func TestProvesFunctionsThatReturnErrors(t *testing.T) {
	// given a function that refuses some amounts with an error
	r := newRecorder(t)
	prove.ForAll(r, func(balance, amount int) bool {
		left, err := withdraw(balance, amount)
		return err != nil || left >= 0 && left < balance
	})
	prove.ForAll(r, func(balance, amount int) bool {
		left, err := withdraw(balance, amount)
		return err == nil || left == balance
	})
	prove.ForAll(r, func(balance, amount int) bool {
		_, err := withdraw(balance, amount)
		return err == nil
	})

	assert.Equal(t, []string{"proved for all inputs", "proved for all inputs"}, r.logs)
	assert.Equal(t, []string{"counterexample: balance = 0, amount = 0"}, r.errors)
}

var errTooMuch = errors.New("not enough money")

func spend(balance, amount int) (int, error) {
	if amount <= 0 {
		return balance, fmt.Errorf("spending %d: must be positive", amount)
	}
	if amount > balance {
		return balance, fmt.Errorf("spending %d: %w", amount, errTooMuch)
	}
	return balance - amount, nil
}

func TestProvesWhichErrorAFunctionReturns(t *testing.T) {
	// given a function that wraps a shared error
	r := newRecorder(t)
	prove.ForAll(r, func(balance, amount int) bool {
		_, err := spend(balance, amount)
		return errors.Is(err, errTooMuch) == (amount > 0 && amount > balance)
	})
	prove.ForAll(r, func(balance, amount int) bool {
		_, err := spend(balance, amount)
		return err == nil || errors.Is(err, errTooMuch)
	})

	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Equal(t, []string{"counterexample: balance = 0, amount = 0"}, r.errors)
}

func readByte(left int) error {
	if left == 0 {
		return io.EOF
	}
	return nil
}

func TestProvesFunctionsThatReturnTheLibrarysErrors(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(left int) bool {
		return (readByte(left) == io.EOF) == (left == 0)
	})

	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

// Never called, but it could be.
func replaceShortBuffer() { io.ErrShortBuffer = nil }

func TestCannotProveWithAnErrorThatAnotherPackageMayChange(t *testing.T) {
	_ = replaceShortBuffer
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool { return io.ErrShortBuffer != nil })

	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "package-level variable ErrShortBuffer, which other code may change")
}
