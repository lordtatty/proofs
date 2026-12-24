package prove_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

func isEven(x int) bool     { return x%2 == 0 }
func isEvenFast(x int) bool { return x&1 == 0 }
func isOdd(x int) bool      { return x%2 == 1 } // wrong for negative numbers

func TestTwoFunctionsThatAlwaysAgreeAreTheSame(t *testing.T) {
	r := newRecorder(t)
	prove.Same(r, isEven, isEvenFast)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestFunctionsThatDisagreeAreShownAnInputWhereTheyDo(t *testing.T) {
	r := newRecorder(t)
	prove.Same(r, func(x int) bool { return !isEven(x) }, isOdd)
	assert.Equal(t, []string{"counterexample: x = -1"}, r.errors)
	assert.Empty(t, r.logs)
}

func zero(_, _ int) int       { return 0 }
func difference(a, b int) int { return a - b }

func TestUnnamedParametersAreDifferentInputs(t *testing.T) {
	r := newRecorder(t)
	prove.Same(r, zero, difference)
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: input 1 = 0, input 2 = -1"}, r.errors)
}

func firstThenClear(xs []int8) int8 {
	if len(xs) == 0 {
		return 0
	}
	first := xs[0]
	xs[0] = 0
	return first
}

func clearAll(xs []int8) int8 {
	clear(xs)
	return 0
}

func firstOf(xs []int8) int8 {
	if len(xs) == 0 {
		return 0
	}
	return xs[0]
}

func TestNeitherFunctionSeesWhatTheOtherChanges(t *testing.T) {
	// given a function that changes its input
	r := newRecorder(t)

	// when it is compared with itself, and with one that agrees only after the change
	prove.Same(r, firstThenClear, firstThenClear, prove.MaxLength(2))
	prove.Same(r, clearAll, firstOf, prove.MaxLength(2))

	// then the second function gets the original input
	assert.Equal(t, []string{"proved for all inputs up to length 2"}, r.logs)
	assert.Equal(t, []string{"counterexample: xs = [-1]"}, r.errors)
}

func TestSameRunsBothFunctionsOnAListThatLeadsBackToItself(t *testing.T) {
	r := newRecorder(t)
	isCircle := func(s *step) bool { return s != nil && s.Next == s }
	prove.Same(r, isCircle, func(*step) bool { return false }, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "counterexample: s = &{Next:s}")
	}
}

func TestSameNeedsTwoFunctionsItCanCompare(t *testing.T) {
	cases := map[string]struct {
		f, g any
		want string
	}{
		"not a function":    {isEven, 3, "prove.Same: needs two functions, got func(int) bool and int"},
		"nil":               {nil, isEven, "prove.Same: needs two functions, got <nil> and func(int) bool"},
		"different types":   {isEven, zero, "prove.Same: needs functions of the same type, got func(int) bool and func(int, int) int"},
		"no result":         {func(int) {}, func(int) {}, "prove.Same: needs functions that return something, got func(int)"},
		"slice result":      {func(int) []int { return nil }, func(int) []int { return nil }, "prove.Same: can't compare results of type []int; use ForAll and compare them there"},
		"error result":      {func(int) error { return nil }, func(int) error { return nil }, "prove.Same: can't compare results of type error; use ForAll and compare them there"},
		"unsupported input": {func(complex64) int { return 0 }, func(complex64) int { return 0 }, "prove.Same: parameter 1 is complex64; only integers, floats, bools, strings, errors, times, and structs, arrays, slices, maps and pointers of them are supported"},
	}
	for name, c := range cases {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			prove.Same(r, c.f, c.g)
			assert.Equal(t, []string{c.want}, r.errors)
			assert.True(t, r.fatal)
		})
	}
}

type parsed struct {
	Value int8
	Unit  string
}

func parse(s string) (parsed, bool) {
	if len(s) != 2 || s[0] < '0' || s[0] > '9' {
		return parsed{}, false
	}
	return parsed{int8(s[0] - '0'), s[1:]}, true
}

func parseAgain(s string) (parsed, bool) {
	if len(s) == 2 && s[0]-'0' < 10 {
		return parsed{Value: int8(s[0]) - 48, Unit: string([]byte{s[1]})}, true
	}
	return parsed{}, false
}

func parseLoosely(s string) (parsed, bool) {
	p, ok := parseAgain(s)
	if s == "7m" {
		p.Unit = "M"
	}
	return p, ok
}

func TestEveryResultIsCompared(t *testing.T) {
	r := newRecorder(t)
	prove.Same(r, parse, parseAgain, prove.MaxLength(3))
	prove.Same(r, parse, parseLoosely, prove.MaxLength(3))
	prove.Same(r, parse, func(s string) (parsed, bool) { p, _ := parse(s); return p, len(s) == 2 }, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Len(t, r.errors, 2)
	assert.Contains(t, r.errors[0], `counterexample: s = "7m"`)
	assert.Contains(t, r.errors[1], "counterexample: s = ")
}

func TestAPanicInEitherFunctionIsReported(t *testing.T) {
	r := newRecorder(t)
	prove.Same(r, func(x int) int { return 6 / x }, func(x int) int { return 6 })
	prove.Same(r, func(x int) int { return 6 }, func(x int) int { return 6 / x })
	prove.Same(r, func(x int) int { return 6 / x }, func(x int) int { return 6 / x })
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 3)
	for _, e := range r.errors {
		assert.Contains(t, e, "panics with x = 0: integer divide by zero")
	}
}

func TestSameCannotCompareWhatItCannotFollow(t *testing.T) {
	// given two functions that differ only after 20 rounds of a loop
	r := newRecorder(t)
	prove.Same(r, func(n uint8) int { return int(n) }, func(n uint8) int {
		total := 0
		for range n {
			total++
		}
		return min(total, 20)
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "cannot prove: same_test.go:")
	}
}
