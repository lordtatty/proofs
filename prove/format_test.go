package prove_test

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

func TestStringsFormattedWithSAreProvedToReadAsJoined(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a, b string) bool {
		return fmt.Sprintf("%s-%s", a, b) == a+"-"+b
	}, prove.MaxLength(2))
	assert.Equal(t, []string{"proved for all inputs up to length 2"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestNumbersFormattedWithDAreProvedToReadBackAsThemselves(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x int16) bool {
		n, err := strconv.Atoi(fmt.Sprintf("%d", x))
		return err == nil && n == int(x)
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestFormattedNumberThatIsTooLongIsReportedWithTheNumber(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int8) bool {
		prove.Given(x > -110)
		return len(fmt.Sprintf("%d", x)) <= 3
	})
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: x = -100"}, r.errors)
}

func TestZeroPaddedNumberIsFoundFromItsText(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		return fmt.Sprintf("%05d", x) != "-0042"
	})
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: x = -42"}, r.errors)
}

func TestWidthCountsCharactersNotBytes(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(s string) bool {
		return len(fmt.Sprintf("%2s", s)) == 2
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 1)
	quoted, found := strings.CutPrefix(r.errors[0], "counterexample: s = ")
	require.True(t, found, r.errors[0])
	s, err := strconv.Unquote(quoted)
	require.NoError(t, err)
	assert.Equal(t, 1, utf8.RuneCountInString(s), "%q", s)
	assert.Len(t, s, 2)
}

func TestFormatThatCantBeWorkedOutSaysWhy(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x float64) bool {
		return fmt.Sprintf("%.1e", x) != ""
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: format_test\.go:\d+:\d+: unsupported: fmt\.Sprintf with a precision and %e for float64$`, r.errors[0])
	}
}

func pounds(pence int64) string { return fmt.Sprintf("£%.2f", float64(pence)/100) }

func TestRulesAboutFloatsInText(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(pence uint32) {
		prove.Check(pounds(int64(pence)) == fmt.Sprintf("£%d.%02d", pence/100, pence%100))
	})
	prove.ForAll(r, func(a, b uint16) {
		prove.Check((pounds(int64(a)) == pounds(int64(b))) == (a == b))
	})
	prove.ForAll(r, func(share float64) {
		prove.Given(share >= 0 && share <= 1)
		prove.Check(len(fmt.Sprintf("%5.1f%%", share*100)) == 6)
	})
	prove.ForAll(r, func(x int8) { // in base 2, Go's own code is followed
		prove.Check(len(strconv.FormatInt(int64(x), 2)) <= 9)
	})
	assert.Empty(t, r.errors)
	assert.Len(t, r.logs, 4)
}

func TestWrongRulesAboutFloatsInText(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x float64) {
		prove.Given(x > -100 && x < 100)
		prove.Check(fmt.Sprintf("%.2f", x) != "-0.00")
	})
	prove.ForAll(r, func(x float64) { // it can round up to 100.0
		prove.Given(x >= 0 && x < 100)
		prove.Check(len(fmt.Sprintf("%.1f", x)) <= 4)
	})
	prove.ForAll(r, func(pence int64) { // too many to be exact as a float
		prove.Check(fmt.Sprintf("%.0f", float64(pence)) == strconv.FormatInt(pence, 10))
	})
	prove.ForAll(r, func(x float64) {
		prove.Check(fmt.Sprintf("%.2f", x) != "")
	})
	assert.Empty(t, r.logs)
	require.Len(t, r.errors, 4)
	assert.Contains(t, r.errors[0], "is \"-0.00\"")
	assert.Contains(t, r.errors[1], "fails when x = 99.9")
	assert.Contains(t, r.errors[2], "fails when pence = ")
	assert.Regexp(t, `^cannot prove: format_test\.go:\d+:\d+: code writes out a float of 2\^63 or more, for example with x = .*; limit it with prove\.Given$`, r.errors[3])
}

func TestTextOfANumberIsTheSameEachTime(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(x int32) {
		prove.Check(fmt.Sprintf("%d", x) == strconv.Itoa(int(x)))
	})
	prove.ForAll(r, func(x, y uint32) {
		prove.Given(x != y)
		prove.Check(strconv.FormatUint(uint64(x), 10) != fmt.Sprint(y))
	})
	assert.Empty(t, r.errors)
	assert.Len(t, r.logs, 2)
}

func TestTextOfTheSmallestIntIsFound(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		return fmt.Sprintf("%d", x) != "-9223372036854775808"
	})
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: x = -9223372036854775808"}, r.errors)
}

func TestTextOfTheLargestUint64IsFound(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x uint64) bool {
		return fmt.Sprintf("%d", x) != "18446744073709551615"
	})
	assert.Empty(t, r.logs)
	assert.Equal(t, []string{"counterexample: x = 18446744073709551615"}, r.errors)
}

type grade string

func (g grade) String() string { return "grade " + string(g) }

func TestSprintfUsesTheMethodsOfArgumentsThatItsFormatLeavesOut(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		args := []any{1, grade("A")} // go vet sees the mistake without this
		return fmt.Sprintf("%d done", args...) == "1 done%!(EXTRA prove_test.grade=A)"
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "fmt.Sprintf of prove_test.grade, which has a String method")
	}
}

// errCode prints itself with a verb that uses its Error method again. go vet
// only sees that when Error does so itself.
type errCode int

func (c errCode) Error() string { return c.text() }

func (c errCode) text() string { return fmt.Sprintf("code %v", c) }

// errPlain does so with one that doesn't.
type errPlain int

func (c errPlain) Error() string { return fmt.Sprintf("code %d", c) }

// errPanics panics with itself for one code, so package fmt, which recovers from
// a panic in Error and prints its value instead, panics again and for good.
type errPanics int

func (c errPanics) Error() string {
	if c == 12345 {
		panic(c)
	}
	return "code"
}

// errRefuses panics with text, which fmt prints in place of the error's own.
type errRefuses int

func (c errRefuses) Error() string {
	if c == 12345 {
		panic(fmt.Sprintf("no code %d", int(c)))
	}
	return "code"
}

// errBoxed panics with a value that holds an error, which fmt prints with Error.
type errBoxed int

func (c errBoxed) Error() string { panic(struct{ cause errPanics }{errPanics(c)}) }

// namePanics is errPanics with a String method.
type namePanics int

func (n namePanics) String() string {
	if n == 12345 {
		panic(n)
	}
	return "name"
}

type errWaits struct{ left int }

func (e errWaits) Error() string {
	for e.left != 0 {
		e.left = -e.left
	}
	return ""
}

type errLists struct{ names []string }

func (e errLists) Error() string {
	longest := 0
	for _, name := range e.names {
		for range len(name) {
			longest = max(longest, len(name))
		}
	}
	return strconv.Itoa(longest)
}

type errCause struct{ cause error }

func (e *errCause) Error() string { return e.cause.Error() }

func TestErrorsThatNeverFinishPrintingAreNotProved(t *testing.T) {
	const mayNotReturn = "whose Error method may change something, panic or never return"
	noRecheck := prove.Recheck(false) // or a mistake here would never end
	cases := map[string]struct {
		attempt func(r testing.TB)
		says    string
	}{
		"Error calls itself": {func(r testing.TB) {
			prove.ForAll(r, func(code int) bool { return fmt.Errorf("failed: %w", errCode(code)) != nil }, noRecheck)
		}, mayNotReturn},
		"Error loops": {func(r testing.TB) {
			prove.ForAll(r, func(left int) bool { return fmt.Errorf("failed: %w", errWaits{left}) != nil }, noRecheck)
		}, mayNotReturn},
		"Error panics with its own value": {func(r testing.TB) {
			prove.ForAll(r, func(code int) bool { return fmt.Errorf("failed: %w", errPanics(code)) != nil }, noRecheck)
		}, mayNotReturn},
		"Error panics with a value that holds one that panics": {func(r testing.TB) {
			prove.ForAll(r, func(code int) bool { return fmt.Errorf("failed: %w", errBoxed(code)) != nil }, noRecheck)
		}, mayNotReturn},
		"String panics with its own value": {func(r testing.TB) {
			prove.ForAll(r, func(code int) bool { return fmt.Errorf("failed: %v", namePanics(code)) != nil }, noRecheck)
		}, "whose String method may change something, panic or never return"},
		"String of a field panics with its own value": {func(r testing.TB) {
			type named struct{ name namePanics }
			prove.ForAll(r, func(code int) bool { return fmt.Errorf("failed: %v", named{namePanics(code)}) != nil }, noRecheck)
		}, "whose String method may change something, panic or never return"},
		"an error is its own cause": {func(r testing.TB) {
			prove.ForAll(r, func(x int) bool {
				e := &errCause{}
				e.cause = e
				return fmt.Errorf("failed: %w", e) != nil
			}, noRecheck)
		}, "a value that holds itself"},
		"a list holds itself": {func(r testing.TB) {
			prove.ForAll(r, func(x int) bool {
				list := []any{x, nil}
				list[1] = list
				return fmt.Errorf("failed: %v", list) != nil
			}, noRecheck)
		}, "a value that holds itself"},
	}
	for name, c := range cases {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			c.attempt(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], c.says)
			}
		})
	}
}

func TestErrorsThatFinishPrintingAreProved(t *testing.T) {
	prove.ForAll(t, func(code int) bool {
		return errors.Is(fmt.Errorf("failed: %w", errPlain(code)), errPlain(code))
	})
	prove.ForAll(t, func(names []string) bool { return fmt.Errorf("failed: %w", errLists{names}) != nil }, prove.MaxLength(2))
	prove.ForAll(t, func(code int) bool {
		return fmt.Errorf("failed: %w", &errCause{&errCause{errPlain(code)}}) != nil
	})
	// given a panic that fmt recovers from and prints
	prove.ForAll(t, func(code int) bool { return fmt.Errorf("failed: %w", errRefuses(code)) != nil })
	// given nodes in a circle, whose pointers fmt prints but doesn't follow
	prove.ForAll(t, func(x int) bool {
		type node struct{ next []*node }
		n := &node{}
		n.next = []*node{n}
		return fmt.Errorf("failed: %v", n) != nil
	})
}
