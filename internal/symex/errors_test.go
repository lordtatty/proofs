package symex_test

import (
	"errors"
	"fmt"
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably/internal/symex"
)

// As in results_test.go, each function is written as source and as Go.
const errorsSrc = `package p

import (
	"errors"
	"fmt"
)

var _ = errors.New

func parsed(a int8) (int8, error) {
	if a < 0 {
		return 0, fmt.Errorf("negative: %d", a)
	}
	return a, nil
}

func Formatted(a, b int8) int8 {
	x, err := parsed(a)
	y, other := parsed(b)
	if err != nil && other != nil {
		if err == other {
			return -9
		}
		return -1
	}
	if err != nil || other != nil {
		return -2
	}
	return x ^ y
}

func Wrapped(a, b int8) int8 {
	base, other := errors.New("base"), errors.New("base")
	var err error = base
	if a > 0 {
		err = fmt.Errorf("%d%%: %-5w", a, base)
	}
	if a > 50 {
		err = fmt.Errorf("again: %v %w", b, err)
	}
	if b < 0 {
		err = fmt.Errorf("hidden: %v", err)
	}
	if b == 7 {
		err = fmt.Errorf("two: %w, %w", other, err)
	}
	if b == 14 {
		err = nil
	}
	n := int8(0)
	if errors.Is(err, base) {
		n += 1
	}
	if errors.Is(err, other) {
		n += 2
	}
	if errors.Is(err, nil) {
		n += 4
	}
	if errors.Is(base, err) {
		n += 8
	}
	return n
}

type code int8

func (c code) Error() string { return "code" }

type list []int8

func (l list) Error() string { return "list" }

func WrappedOwnType(a, b int8) int8 {
	err := fmt.Errorf("%w", code(a))
	n := int8(0)
	if errors.Is(err, code(b)) {
		n += 1
	}
	if errors.Is(list{a}, list{a}) {
		n += 2
	}
	if errors.Is(fmt.Errorf("%w then %w", list{b}, code(3)), code(a)) {
		n += 4
	}
	if errors.Is(fmt.Errorf("%w", nil), nil) {
		n += 8
	}
	return n
}

type tooBig struct {
	Limit, Got int8
	Name       string
}

func (e *tooBig) Error() string {
	sign := ""
	if e.Got < 0 {
		sign = "-"
	}
	return fmt.Sprintf("%s: %s%d is over %d", e.Name, sign, e.Got, e.Limit) + describe(e.Limit)
}

func describe(limit int8) string {
	parts := [2]string{"small", "large"}
	if limit > 9 {
		parts[0] = "big"
	}
	return parts[0]
}

func OwnTypePrinted(a, b int8) int8 {
	cause := &tooBig{Limit: b, Got: a}
	err := fmt.Errorf("checking: %w", cause)
	if errors.Is(err, cause) && !errors.Is(err, &tooBig{Limit: b, Got: a}) {
		return a
	}
	return b
}

var errLow, errHigh = errors.New("low"), fmt.Errorf("high")

func inRange(a int8) error {
	if a < -20 {
		return errLow
	}
	if a > 20 {
		return fmt.Errorf("%d: %w", a, errHigh)
	}
	return nil
}

func SharedErrors(a, b int8) int8 {
	x, y := inRange(a), inRange(b)
	n := int8(0)
	if x == y {
		n += 1
	}
	if x == errLow {
		n += 2
	}
	if errors.Is(y, errHigh) {
		n += 4
	}
	if errors.Is(y, errLow) {
		n += 8
	}
	if errLow == errHigh {
		n += 16
	}
	return n
}

type level int8

func (l level) String() string { return [...]string{"low", "high"}[l&1] }

type levelError struct{ at level }

func (e levelError) Error() string { return fmt.Sprintf("at %v", e.at) }

func NestedPrinting(a, b int8) int8 {
	err := fmt.Errorf("%w", levelError{level(a)})
	if errors.Is(err, levelError{level(b)}) {
		return 1
	}
	return 0
}

func SpreadArguments(a, b int8) int8 {
	first, second := errors.New("first"), errors.New("second")
	n := 1
	if a > 0 {
		n = 2
	}
	args := []any{first, second}
	err := fmt.Errorf("%w %w", args[:n]...)
	if errors.Is(err, second) {
		return 1
	}
	return b
}

var errShared = errors.New("shared")

type badValue struct {
	name string
	got  int8
}

func (e badValue) Error() string { return "bad " + e.name }

func validate(a int8) error {
	switch {
	case a < 0:
		return errors.New("negative")
	case a < 20:
		return errShared
	case a < 40:
		return badValue{"size", a}
	case a < 60:
		return fmt.Errorf("just text")
	}
	return nil
}

func ErrorText(a, b int8) int8 {
	err, other := validate(a), validate(b)
	if err == nil || other == nil {
		return -1
	}
	text := err.Error()
	if text == other.Error() {
		return 100
	}
	return int8(len(text)) ^ int8(text[len(text)-1])
}

type queryError struct {
	id    int8
	cause error
}

func (e *queryError) Error() string { return "query" }

func (e *queryError) Unwrap() error { return e.cause }

type severalErrors []error

func (s severalErrors) Error() string { return "several" }

func (s severalErrors) Unwrap() []error { return s }

type sameTens int8

func (s sameTens) Error() string { return "tens" }

func (s sameTens) Is(target error) bool {
	t, ok := target.(sameTens)
	return ok && s/10 == t/10
}

func OwnMethods(a, b int8) int8 {
	base := errors.New("base")
	var err error = &queryError{a, base}
	if a > 0 {
		err = &queryError{a, fmt.Errorf("%d: %w", a, sameTens(a))}
	}
	if a > 30 {
		err = severalErrors{sameTens(b), nil, err}
	}
	if a < -60 {
		err = &queryError{}
	}
	n := int8(0)
	if errors.Is(err, base) {
		n += 1
	}
	if errors.Is(err, sameTens(b)) {
		n += 2
	}
	if errors.Is(err, sameTens(35)) {
		n += 4
	}
	return n
}

func JoinedErrors(a, b int8) int8 {
	x, y := errors.New("x"), errors.New("y")
	var first, second error
	if a > 0 {
		first = x
	}
	if b > 0 {
		second = fmt.Errorf("y: %w", y)
	}
	err := errors.Join(first, second)
	n := int8(0)
	if err == nil {
		n += 1
	}
	if errors.Is(err, x) {
		n += 2
	}
	if errors.Is(err, y) {
		n += 4
	}
	if err == errors.Join(first, second) {
		n += 8
	}
	if errors.Join() == nil && errors.Join(nil, nil) == nil {
		n += 16
	}
	return n
}

type ranked interface {
	error
	rank() int8
}

type soft int8

func (s soft) Error() string { return "soft" }

func (s soft) rank() int8 { return int8(s) }

type hard struct{ at int8 }

func (h *hard) Error() string { return "hard" }

func (h *hard) rank() int8 { return h.at + 1 }

func FoundAs(a, b int8) int8 {
	err := errors.Join(nil, fmt.Errorf("%w", soft(a)), &hard{b}, soft(b))
	if a > 10 {
		err = &queryError{a, &hard{a}}
	}
	if a > 40 {
		err = errors.New("neither")
	}
	if a > 70 {
		err = nil
	}
	s := soft(99)
	isSoft := errors.As(err, &s)
	var h *hard
	isHard := errors.As(err, &h)
	if isHard {
		h.at++ // it is the same variable, not a copy
	}
	var r ranked
	isRanked := errors.As(err, &r)
	found, ok := errors.AsType[*hard](err)
	n := int8(s)
	if isSoft {
		n ^= 2
	}
	if isHard {
		n ^= h.at
	}
	if isRanked {
		n ^= r.rank()
	}
	if ok != isHard || ok && found != h {
		return -128
	}
	return n
}

type stepError struct {
	step  string
	cause error
}

func (e *stepError) Error() string { return e.step + ": " + e.cause.Error() }

func (e *stepError) Unwrap() error { return e.cause }

type noteError struct{ cause error }

func (e noteError) Error() string { return fmt.Sprintf("note: %v", e.cause) }

func PrintsItsCause(a, b int8) int8 {
	cause := errors.New("cause")
	var err error = &stepError{"first", cause}
	if a > 0 {
		err = noteError{err}
	}
	outer := fmt.Errorf("outer: %w", err)
	var step *stepError
	n := int8(0)
	if errors.Is(outer, cause) {
		n += 1
	}
	if errors.As(outer, &step) {
		n += 2
	}
	return n
}

type fragile struct{ cause *queryError }

func (f fragile) Error() string { return "fragile" }

func (f fragile) Unwrap() error { return f.cause.cause } // panics without a cause

func SearchOrder(a, b int8) int8 {
	var first error
	if a > 0 {
		first = soft(a)
	}
	s := soft(0)
	errors.As(errors.Join(first, soft(b)), &s)
	n := int8(s)
	if first != nil && errors.Is(errors.Join(first, fragile{}), first) {
		n ^= 64
	}
	return n
}

// end of source
`

func TestErrorsMatchGo(t *testing.T) {
	assertMatchesGo(t, build(t, errorsSrc), map[string]func(a, b int8) int8{
		"Formatted":       formatted,
		"Wrapped":         wrapped,
		"WrappedOwnType":  wrappedOwnType,
		"OwnTypePrinted":  ownTypePrinted,
		"SharedErrors":    sharedErrors,
		"NestedPrinting":  nestedPrinting,
		"SpreadArguments": spreadArguments,
		"ErrorText":       errorText,
		"OwnMethods":      ownMethods,
		"JoinedErrors":    joinedErrors,
		"FoundAs":         foundAs,
		"PrintsItsCause":  printsItsCause,
		"SearchOrder":     searchOrder,
		// more cases
	})
}

func parsedGo(a int8) (int8, error) {
	if a < 0 {
		return 0, fmt.Errorf("negative: %d", a)
	}
	return a, nil
}

func formatted(a, b int8) int8 {
	x, err := parsedGo(a)
	y, other := parsedGo(b)
	if err != nil && other != nil {
		if err == other {
			return -9
		}
		return -1
	}
	if err != nil || other != nil {
		return -2
	}
	return x ^ y
}

func wrapped(a, b int8) int8 {
	base, other := errors.New("base"), errors.New("base")
	err := base
	if a > 0 {
		err = fmt.Errorf("%d%%: %-5w", a, base)
	}
	if a > 50 {
		err = fmt.Errorf("again: %v %w", b, err)
	}
	if b < 0 {
		err = fmt.Errorf("hidden: %v", err)
	}
	if b == 7 {
		err = fmt.Errorf("two: %w, %w", other, err)
	}
	if b == 14 {
		err = nil
	}
	n := int8(0)
	if errors.Is(err, base) {
		n += 1
	}
	if errors.Is(err, other) {
		n += 2
	}
	if errors.Is(err, nil) {
		n += 4
	}
	if errors.Is(base, err) {
		n += 8
	}
	return n
}

type list []int8

func (l list) Error() string { return "list" }

func wrappedOwnType(a, b int8) int8 {
	err := fmt.Errorf("%w", code(a))
	n := int8(0)
	if errors.Is(err, code(b)) {
		n += 1
	}
	if errors.Is(list{a}, list{a}) {
		n += 2
	}
	if errors.Is(fmt.Errorf("%w then %w", list{b}, code(3)), code(a)) {
		n += 4
	}
	if errors.Is(fmt.Errorf("%w", nil), nil) {
		n += 8
	}
	return n
}

func TestFormatWrapsTheSameArgumentsAsErrorf(t *testing.T) {
	formats := []string{
		"", "%", "%%", "%%w", "%w", "%d %w", "%w %w", "%5.2w%w", "%+w %-08d %w",
		"%é%w", "100%% of %s: %w", "%w%", "%w %w %w %w %w", "%!w %w", "%.w%w", "%v",
	}
	args := []any{errors.New("0"), errors.New("1"), errors.New("2"), errors.New("3")}
	for _, format := range formats {
		// given the arguments that a real fmt.Errorf wraps
		var want []int
		err := fmt.Errorf(format, args...) //nolint:govet // some are wrong on purpose
		for i, arg := range args {
			if errors.Is(err, arg.(error)) {
				want = append(want, i)
			}
		}

		// then the same ones are found, ignoring any past the last argument
		got, ok := symex.WrappedArgs(format)
		got = slices.DeleteFunc(got, func(i int) bool { return i >= len(args) })
		assert.True(t, ok, format)
		assert.ElementsMatch(t, want, got, format)
	}
}

type tooBig struct {
	Limit, Got int8
	Name       string
}

func (e *tooBig) Error() string {
	sign := ""
	if e.Got < 0 {
		sign = "-"
	}
	return fmt.Sprintf("%s: %s%d is over %d", e.Name, sign, e.Got, e.Limit) + describeGo(e.Limit)
}

func describeGo(limit int8) string {
	parts := [2]string{"small", "large"}
	if limit > 9 {
		parts[0] = "big"
	}
	return parts[0]
}

func ownTypePrinted(a, b int8) int8 {
	cause := &tooBig{Limit: b, Got: a}
	err := fmt.Errorf("checking: %w", cause)
	if errors.Is(err, cause) && !errors.Is(err, &tooBig{Limit: b, Got: a}) {
		return a
	}
	return b
}

var errLow, errHigh = errors.New("low"), fmt.Errorf("high")

func inRangeGo(a int8) error {
	if a < -20 {
		return errLow
	}
	if a > 20 {
		return fmt.Errorf("%d: %w", a, errHigh)
	}
	return nil
}

func sharedErrors(a, b int8) int8 {
	x, y := inRangeGo(a), inRangeGo(b)
	n := int8(0)
	if x == y {
		n += 1
	}
	if x == errLow {
		n += 2
	}
	if errors.Is(y, errHigh) {
		n += 4
	}
	if errors.Is(y, errLow) {
		n += 8
	}
	if errLow == errHigh {
		n += 16
	}
	return n
}

type level int8

func (l level) String() string { return [...]string{"low", "high"}[l&1] }

type levelError struct{ at level }

func (e levelError) Error() string { return fmt.Sprintf("at %v", e.at) }

func nestedPrinting(a, b int8) int8 {
	err := fmt.Errorf("%w", levelError{level(a)})
	if errors.Is(err, levelError{level(b)}) {
		return 1
	}
	return 0
}

func spreadArguments(a, b int8) int8 {
	first, second := errors.New("first"), errors.New("second")
	n := 1
	if a > 0 {
		n = 2
	}
	args := []any{first, second}
	err := fmt.Errorf("%w %w", args[:n]...)
	if errors.Is(err, second) {
		return 1
	}
	return b
}

var errShared = errors.New("shared")

type badValue struct {
	name string
	got  int8
}

func (e badValue) Error() string { return "bad " + e.name }

func validateGo(a int8) error {
	switch {
	case a < 0:
		return errors.New("negative")
	case a < 20:
		return errShared
	case a < 40:
		return badValue{"size", a}
	case a < 60:
		return fmt.Errorf("just text")
	}
	return nil
}

func errorText(a, b int8) int8 {
	err, other := validateGo(a), validateGo(b)
	if err == nil || other == nil {
		return -1
	}
	text := err.Error()
	if text == other.Error() {
		return 100
	}
	return int8(len(text)) ^ int8(text[len(text)-1])
}

type queryError struct {
	id    int8
	cause error
}

func (e *queryError) Error() string { return "query" }

func (e *queryError) Unwrap() error { return e.cause }

type severalErrors []error

func (s severalErrors) Error() string { return "several" }

func (s severalErrors) Unwrap() []error { return s }

type sameTens int8

func (s sameTens) Error() string { return "tens" }

func (s sameTens) Is(target error) bool {
	t, ok := target.(sameTens)
	return ok && s/10 == t/10
}

func ownMethods(a, b int8) int8 {
	base := errors.New("base")
	var err error = &queryError{a, base}
	if a > 0 {
		err = &queryError{a, fmt.Errorf("%d: %w", a, sameTens(a))}
	}
	if a > 30 {
		err = severalErrors{sameTens(b), nil, err}
	}
	if a < -60 {
		err = &queryError{}
	}
	n := int8(0)
	if errors.Is(err, base) {
		n += 1
	}
	if errors.Is(err, sameTens(b)) {
		n += 2
	}
	if errors.Is(err, sameTens(35)) {
		n += 4
	}
	return n
}

func joinedErrors(a, b int8) int8 {
	x, y := errors.New("x"), errors.New("y")
	var first, second error
	if a > 0 {
		first = x
	}
	if b > 0 {
		second = fmt.Errorf("y: %w", y)
	}
	err := errors.Join(first, second)
	n := int8(0)
	if err == nil {
		n += 1
	}
	if errors.Is(err, x) {
		n += 2
	}
	if errors.Is(err, y) {
		n += 4
	}
	if err == errors.Join(first, second) {
		n += 8
	}
	if errors.Join() == nil && errors.Join(nil, nil) == nil {
		n += 16
	}
	return n
}

type ranked interface {
	error
	rank() int8
}

type soft int8

func (s soft) Error() string { return "soft" }

func (s soft) rank() int8 { return int8(s) }

type hard struct{ at int8 }

func (h *hard) Error() string { return "hard" }

func (h *hard) rank() int8 { return h.at + 1 }

func foundAs(a, b int8) int8 {
	err := errors.Join(nil, fmt.Errorf("%w", soft(a)), &hard{b}, soft(b))
	if a > 10 {
		err = &queryError{a, &hard{a}}
	}
	if a > 40 {
		err = errors.New("neither")
	}
	if a > 70 {
		err = nil
	}
	s := soft(99)
	isSoft := errors.As(err, &s)
	var h *hard
	isHard := errors.As(err, &h)
	if isHard {
		h.at++ // it is the same variable, not a copy
	}
	var r ranked
	isRanked := errors.As(err, &r)
	found, ok := errors.AsType[*hard](err)
	n := int8(s)
	if isSoft {
		n ^= 2
	}
	if isHard {
		n ^= h.at
	}
	if isRanked {
		n ^= r.rank()
	}
	if ok != isHard || ok && found != h {
		return -128
	}
	return n
}

type stepError struct {
	step  string
	cause error
}

func (e *stepError) Error() string { return e.step + ": " + e.cause.Error() }

func (e *stepError) Unwrap() error { return e.cause }

type noteError struct{ cause error }

func (e noteError) Error() string { return fmt.Sprintf("note: %v", e.cause) }

func printsItsCause(a, b int8) int8 {
	cause := errors.New("cause")
	var err error = &stepError{"first", cause}
	if a > 0 {
		err = noteError{err}
	}
	outer := fmt.Errorf("outer: %w", err)
	var step *stepError
	n := int8(0)
	if errors.Is(outer, cause) {
		n += 1
	}
	if errors.As(outer, &step) {
		n += 2
	}
	return n
}

type fragile struct{ cause *queryError }

func (f fragile) Error() string { return "fragile" }

func (f fragile) Unwrap() error { return f.cause.cause } // panics without a cause

func searchOrder(a, b int8) int8 {
	var first error
	if a > 0 {
		first = soft(a)
	}
	s := soft(0)
	errors.As(errors.Join(first, soft(b)), &s)
	n := int8(s)
	if first != nil && errors.Is(errors.Join(first, fragile{}), first) {
		n ^= 64
	}
	return n
}
