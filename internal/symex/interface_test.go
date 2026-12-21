package symex_test

import "testing"

// As in results_test.go, each function is written as source and as Go.
const interfaceSrc = `package p

type failure struct{ code int8 }

func (f *failure) Error() string { return "failed" }

func half(a int8) (int8, error) {
	if a%2 != 0 {
		return 0, &failure{a}
	}
	return a / 2, nil
}

func NilOrNot(a, b int8) int8 {
	x, err := half(a)
	if err != nil {
		return -1
	}
	y, err := half(b)
	if err == nil {
		return x + y
	}
	return x
}

func SameError(a, b int8) int8 {
	first, second := &failure{a}, &failure{a}
	var x, y error = first, second
	if a > b {
		y = x
	}
	if b == 3 {
		x = nil
	}
	if x == y {
		return 1
	}
	if y == error(second) {
		return 2
	}
	return 3
}

type code int8

func (c code) Error() string { return "code" }

func pick3(a int8) error {
	switch {
	case a < 0:
		return code(a)
	case a < 50:
		return &failure{a}
	}
	return nil
}

func DifferentTypes(a, b int8) int8 {
	x, y := pick3(a), pick3(b)
	n := int8(0)
	if x == y {
		n += 1
	}
	if x == error(code(-7)) {
		n += 2
	}
	if y != nil {
		n += 4
	}
	return n
}

func AnyValue(a, b int8) int8 {
	values := []any{a, uint8(a), b > 0, "ab"[a&1:], [2]int8{a, b}, nil}
	n := int8(0)
	for i, v := range values {
		if v == any(b) || v == any("b") || v == any([2]int8{b, a}) || v == any(true) {
			n += 1 << i
		}
	}
	return n
}

type outcome struct {
	n   int8
	err error
}

func try(a int8) (o outcome) {
	o.n = a
	if a > 10 {
		o.err = code(a)
	}
	return o
}

func ErrorInStruct(a, b int8) int8 {
	x, y := try(a), try(b)
	if x == y {
		return 1
	}
	if x.err != nil && y.err != nil {
		return 2
	}
	return 3
}

func FirstError(a, b int8) int8 {
	var err error
	for i := range int8(4) {
		if err == nil && a+i > b {
			err = code(i)
		}
	}
	var wrapped any = err
	if wrapped == any(code(0)) {
		return 1
	}
	if wrapped == nil {
		return 2
	}
	return 3
}

func maybe(a int8) *failure {
	if a > 0 {
		return &failure{a}
	}
	return nil
}

func NilPointerIsNotNil(a, b int8) int8 {
	var err error = maybe(a)
	if err != nil {
		return 1
	}
	return 0
}

// end of source
`

type failure struct{ code int8 }

func (f *failure) Error() string { return "failed" }

func TestInterfacesMatchGo(t *testing.T) {
	assertMatchesGo(t, build(t, interfaceSrc), map[string]func(a, b int8) int8{
		"NilOrNot":           nilOrNot,
		"SameError":          sameError,
		"DifferentTypes":     differentTypes,
		"AnyValue":           anyValue,
		"ErrorInStruct":      errorInStruct,
		"FirstError":         firstError,
		"NilPointerIsNotNil": nilPointerIsNotNil,
		// more cases
	})
}

func halfGo(a int8) (int8, error) {
	if a%2 != 0 {
		return 0, &failure{a}
	}
	return a / 2, nil
}

func nilOrNot(a, b int8) int8 {
	x, err := halfGo(a)
	if err != nil {
		return -1
	}
	y, err := halfGo(b)
	if err == nil {
		return x + y
	}
	return x
}

func sameError(a, b int8) int8 {
	first, second := &failure{a}, &failure{a}
	var x, y error = first, second
	if a > b {
		y = x
	}
	if b == 3 {
		x = nil
	}
	if x == y {
		return 1
	}
	if y == error(second) {
		return 2
	}
	return 3
}

type code int8

func (c code) Error() string { return "code" }

func pick3Go(a int8) error {
	switch {
	case a < 0:
		return code(a)
	case a < 50:
		return &failure{a}
	}
	return nil
}

func differentTypes(a, b int8) int8 {
	x, y := pick3Go(a), pick3Go(b)
	n := int8(0)
	if x == y {
		n += 1
	}
	if x == error(code(-7)) {
		n += 2
	}
	if y != nil {
		n += 4
	}
	return n
}

func anyValue(a, b int8) int8 {
	values := []any{a, uint8(a), b > 0, "ab"[a&1:], [2]int8{a, b}, nil}
	n := int8(0)
	for i, v := range values {
		if v == any(b) || v == any("b") || v == any([2]int8{b, a}) || v == any(true) {
			n += 1 << i
		}
	}
	return n
}

type outcome struct {
	n   int8
	err error
}

func tryGo(a int8) (o outcome) {
	o.n = a
	if a > 10 {
		o.err = code(a)
	}
	return o
}

func errorInStruct(a, b int8) int8 {
	x, y := tryGo(a), tryGo(b)
	if x == y {
		return 1
	}
	if x.err != nil && y.err != nil {
		return 2
	}
	return 3
}

func firstError(a, b int8) int8 {
	var err error
	for i := range int8(4) {
		if err == nil && a+i > b {
			err = code(i)
		}
	}
	var wrapped any = err
	if wrapped == any(code(0)) {
		return 1
	}
	if wrapped == nil {
		return 2
	}
	return 3
}

func maybeGo(a int8) *failure {
	if a > 0 {
		return &failure{a}
	}
	return nil
}

//nolint:staticcheck // err is never nil, which is the trap being tested
func nilPointerIsNotNil(a, b int8) int8 {
	var err error = maybeGo(a)
	if err != nil {
		return 1
	}
	return 0
}
