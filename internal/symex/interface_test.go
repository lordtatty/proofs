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

type meters int8

func pickAny(a int8) any {
	switch {
	case a < -40:
		return nil
	case a < 0:
		return a
	case a < 40:
		return meters(a)
	}
	return "text"
}

func Asserted(a, b int8) int8 {
	v := pickAny(a)
	if n, ok := v.(int8); ok {
		return n ^ b
	}
	m, ok := v.(meters)
	if ok {
		return int8(m) + 1
	}
	if m != 0 {
		return -99
	}
	if s, ok := v.(string); ok {
		return int8(len(s))
	}
	return 7
}

type sized interface{ size() int8 }

type crate struct{ w int8 }

func (c crate) size() int8 { return c.w }

type barrel struct{ r int8 }

func (b *barrel) size() int8 { return b.r }

func Switched(a, b int8) int8 {
	var v any = crate{a}
	if a > 9 {
		v = &barrel{a}
	}
	if a > 19 {
		v = barrel{a} // its pointer has the method, but it doesn't
	}
	if a > 29 {
		v = b
	}
	if a > 39 {
		v = nil
	}
	switch v := v.(type) {
	case nil:
		return -1
	case int8, bool:
		if v == b {
			return -2
		}
		return -3
	case sized:
		if v == nil {
			return -9
		}
		if c, ok := v.(crate); ok {
			return c.w
		}
		return -4
	}
	return -5
}

type counter interface{ add(n int8) int8 }

type plain struct{ total int8 }

func (p *plain) add(n int8) int8 { p.total += n; return p.total }

type double struct{ plain }

func (d *double) add(n int8) int8 { return d.plain.add(n) + d.plain.add(n) }

type fixed int8

func (f fixed) add(n int8) int8 { return int8(f) - n }

type outer struct{ counter }

func Dispatched(a, b int8) int8 {
	p, d := &plain{a}, &double{plain{b}}
	f := fixed(3)
	var c counter = p
	if a > 0 {
		c = d
	}
	if a > 20 {
		c = f
	}
	if a > 40 {
		c = &f
	}
	if a > 60 {
		c = outer{p}
	}
	first := c.add(b)
	second := c.add(1)
	return first ^ second ^ p.total ^ d.total
}

// end of source
`

type failure struct{ code int8 }

func (f *failure) Error() string { return "failed" }

func TestInterfacesMatchGo(t *testing.T) {
	t.Parallel()
	assertMatchesGo(t, build(t, interfaceSrc), map[string]func(a, b int8) int8{
		"NilOrNot":           nilOrNot,
		"SameError":          sameError,
		"DifferentTypes":     differentTypes,
		"AnyValue":           anyValue,
		"ErrorInStruct":      errorInStruct,
		"FirstError":         firstError,
		"NilPointerIsNotNil": nilPointerIsNotNil,
		"Asserted":           asserted,
		"Switched":           switched,
		"Dispatched":         dispatched,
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

type meters int8

func pickAnyGo(a int8) any {
	switch {
	case a < -40:
		return nil
	case a < 0:
		return a
	case a < 40:
		return meters(a)
	}
	return "text"
}

func asserted(a, b int8) int8 {
	v := pickAnyGo(a)
	if n, ok := v.(int8); ok {
		return n ^ b
	}
	m, ok := v.(meters)
	if ok {
		return int8(m) + 1
	}
	if m != 0 {
		return -99
	}
	if s, ok := v.(string); ok {
		return int8(len(s))
	}
	return 7
}

type sized interface{ size() int8 }

type crate struct{ w int8 }

func (c crate) size() int8 { return c.w }

type barrel struct{ r int8 }

func (b *barrel) size() int8 { return b.r }

func switched(a, b int8) int8 {
	var v any = crate{a}
	if a > 9 {
		v = &barrel{a}
	}
	if a > 19 {
		v = barrel{a} // its pointer has the method, but it doesn't
	}
	if a > 29 {
		v = b
	}
	if a > 39 {
		v = nil
	}
	switch v := v.(type) {
	case nil:
		return -1
	case int8, bool:
		if v == b {
			return -2
		}
		return -3
	case sized:
		if v == nil {
			return -9
		}
		if c, ok := v.(crate); ok {
			return c.w
		}
		return -4
	}
	return -5
}

type counter interface{ add(n int8) int8 }

type plain struct{ total int8 }

func (p *plain) add(n int8) int8 { p.total += n; return p.total }

type double struct{ plain }

func (d *double) add(n int8) int8 { return d.plain.add(n) + d.plain.add(n) }

type fixed int8

func (f fixed) add(n int8) int8 { return int8(f) - n }

type outer struct{ counter }

func dispatched(a, b int8) int8 {
	p, d := &plain{a}, &double{plain{b}}
	f := fixed(3)
	var c counter = p
	if a > 0 {
		c = d
	}
	if a > 20 {
		c = f
	}
	if a > 40 {
		c = &f
	}
	if a > 60 {
		c = outer{p}
	}
	first := c.add(b)
	second := c.add(1)
	return first ^ second ^ p.total ^ d.total
}
