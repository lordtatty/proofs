package symex_test

import (
	"fmt"
	"strings"
)

// theme is a part of Go that some random programs use as well as what all of
// them do.
type theme struct {
	begin     func(p *programmer)        // declares a first variable of each type
	number    func(p *programmer) string // an int expression
	condition func(p *programmer) string
	simple    func(p *programmer) // writes a statement with no block of its own
	block     func(p *programmer) // writes one with blocks
	end       func(p *programmer) // mixes its variables into out
}

// themes are used in turn. The first adds nothing.
var themes = []*theme{nil, stringTheme(), interfaceTheme(), floatTheme()}

// commonSrc is what any program may use.
const commonSrc = `
// short stops a string from growing without end in a loop.
func short(s string) string {
	if len(s) > 5 {
		return s[:5]
	}
	return s
}

func shortBytes(b []byte) []byte {
	if len(b) > 5 {
		return b[:5:5]
	}
	return b
}

func mixString(s string) int {
	n := len(s)
	if len(s) > 0 {
		n = n*3 + int(s[0]) + int(s[len(s)-1])
	}
	if len(s) > 2 {
		n = n*3 + int(s[1]) + int(s[2])
	}
	return n
}

func mixBytes(b []byte) int { return mixString(short(string(b))) }

type shape interface {
	area() int
	grow(n int) int
}

type square struct{ side int }

func (s square) area() int { return s.side * s.side }
func (s square) grow(n int) int {
	s.side += n // changes a copy
	return s.side
}

type circle struct {
	r     int
	inner shape
}

func (c *circle) area() int { return c.r * 3 }
func (c *circle) grow(n int) int {
	c.r += n
	if c.inner != nil && c.inner != shape(c) {
		return c.inner.area()
	}
	return c.r
}

type count int8

func (c count) area() int      { return int(c) }
func (c count) grow(n int) int { return int(c + count(n)) }

type box struct {
	shape
	lid int
}

func (b box) area() int { return b.shape.area() + b.lid }

func kindOf(x any) int {
	switch x := x.(type) {
	case nil:
		return 1
	case int:
		return x
	case square:
		return x.side + 2
	case *circle:
		if x == nil {
			return 3
		}
		return x.r + 4
	case interface{ area() int }:
		return 5
	case string:
		return len(x) + 6
	case error:
		return 7
	}
	return 8
}

func mixShape(s shape) int {
	if c, ok := s.(*circle); ok && c != nil {
		return c.r + 7
	}
	return kindOf(s)
}

type stack[T any] struct{ items []T }

func (s *stack[T]) push(x T) int {
	if len(s.items) < 4 {
		s.items = append(s.items, x)
	}
	return len(s.items)
}

func (s *stack[T]) pop() (x T) {
	if len(s.items) == 0 {
		return x
	}
	x = s.items[len(s.items)-1]
	s.items = s.items[:len(s.items)-1]
	return x
}

func largest[T int | int8 | uint8 | string](a T, rest ...T) T {
	for _, x := range rest {
		if x > a {
			a = x
		}
	}
	return a
}

func through[T int8 | uint8 | int32 | count](x int) int { return int(T(x) + 1) }

func swapped[A, B any](a A, b B) (B, A) { return b, a }

func change[T any](x *T, f func(T) T) T {
	old := *x
	*x = f(old)
	return old
}

func same[T comparable](a, b T) bool { return a == b }

func isZero[T comparable](a T) bool {
	var zero T
	return a == zero
}

func each[T any](xs []T) func(yield func(int, T) bool) {
	return func(yield func(int, T) bool) {
		for i, x := range xs {
			if !yield(i, x) {
				return
			}
		}
	}
}

func mixFloat(f float64) int {
	switch {
	case f != f:
		return 1
	case f == 0 && 1/f < 0:
		return 2
	case f > 1e9:
		return 3
	case f < -1e9:
		return 4
	}
	return int(f*16) + 5
}
`

// themed reports whether to write something of the theme. Its variables come
// after those of all programs.
func (p *programmer) themed(share int) bool { return p.theme != nil && p.began && p.IntN(3) < share }

func stringTheme() *theme {
	return &theme{
		begin: func(p *programmer) {
			p.declare("string", "string([]byte{byte(a), 'k', byte(b)})")
			p.declare("string", "%s", p.text(1))
			p.declare("[]byte", "[]byte(%s)", p.text(1))
			p.declare("map[string]int", "map[string]int{%s: 1, \"k\": 2}", p.one("string"))
		},
		number: func(p *programmer) string {
			return pick(p,
				fmt.Sprintf("len(%s)", p.text(1)),
				fmt.Sprintf("int(%s[%s])", p.one("string"), p.index()),
				fmt.Sprintf("int(%s[%s])", p.one("[]byte"), p.index()),
				fmt.Sprintf("len([]rune(%s))", p.text(1)),
				fmt.Sprintf("%s[%s]", p.one("map[string]int"), p.text(1)),
				fmt.Sprintf("len(%s)", p.one("map[string]int")),
				fmt.Sprintf("copy(%s, %s)", p.one("[]byte"), p.text(1)),
				fmt.Sprintf("mixString(%s)", p.text(1)))
		},
		condition: func(p *programmer) string {
			s := p.one("string")
			// Often one is how the other starts.
			return fmt.Sprintf("%s %s %s", s, pick(p, "==", "!=", "<", "<=", ">", ">="), pick(p, p.text(1), s+" + "+p.text(0), s+"[:1]"))
		},
		simple: func(p *programmer) {
			switch p.IntN(8) {
			case 0, 1:
				p.line("%s = short(%s)", p.one("string"), p.text(2))
			case 2:
				p.line("%s = short(%s + %s)", p.one("string"), p.one("string"), p.text(1))
			case 3:
				p.line("%s[%s] = byte(int(a) + %s)", p.one("[]byte"), p.index(), p.number(1))
			case 4:
				p.line("%s = shortBytes(append(%s, %s...))", p.one("[]byte"), p.one("[]byte"), p.text(1))
			case 5:
				p.declare("[]byte", "%s", pick(p, p.one("[]byte")+pick(p, "[1:]", "[:1]", "[:0]"), fmt.Sprintf("[]byte(%s)", p.text(1))))
			case 6:
				p.line("%s[%s] %s %s", p.one("map[string]int"), p.text(1), pick(p, "=", "+="), p.number(1))
			case 7:
				p.declare("string", "short(%s)", p.text(2))
			}
		},
		block: func(p *programmer) {
			switch p.IntN(3) {
			case 0:
				p.loop(fmt.Sprintf("for i, r := range short(%s) {\n%sout += int(r)", p.text(1), strings.Repeat("\t", p.indent+1)))
			case 1:
				p.line("switch %s {", p.text(1))
				p.line("case %s:", p.one("string"))
				p.block()
				p.line("case \"\", \"k\":")
				p.block()
				p.line("default:")
				p.block()
				p.line("}")
			case 2:
				p.loop(fmt.Sprintf("for i, c := range %s {\n%sout += int(c)", p.one("[]byte"), strings.Repeat("\t", p.indent+1)))
			}
		},
		end: func(p *programmer) {
			p.mix("string", "mixString(%s)")
			p.mix("[]byte", "mixBytes(%s)")
			p.mix("map[string]int", "%[1]s[\"k\"] + 5*len(%[1]s)")
		},
	}
}

func (p *programmer) mix(typ, format string) {
	for _, x := range p.vars[typ] {
		p.line("out = out*3 + "+format, x)
	}
}

// text returns a string expression.
func (p *programmer) text(depth int) string {
	if depth == 0 || p.IntN(4) == 0 {
		return pick(p, p.one("string"), p.one("string"), `""`, `"k"`, `"né"`, `"\xffk"`, `"世"`)
	}
	s := p.text(depth - 1)
	switch p.IntN(8) {
	case 0:
		return fmt.Sprintf("(%s + %s)", s, p.text(depth-1))
	case 1:
		return p.one("string") + pick(p, "[1:]", "[:1]", "[:2]", "[1:2]", "[:0]")
	case 2:
		return fmt.Sprintf("%s[%s:]", p.one("string"), p.index())
	case 3:
		if len(p.vars["[]byte"]) > 0 {
			return fmt.Sprintf("string(%s)", p.one("[]byte"))
		}
	case 4:
		return fmt.Sprintf("string(rune(%s))", p.number(1))
	case 5:
		return fmt.Sprintf("string([]rune(%s))", s)
	case 6:
		return fmt.Sprintf("string([]byte(%s))", s)
	}
	return s
}

func interfaceTheme() *theme {
	return &theme{
		begin: func(p *programmer) {
			p.declare("*circle", "&circle{%s, nil}", p.number(1))
			p.declare("shape", "shape(square{%s})", p.number(1))
			p.declare("shape", "%s", p.shape())
			p.declare("any", "any(%s)", p.anything())
			p.declare("stack", "&stack[int]{}")
			p.declare("stack of shapes", "&stack[shape]{items: []shape{%s}}", p.shape())
		},
		number: func(p *programmer) string {
			return pick(p,
				p.one("shape")+".area()",
				fmt.Sprintf("%s.grow(%s)", p.one("shape"), p.number(1)),
				fmt.Sprintf("kindOf(%s)", p.anything()),
				p.one("any")+".(int)",
				p.one("shape")+".(square).side",
				p.one("shape")+".(*circle).r",
				p.one("*circle")+".r",
				fmt.Sprintf("%s.push(%s)", p.one("stack"), p.number(1)),
				p.one("stack")+".pop()",
				fmt.Sprintf("%s.push(%s)", p.one("stack of shapes"), p.shape()),
				fmt.Sprintf("mixShape(%s.pop())", p.one("stack of shapes")),
				fmt.Sprintf("largest(%s, %s, %s)", p.number(1), p.number(1), p.number(1)),
				fmt.Sprintf("int(largest(%s(int(a) + %s), %[1]s(int(b) + %s)))", pick(p, "int8", "uint8"), p.number(1), p.number(1)),
				fmt.Sprintf("through[%s](%s)", pick(p, "int8", "uint8", "int32", "count"), p.number(1)),
				fmt.Sprintf("change(&%s, func(x int) int { return x + %s })", p.one("int"), p.number(1)),
				fmt.Sprintf("change(&%s.side, func(x int) int { return x * 2 })", "(&square{"+p.number(1)+"})"))
		},
		condition: func(p *programmer) string {
			return pick(p,
				fmt.Sprintf("%s %s %s", p.one("shape"), pick(p, "==", "!="), p.shape()),
				fmt.Sprintf("%s %s any(%s)", p.one("any"), pick(p, "==", "!="), p.anything()),
				fmt.Sprintf("%s == nil", p.one("shape")),
				fmt.Sprintf("same(%s, %s)", p.one("shape"), p.shape()),
				fmt.Sprintf("isZero(%s)", p.shape()),
				fmt.Sprintf("isZero(%s)", p.number(1)))
		},
		simple: func(p *programmer) {
			switch p.IntN(8) {
			case 0, 1:
				p.line("%s = %s", p.one("shape"), p.shape())
			case 2:
				p.line("%s = %s", p.one("any"), p.anything())
			case 3:
				p.line("%s = %s", p.one("*circle"), pick(p, "nil", p.one("*circle"), fmt.Sprintf("&circle{%s, %s}", p.number(1), p.one("shape"))))
			case 4:
				p.line("if x, ok := %s.(%s); ok {\n\t\tout += x.area()\n\t} else if %s {\n\t\tout += x.area()\n\t}",
					pick(p, p.one("shape"), p.one("any")), pick(p, "square", "count", "box", "shape"), p.condition())
			case 5:
				p.line("%s, %s = swapped(%[2]s, %[1]s)", p.one("shape"), p.one("any"))
			case 6:
				p.declare("shape", "%s", p.shape())
			case 7:
				p.line("%s.r %s %s", p.one("*circle"), pick(p, "=", "+="), p.number(1))
			}
		},
		block: func(p *programmer) {
			switch p.IntN(3) {
			case 0:
				p.line("switch x := %s.(type) {", pick(p, p.one("any"), p.one("shape")))
				p.line("case square:")
				p.line("\tout += x.side")
				p.block()
				p.line("case count, *circle:")
				p.line("\tout += mixShape(x.(shape))")
				p.block()
				p.line("case nil:")
				p.block()
				p.line("}")
			case 1:
				p.loop(fmt.Sprintf("for i, x := range %s.items {\n%sout += mixShape(x)", p.one("stack of shapes"), strings.Repeat("\t", p.indent+1)))
			case 2:
				p.loop(fmt.Sprintf("for i, x := range each(%s) {\n%sout += x", p.slice(), strings.Repeat("\t", p.indent+1)))
			}
		},
		end: func(p *programmer) {
			p.mix("*circle", "kindOf(%s)")
			p.mix("shape", "mixShape(%s)")
			p.mix("any", "kindOf(%s)")
			p.mix("stack", "%[1]s.pop() + 5*len(%[1]s.items)")
			p.mix("stack of shapes", "mixShape(%[1]s.pop()) + 5*len(%[1]s.items)")
		},
	}
}

func (p *programmer) shape() string {
	choices := []string{
		fmt.Sprintf("shape(square{%s})", p.number(1)),
		fmt.Sprintf("shape(count(%s))", p.number(1)),
		fmt.Sprintf("shape(&circle{%s, nil})", p.number(1)),
		fmt.Sprintf("shape(%s)", p.one("*circle")),
		"shape(nil)",
	}
	if len(p.vars["shape"]) > 0 {
		choices = append(choices, p.one("shape"), p.one("shape"), fmt.Sprintf("shape(box{%s, %s})", p.one("shape"), p.number(1)))
	}
	return pick(p, choices...)
}

// anything returns a value to put in an any.
func (p *programmer) anything() string {
	choices := []string{p.number(1), p.shape(), `"k"`, "nil", "int8(b)", fmt.Sprintf("square{%s}", p.number(1)), p.one("*int")}
	if len(p.vars["any"]) > 0 {
		choices = append(choices, p.one("any"))
	}
	return pick(p, choices...)
}

func floatTheme() *theme {
	return &theme{
		begin: func(p *programmer) {
			p.declare("float64", "float64(a) / 4")
			p.declare("float64", "%s / (%[1]s %s)", p.one("float64"), pick(p, "* 0", "+ 0.1", "* 1e300")) // NaN, if both are 0
			p.declare("float32", "float32(b) * 0.1")
			p.declare("[]float64", "[]float64{%s, %s, 1}", p.float(1), p.float(1))
		},
		number: func(p *programmer) string {
			return pick(p,
				fmt.Sprintf("mixFloat(%s)", p.float(2)),
				fmt.Sprintf("mixFloat(float64(%s))", p.one("float32")),
				fmt.Sprintf("mixFloat(%s[%s])", p.one("[]float64"), p.index()))
		},
		condition: func(p *programmer) string {
			return fmt.Sprintf("%s %s %s", p.float(1), pick(p, "==", "!=", "<", "<=", ">", ">="), p.float(1))
		},
		simple: func(p *programmer) {
			switch p.IntN(6) {
			case 0, 1:
				p.line("%s = %s", p.one("float64"), p.float(2))
			case 2:
				p.line("%s %s %s", p.one("float64"), pick(p, "+=", "-=", "*=", "/="), p.float(1))
			case 3:
				p.line("%s = %s", p.one("float32"), p.float32())
			case 4:
				p.line("%s[%s] = %s", p.one("[]float64"), p.index(), p.float(1))
			case 5:
				p.declare("float64", "%s", p.float(2))
			}
		},
		block: func(p *programmer) {
			switch p.IntN(2) {
			case 0:
				p.loop(fmt.Sprintf("for i, f := range %s {\n%sout += mixFloat(f)", p.one("[]float64"), strings.Repeat("\t", p.indent+1)))
			case 1:
				p.line("switch f := %s; {", p.float(1))
				p.line("case f < %s:", p.float(1))
				p.block()
				p.line("case f == f:")
				p.block()
				p.line("default:")
				p.block()
				p.line("}")
			}
		},
		end: func(p *programmer) {
			p.mix("float64", "mixFloat(%s)")
			p.mix("float32", "mixFloat(float64(%s))")
			p.mix("[]float64", "mixFloat(%[1]s[0]) + mixFloat(%[1]s[2])")
		},
	}
}

// float returns a float64 expression, whose value may be infinite or NaN.
func (p *programmer) float(depth int) string {
	if depth == 0 || p.IntN(4) == 0 {
		return pick(p, p.one("float64"), p.one("float64"), "0.1", "2.5", "-3.0", "1e300", "0.0", "5e-324")
	}
	f, g := p.float(depth-1), p.float(depth-1)
	switch p.IntN(9) {
	case 0:
		return fmt.Sprintf("float64(%s)", p.number(1))
	case 1:
		return "-" + p.one("float64")
	case 2:
		return fmt.Sprintf("max(%s, %s)", p.one("float64"), g)
	case 3:
		return fmt.Sprintf("min(%s, %s)", p.one("float64"), g)
	case 4:
		if len(p.vars["float32"]) > 0 {
			return fmt.Sprintf("float64(%s)", p.float32())
		}
	}
	// A constant that overflows or a constant division by zero doesn't compile.
	return fmt.Sprintf("(%s %s %s)", p.one("float64"), pick(p, "+", "-", "*", "/"), "("+pick(p, f, g)+"*"+p.one("float64")+")")
}

func (p *programmer) float32() string {
	return pick(p, p.one("float32"),
		fmt.Sprintf("(%s %s %s)", p.one("float32"), pick(p, "+", "-", "*", "/"), p.one("float32")),
		fmt.Sprintf("float32(%s)", p.one("float64")),
		fmt.Sprintf("float32(%s)", p.number(1)))
}
