package symex_test

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"

	"github.com/lordtatty/proofs/internal/term"
)

// FuzzTranslatedFunctionsGiveWhatGoGives makes a random integer function out
// of program, translates it, and checks the formulas against Go for inputs a
// and b and for the edge values of each type. Go's answer comes from applying
// Go's own operators at each type, so it shares no code with the translation.
func FuzzTranslatedFunctionsGiveWhatGoGives(f *testing.F) {
	// func F(a int16, b int8) uint64 { v0 := (b << uint64(a)); ... }, whose
	// shift count is wider than b
	f.Add([]byte{1, 0, 0, 0, 5, 0, 0, 1, 7, 0, 0}, uint64(0), uint64(0))
	seeds := rand.New(rand.NewPCG(1, 2))
	for range 20 {
		program := make([]byte, 64)
		for i := range program {
			program[i] = byte(seeds.Uint32())
		}
		f.Add(program, seeds.Uint64(), seeds.Uint64())
	}
	f.Fuzz(func(t *testing.T, program []byte, a, b uint64) {
		fn := generated(program)
		tr := translate(t, build(t, fn.source()), "F")
		for _, in := range fn.inputs(a, b) {
			want, panicked := fn.run(in)
			env := term.Env{}
			for i, p := range tr.Params {
				env[p.Var.Name()] = kinds[fn.params[i]].mask(in[i])
			}
			if fires := anyFires(tr.Panics, env); fires != panicked {
				t.Fatalf("with %s, the formulas say panics = %v, Go says %v, for\n%s",
					fn.described(in), fires, panicked, fn.source())
			}
			if panicked {
				continue
			}
			if got := term.Eval(tr.Result, env); got != want {
				t.Fatalf("with %s, the formulas give %d, Go gives %d, for\n%s",
					fn.described(in), got, want, fn.source())
			}
		}
	})
}

// kind is an integer type, and what Go's operators do at that type. Values
// are held as the type's value converted to uint64.
type kind struct {
	name    string
	bits    int
	signed  bool
	of      func(v uint64) uint64 // v converted to this type
	ofInt   func(v int64) uint64  // v converted to this type
	binary  func(op string, x, y uint64) uint64
	unary   func(op string, x uint64) uint64
	shift   func(op string, x uint64, count uint64, countSigned bool) uint64
	compare func(op string, x, y uint64) bool
}

type integer interface {
	~int8 | ~int16 | ~int32 | ~int64 | ~uint8 | ~uint16 | ~uint32 | ~uint64
}

func kindOf[T integer](name string, bits int) kind {
	var zero T
	return kind{
		name:   name,
		bits:   bits,
		signed: ^zero < 0,
		of:     func(v uint64) uint64 { return uint64(T(v)) },
		ofInt:  func(v int64) uint64 { return uint64(T(v)) },
		binary: func(op string, x, y uint64) uint64 {
			a, b := T(x), T(y)
			switch op {
			case "+":
				return uint64(a + b)
			case "-":
				return uint64(a - b)
			case "*":
				return uint64(a * b)
			case "/":
				return uint64(a / b)
			case "%":
				return uint64(a % b)
			case "&":
				return uint64(a & b)
			case "|":
				return uint64(a | b)
			case "^":
				return uint64(a ^ b)
			}
			return uint64(a &^ b)
		},
		unary: func(op string, x uint64) uint64 {
			if op == "-" {
				return uint64(-T(x))
			}
			return uint64(^T(x))
		},
		shift: func(op string, x uint64, count uint64, countSigned bool) uint64 {
			a := T(x)
			if countSigned {
				n := int64(count)
				if op == "<<" {
					return uint64(a << n)
				}
				return uint64(a >> n)
			}
			if op == "<<" {
				return uint64(a << count)
			}
			return uint64(a >> count)
		},
		compare: func(op string, x, y uint64) bool {
			a, b := T(x), T(y)
			switch op {
			case "<":
				return a < b
			case "<=":
				return a <= b
			case "==":
				return a == b
			}
			return a != b
		},
	}
}

var kinds = []kind{
	kindOf[int8]("int8", 8), kindOf[int16]("int16", 16), kindOf[int32]("int32", 32), kindOf[int64]("int64", 64),
	kindOf[uint8]("uint8", 8), kindOf[uint16]("uint16", 16), kindOf[uint32]("uint32", 32), kindOf[uint64]("uint64", 64),
}

// convert returns x, a value of k, converted to kind to.
func (k kind) convert(x uint64, to kind) uint64 {
	if k.signed {
		return to.ofInt(int64(x))
	}
	return to.of(x)
}

// mask returns x, a value of k, as the bits a formula holds it in.
func (k kind) mask(x uint64) uint64 {
	if k.bits == 64 {
		return x
	}
	return x & (1<<k.bits - 1)
}

// edges returns the values of k most likely to go wrong.
func (k kind) edges() []uint64 {
	high := uint64(1) << (k.bits - 1)
	return []uint64{0, 1, k.of(high - 1), k.of(high), k.of(^uint64(0))}
}

// frame holds the values of a generated function's variables as it runs.
type frame struct {
	params [2]uint64
	consts []int64
	locals []uint64
}

// expr is an integer expression in a generated function.
type expr interface {
	kind() int
	src() string
	eval(f *frame) uint64 // panics as Go would
}

type param struct{ i, k int }

func (p param) kind() int            { return p.k }
func (p param) src() string          { return "ab"[p.i : p.i+1] }
func (p param) eval(f *frame) uint64 { return f.params[p.i] }

// constant is a variable of type int set once to a number, so that Go
// doesn't fold or reject expressions over it at compile time.
type constant struct{ i, k int }

func (c constant) kind() int            { return c.k }
func (c constant) src() string          { return fmt.Sprintf("%s(c%d)", kinds[c.k].name, c.i) }
func (c constant) eval(f *frame) uint64 { return kinds[c.k].ofInt(f.consts[c.i]) }

type local struct{ i, k int }

func (l local) kind() int            { return l.k }
func (l local) src() string          { return fmt.Sprintf("v%d", l.i) }
func (l local) eval(f *frame) uint64 { return f.locals[l.i] }

type binary struct {
	op   string
	x, y expr
}

func (b binary) kind() int   { return b.x.kind() }
func (b binary) src() string { return fmt.Sprintf("(%s %s %s)", b.x.src(), b.op, b.y.src()) }
func (b binary) eval(f *frame) uint64 {
	x, y := b.x.eval(f), b.y.eval(f)
	return kinds[b.kind()].binary(b.op, x, y)
}

type shift struct {
	op       string
	x, count expr
}

func (s shift) kind() int   { return s.x.kind() }
func (s shift) src() string { return fmt.Sprintf("(%s %s %s)", s.x.src(), s.op, s.count.src()) }
func (s shift) eval(f *frame) uint64 {
	x, n := s.x.eval(f), s.count.eval(f)
	return kinds[s.kind()].shift(s.op, x, n, kinds[s.count.kind()].signed)
}

type unary struct {
	op string
	x  expr
}

func (u unary) kind() int            { return u.x.kind() }
func (u unary) src() string          { return fmt.Sprintf("(%s%s)", u.op, u.x.src()) }
func (u unary) eval(f *frame) uint64 { return kinds[u.kind()].unary(u.op, u.x.eval(f)) }

type conversion struct {
	to int
	x  expr
}

func (c conversion) kind() int   { return c.to }
func (c conversion) src() string { return fmt.Sprintf("%s(%s)", kinds[c.to].name, c.x.src()) }
func (c conversion) eval(f *frame) uint64 {
	return kinds[c.x.kind()].convert(c.x.eval(f), kinds[c.to])
}

// statement sets local v<i> to value, then to otherwise if x op y.
type statement struct {
	value     expr
	op        string
	x, y      expr
	otherwise expr
}

// function is a generated func F(a, b) uint64, which returns its locals
// converted to uint64 and xored together.
type function struct {
	params [2]int
	consts []int64
	body   []statement
}

// generated decodes program into a function. Every program makes one; once
// its bytes run out, it reads zeros.
func generated(program []byte) function {
	g := &generator{program: program}
	fn := function{params: [2]int{g.kind(), g.kind()}}
	g.fn = &fn
	for range 1 + g.next()%4 {
		k := g.kind()
		s := statement{value: g.expr(k, 3)}
		if g.next()%2 == 1 {
			ck := g.kind()
			s.op = []string{"<", "<=", "==", "!="}[g.next()%4]
			s.x, s.y, s.otherwise = g.expr(ck, 2), g.expr(ck, 2), g.expr(k, 2)
		}
		fn.body = append(fn.body, s)
		g.locals = append(g.locals, k)
	}
	return fn
}

type generator struct {
	program []byte
	fn      *function
	locals  []int
}

func (g *generator) next() int {
	if len(g.program) == 0 {
		return 0
	}
	b := g.program[0]
	g.program = g.program[1:]
	return int(b)
}

func (g *generator) kind() int { return g.next() % len(kinds) }

// as returns e converted to kind k, if it isn't already of it.
func as(k int, e expr) expr {
	if e.kind() == k {
		return e
	}
	return conversion{k, e}
}

var extremes = []int64{127, -128, 255, 32767, -32768, 65535, 1<<31 - 1, -1 << 31, 1<<32 - 1, 1<<63 - 1, -1 << 63}

func (g *generator) expr(k, depth int) expr {
	choice := g.next()
	if depth == 0 {
		choice %= 3
	}
	switch choice % 8 {
	case 0:
		i := g.next() % 2
		return as(k, param{i, g.fn.params[i]})
	case 1:
		n := int64(int8(g.next()))
		if n < -100 {
			n = extremes[int(-n)%len(extremes)]
		}
		g.fn.consts = append(g.fn.consts, n)
		return constant{len(g.fn.consts) - 1, k}
	case 2:
		if len(g.locals) == 0 {
			return as(k, param{0, g.fn.params[0]})
		}
		i := g.next() % len(g.locals)
		return as(k, local{i, g.locals[i]})
	case 3, 4:
		op := []string{"+", "-", "*", "/", "%", "&", "|", "^", "&^"}[g.next()%9]
		return binary{op, g.expr(k, depth-1), g.expr(k, depth-1)}
	case 5:
		op := []string{"<<", ">>"}[g.next()%2]
		return shift{op, g.expr(k, depth-1), g.expr(g.kind(), depth-1)}
	case 6:
		return unary{[]string{"-", "^"}[g.next()%2], g.expr(k, depth-1)}
	}
	return as(k, g.expr(g.kind(), depth-1))
}

func (fn function) source() string {
	var b strings.Builder
	fmt.Fprintf(&b, "package p\n\nfunc F(a %s, b %s) uint64 {\n", kinds[fn.params[0]].name, kinds[fn.params[1]].name)
	for i, c := range fn.consts {
		fmt.Fprintf(&b, "\tc%d := %d\n\t_ = c%d\n", i, c, i)
	}
	for i, s := range fn.body {
		fmt.Fprintf(&b, "\tv%d := %s\n\t_ = v%d\n", i, s.value.src(), i)
		if s.otherwise != nil {
			fmt.Fprintf(&b, "\tif %s %s %s {\n\t\tv%d = %s\n\t}\n", s.x.src(), s.op, s.y.src(), i, s.otherwise.src())
		}
	}
	returned := make([]string, len(fn.body))
	for i := range fn.body {
		returned[i] = fmt.Sprintf("uint64(v%d)", i)
	}
	fmt.Fprintf(&b, "\treturn %s\n}\n", strings.Join(returned, " ^ "))
	return b.String()
}

// inputs returns a and b, then each pair of edge values, as the parameters'
// types.
func (fn function) inputs(a, b uint64) [][2]uint64 {
	pa, pb := kinds[fn.params[0]], kinds[fn.params[1]]
	in := [][2]uint64{{pa.of(a), pb.of(b)}}
	for _, x := range pa.edges() {
		for _, y := range pb.edges() {
			in = append(in, [2]uint64{x, y})
		}
	}
	return in
}

// described returns in as Go would write it, such as "a = -1, b = 255".
func (fn function) described(in [2]uint64) string {
	text := make([]string, 2)
	for i, k := range fn.params {
		if kinds[k].signed {
			text[i] = fmt.Sprintf("%s = %d", "ab"[i:i+1], int64(in[i]))
		} else {
			text[i] = fmt.Sprintf("%s = %d", "ab"[i:i+1], in[i])
		}
	}
	return strings.Join(text, ", ")
}

// run returns what Go gives for fn(in), or whether it panics.
func (fn function) run(in [2]uint64) (result uint64, panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	f := &frame{params: in, consts: fn.consts}
	for _, s := range fn.body {
		v := s.value.eval(f)
		if s.otherwise != nil {
			x, y := s.x.eval(f), s.y.eval(f)
			if kinds[s.x.kind()].compare(s.op, x, y) {
				v = s.otherwise.eval(f)
			}
		}
		f.locals = append(f.locals, v)
	}
	for i, s := range fn.body {
		result ^= kinds[s.value.kind()].convert(f.locals[i], kinds[7])
	}
	return result, false
}
