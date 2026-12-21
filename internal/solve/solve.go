// Package solve answers the question "can these formulas all be true at
// once?", and if so, with which values.
//
// It works by bit-blasting: each bit of each integer becomes one true/false
// unknown for the SAT solver, and each operation becomes a small circuit of
// logic gates, the same circuits a CPU uses. A 64-bit add becomes 64 full
// adders, a comparison becomes a subtraction whose borrow bit is the
// answer, and so on. Each gate is then written down as a few clauses (facts)
// for package sat.
//
// When the SAT solver finds values, they are read back as integers and
// checked against term.Eval before being returned, so a bug in the circuits
// can't produce a bogus counterexample unnoticed.
package solve

import (
	"fmt"

	"github.com/lordtatty/go-proof/internal/sat"
	"github.com/lordtatty/go-proof/internal/term"
)

// Check looks for values of the variables that make every assertion true.
// Each assertion must be a boolean term.
//
// If such values exist it returns them and true. If not, it returns false:
// the assertions contradict each other, for every possible value.
func Check(assertions ...*term.Term) (term.Env, bool) {
	b := newBlaster()
	for _, a := range assertions {
		if !a.Sort().IsBool() {
			panic(fmt.Sprintf("solve: assertion %v is %v, want bool", a, a.Sort()))
		}
		b.s.AddClause(b.blast(a)[0])
	}
	if b.s.Solve() != sat.Satisfiable {
		return nil, false
	}

	model := term.Env{}
	for name, bits := range b.vars {
		var v uint64
		for i, l := range bits {
			if b.litValue(l) {
				v |= 1 << i
			}
		}
		model[name] = v
	}
	for _, a := range assertions {
		if term.Eval(a, model) != 1 {
			panic(fmt.Sprintf("solve: internal error: model %v does not satisfy %v", model, a))
		}
	}
	return model, true
}

// blaster turns terms into circuits of SAT literals. Every term becomes a
// slice of literals, least significant bit first; a boolean is one literal.
type blaster struct {
	s     *sat.Solver
	high  sat.Lit                  // a literal fixed to true (a constant 1 bit); its Not() is a 0 bit
	terms map[*term.Term][]sat.Lit // circuits already built, so shared terms are built once
	vars  map[string][]sat.Lit     // the bits of each named variable
	sorts map[string]term.Sort
}

func newBlaster() *blaster {
	b := &blaster{
		s:     sat.New(),
		terms: map[*term.Term][]sat.Lit{},
		vars:  map[string][]sat.Lit{},
		sorts: map[string]term.Sort{},
	}
	b.high = b.s.NewVar().Pos()
	b.s.AddClause(b.high)
	return b
}

func (b *blaster) low() sat.Lit { return b.high.Not() }

func (b *blaster) litValue(l sat.Lit) bool { return b.s.Value(l.Var()) != l.IsNeg() }

// blast returns the circuit for t, building it the first time.
func (b *blaster) blast(t *term.Term) []sat.Lit {
	if bits, ok := b.terms[t]; ok {
		return bits
	}
	bits := b.build(t)
	b.terms[t] = bits
	return bits
}

func (b *blaster) build(t *term.Term) []sat.Lit {
	switch t.Kind() {
	case term.KindVar:
		return b.variable(t)
	case term.KindConst:
		return b.constant(t)
	}

	args := make([][]sat.Lit, len(t.Args()))
	for i, a := range t.Args() {
		args[i] = b.blast(a)
	}

	switch t.Kind() {
	case term.KindNot:
		return []sat.Lit{args[0][0].Not()}
	case term.KindAnd:
		return []sat.Lit{b.and(args[0][0], args[1][0])}
	case term.KindOr:
		return []sat.Lit{b.or(args[0][0], args[1][0])}
	case term.KindEq:
		return []sat.Lit{b.equal(args[0], args[1])}
	case term.KindIte:
		return b.ite(args[0][0], args[1], args[2])
	case term.KindAdd:
		sum, _ := b.add(args[0], args[1], b.low())
		return sum
	case term.KindSub:
		return b.sub(args[0], args[1])
	case term.KindNeg:
		return b.sub(b.zeros(len(args[0])), args[0])
	case term.KindMul:
		return b.mul(args[0], args[1])
	case term.KindUlt:
		return []sat.Lit{b.ult(args[0], args[1])}
	case term.KindSlt:
		return []sat.Lit{b.slt(args[0], args[1])}
	}
	panic(fmt.Sprintf("solve: unsupported term kind %v", t.Kind()))
}

func (b *blaster) variable(t *term.Term) []sat.Lit {
	if s, ok := b.sorts[t.Name()]; ok {
		if s != t.Sort() {
			panic(fmt.Sprintf("solve: variable %s used as both %v and %v", t.Name(), s, t.Sort()))
		}
		return b.vars[t.Name()]
	}
	n := max(t.Sort().Width(), 1) // a boolean is one bit
	bits := make([]sat.Lit, n)
	for i := range bits {
		bits[i] = b.s.NewVar().Pos()
	}
	b.vars[t.Name()] = bits
	b.sorts[t.Name()] = t.Sort()
	return bits
}

func (b *blaster) constant(t *term.Term) []sat.Lit {
	n := max(t.Sort().Width(), 1)
	bits := make([]sat.Lit, n)
	for i := range bits {
		if t.Value()&(1<<i) != 0 {
			bits[i] = b.high
		} else {
			bits[i] = b.low()
		}
	}
	return bits
}

func (b *blaster) zeros(n int) []sat.Lit {
	bits := make([]sat.Lit, n)
	for i := range bits {
		bits[i] = b.low()
	}
	return bits
}

// equal is true when every pair of bits matches.
func (b *blaster) equal(x, y []sat.Lit) sat.Lit {
	result := b.high
	for i := range x {
		result = b.and(result, b.xor(x[i], y[i]).Not())
	}
	return result
}

// ite picks x's bits when c is true and y's bits otherwise.
func (b *blaster) ite(c sat.Lit, x, y []sat.Lit) []sat.Lit {
	out := make([]sat.Lit, len(x))
	for i := range x {
		out[i] = b.mux(c, x[i], y[i])
	}
	return out
}

// add is a ripple-carry adder: one full adder per bit, each passing its
// carry to the next, exactly as written out by hand in school arithmetic.
func (b *blaster) add(x, y []sat.Lit, carry sat.Lit) (sum []sat.Lit, carryOut sat.Lit) {
	sum = make([]sat.Lit, len(x))
	for i := range x {
		half := b.xor(x[i], y[i])
		sum[i] = b.xor(half, carry)
		carry = b.or(b.and(x[i], y[i]), b.and(half, carry))
	}
	return sum, carry
}

// sub computes x - y as x + ^y + 1, the two's complement trick CPUs use.
func (b *blaster) sub(x, y []sat.Lit) []sat.Lit {
	diff, _ := b.add(x, invert(y), b.high)
	return diff
}

// ult is x < y for unsigned values. Computing x + ^y + 1 carries out of the
// top bit exactly when x >= y, so "less than" is "no carry".
func (b *blaster) ult(x, y []sat.Lit) sat.Lit {
	_, carry := b.add(x, invert(y), b.high)
	return carry.Not()
}

// slt is x < y for signed values. Flipping the sign bit of both maps signed
// order onto unsigned order (-128..127 becomes 0..255), so ult does the rest.
func (b *blaster) slt(x, y []sat.Lit) sat.Lit {
	top := len(x) - 1
	xs := append([]sat.Lit(nil), x...)
	ys := append([]sat.Lit(nil), y...)
	xs[top], ys[top] = xs[top].Not(), ys[top].Not()
	return b.ult(xs, ys)
}

// mul is long multiplication in binary: for each bit of y that is set, add
// x shifted left by that bit's position. Bits past the width are dropped,
// which is exactly Go's wrapping multiply.
func (b *blaster) mul(x, y []sat.Lit) []sat.Lit {
	n := len(x)
	acc := b.zeros(n)
	for i := 0; i < n; i++ {
		partial := b.zeros(n)
		for j := i; j < n; j++ {
			partial[j] = b.and(x[j-i], y[i])
		}
		acc, _ = b.add(acc, partial, b.low())
	}
	return acc
}

func invert(x []sat.Lit) []sat.Lit {
	out := make([]sat.Lit, len(x))
	for i, l := range x {
		out[i] = l.Not()
	}
	return out
}

// The gates below each create one new SAT variable for their output and
// add clauses that tie it to the inputs. Each first checks for constant or
// repeated inputs, where the answer is known without a new variable; that
// keeps circuits for things like "x < 0" small.

// and returns a literal that is true exactly when x and y are both true.
func (b *blaster) and(x, y sat.Lit) sat.Lit {
	switch {
	case x == b.low() || y == b.low() || x == y.Not():
		return b.low()
	case x == b.high:
		return y
	case y == b.high || x == y:
		return x
	}
	g := b.s.NewVar().Pos()
	b.s.AddClause(g.Not(), x)          // g implies x
	b.s.AddClause(g.Not(), y)          // g implies y
	b.s.AddClause(g, x.Not(), y.Not()) // x and y imply g
	return g
}

// or returns a literal that is true when x or y is true.
func (b *blaster) or(x, y sat.Lit) sat.Lit {
	return b.and(x.Not(), y.Not()).Not()
}

// xor returns a literal that is true when exactly one of x and y is true.
func (b *blaster) xor(x, y sat.Lit) sat.Lit {
	switch {
	case x == b.low():
		return y
	case x == b.high:
		return y.Not()
	case y == b.low():
		return x
	case y == b.high:
		return x.Not()
	case x == y:
		return b.low()
	case x == y.Not():
		return b.high
	}
	g := b.s.NewVar().Pos()
	b.s.AddClause(g.Not(), x, y)
	b.s.AddClause(g.Not(), x.Not(), y.Not())
	b.s.AddClause(g, x.Not(), y)
	b.s.AddClause(g, x, y.Not())
	return g
}

// mux returns a literal equal to x when c is true, and to y otherwise.
func (b *blaster) mux(c, x, y sat.Lit) sat.Lit {
	switch {
	case c == b.high || x == y:
		return x
	case c == b.low():
		return y
	}
	g := b.s.NewVar().Pos()
	b.s.AddClause(c.Not(), x.Not(), g)
	b.s.AddClause(c.Not(), x, g.Not())
	b.s.AddClause(c, y.Not(), g)
	b.s.AddClause(c, y, g.Not())
	return g
}
