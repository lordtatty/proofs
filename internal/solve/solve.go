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
	"errors"
	"fmt"
	"slices"
	"time"

	"github.com/lordtatty/proofs/internal/refute"
	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/term"
)

// ErrOutOfTime means that the deadline came before the answer.
var ErrOutOfTime = errors.New("out of time")

// ErrOutOfMemory means that finding the answer takes too much memory. It is an
// ErrOutOfTime too, as whatever can be done about that can be done about this.
var ErrOutOfMemory = fmt.Errorf("%w: too little memory", ErrOutOfTime)

// TooHardError says how much of the work each term took before giving up.
type TooHardError struct {
	Effort map[*term.Term]uint64
	Why    error // ErrOutOfTime or ErrOutOfMemory
}

func (e *TooHardError) Error() string { return e.Why.Error() }

func (e *TooHardError) Unwrap() error { return e.Why }

// Check looks for values of the variables that make every assertion true.
// Each assertion must be a boolean term.
//
// If such values exist it returns them and true. If not, it returns false:
// the assertions contradict each other, for every possible value. The error is
// a *TooHardError or nil. A zero deadline means there is none.
func Check(deadline time.Time, assertions ...*term.Term) (term.Env, bool, error) {
	return Simplest(deadline, nil, assertions...)
}

// These limit the work Simplest does after finding a first answer. It is
// usually a fraction of a second.
const (
	maxSimplifyConflicts = 4096
	maxSimplifying       = 5 * time.Second
)

// simplifyUntil returns when to settle for the answer there is, given that all
// the work must end by deadline. It leaves half of the time that is left for
// questions about the answer, as without them it can't be shown.
func simplifyUntil(deadline time.Time) time.Time {
	until := time.Now().Add(maxSimplifying)
	if deadline.IsZero() {
		return until
	}
	if soon := time.Now().Add(time.Until(deadline) / 2); soon.Before(until) {
		return soon
	}
	return until
}

// Simplest is Check, but picks values that also make each of prefer in turn
// true, if the assertions and the earlier ones allow it. It settles for any
// values where finding the best would take too long.
func Simplest(deadline time.Time, prefer []*term.Term, assertions ...*term.Term) (term.Env, bool, error) {
	b := newBlaster()
	b.s.Deadline = deadline
	for _, a := range assertions {
		if !a.Sort().IsBool() {
			panic(fmt.Sprintf("solve: assertion %v is %v, want bool", a, a.Sort()))
		}
		b.s.AddClause(b.blast(a)[0])
	}
	if b.s.Late() { // so the circuits may be incomplete
		return nil, false, b.tooHard()
	}
	switch b.s.Solve() {
	case sat.Unknown:
		return nil, false, b.tooHard()
	case sat.Unsatisfiable:
		if !b.isChecked() {
			return nil, false, b.tooHard()
		}
		return nil, false, nil
	}
	until := simplifyUntil(deadline)
	var lits []sat.Lit
	for _, p := range prefer {
		lits = append(lits, b.blast(p)[0])
	}
	b.s.Simplify(lits, maxSimplifyConflicts, until)

	return b.model(assertions), true, nil
}

// model returns the values that the solver found, once they are checked against
// the assertions.
func (b *blaster) model(assertions []*term.Term) term.Env {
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
	return model
}

// isChecked checks the solver's answer that nothing satisfies what it was given, with
// one of oneOf true if there are any. It reports false if there is no time left for that.
func (b *blaster) isChecked(oneOf ...sat.Lit) bool {
	given, learnt := b.s.Steps()
	if len(oneOf) > 0 {
		given = append(given, oneOf)
	}
	err := refute.FlawGiven(b.s.Hints(), b.s.Late, given, learnt)
	if err != nil && !errors.Is(err, refute.ErrLate) {
		panic(fmt.Sprintf("solve: internal error: the SAT solver's answer doesn't check: %v", err))
	}
	return err == nil
}

// maxQuickConflicts limits the work of one quick question, to a fraction of a second.
const maxQuickConflicts = 2000

// maxValueConflicts is that for Values, once it has found one. That there are only a
// few is worth more work.
const maxValueConflicts = 20_000

// quick is Check for a question that may as well go without an answer. It gives up
// soon, and then returns sat.Unknown. The values it returns include those that
// also use.
func quick(deadline time.Time, maxConflicts int, assertions []*term.Term, also ...*term.Term) (term.Env, sat.Result) {
	b := newBlaster()
	b.s.Deadline = deadline
	for _, a := range assertions {
		b.s.AddClause(b.blast(a)[0])
	}
	for _, x := range also {
		b.blast(x)
	}
	if b.s.Late() {
		return nil, sat.Unknown
	}
	switch answer := b.s.SolveWithin(maxConflicts); {
	case answer == sat.Satisfiable:
		return b.model(assertions), answer
	case answer == sat.Unsatisfiable && b.isChecked():
		return nil, answer
	}
	return nil, sat.Unknown
}

// IsImpossible reports whether the assertions contradict each other, for every
// possible value. It gives up soon, and then reports false.
func IsImpossible(deadline time.Time, assertions ...*term.Term) bool {
	_, answer := quick(deadline, maxQuickConflicts, assertions)
	return answer == sat.Unsatisfiable
}

// Values returns all that x can be if the assertions hold, if there are no more
// than most of them. Otherwise, or if that is hard to tell, it reports false.
func Values(deadline time.Time, most int, x *term.Term, assertions ...*term.Term) ([]uint64, bool) {
	var values []uint64
	maxConflicts := maxQuickConflicts
	asked := slices.Clone(assertions)
	for {
		model, answer := quick(deadline, maxConflicts, asked, x)
		if answer != sat.Satisfiable || len(values) == most {
			return values, answer == sat.Unsatisfiable
		}
		maxConflicts = maxValueConflicts
		value := term.Eval(x, model)
		values = append(values, value)
		asked = append(asked, term.Not(term.Eq(x, term.Const(x.Sort(), value))))
	}
}

// blaster turns terms into circuits of SAT literals. Every term becomes a
// slice of literals, least significant bit first; a boolean is one literal.
type blaster struct {
	s     *sat.Solver
	high  sat.Lit                  // a literal fixed to true (a constant 1 bit); its Not() is a 0 bit
	terms map[*term.Term][]sat.Lit // circuits already built, so shared terms are built once
	vars  map[string][]sat.Lit     // the bits of each named variable
	sorts map[string]term.Sort
	gates map[gate]sat.Lit    // the output of each gate already built, so equal gates are built once
	divs  map[string]division // likewise for divisions, by their inputs

	// made is the gate that each of the solver's variables is the output of, if any, so that
	// gates on it can be simpler. It is only noted for those that share a round of Questions.
	// Simplest does better without at finding readable examples.
	made  []gate
	notes bool
	fixed map[sat.Lit]bool // the literals that assert noted as true

	building *term.Term   // the term whose circuit is being built
	builtFor []*term.Term // what each of the solver's variables is part of, in order
}

type division struct{ q, r []sat.Lit }

// gate is a logic gate and its inputs. Unused inputs are 0.
type gate struct {
	op      string
	x, y, z sat.Lit
}

// has reports whether l, or its opposite if isOpposite, is an input of g.
func (g gate) has(l sat.Lit, isOpposite bool) bool {
	if isOpposite {
		l = l.Not()
	}
	return l == g.x || l == g.y || l == g.z
}

func newBlaster() *blaster {
	b := &blaster{
		s:     sat.New(),
		terms: map[*term.Term][]sat.Lit{},
		vars:  map[string][]sat.Lit{},
		sorts: map[string]term.Sort{},
		gates: map[gate]sat.Lit{},
		fixed: map[sat.Lit]bool{},
		divs:  map[string]division{},
	}
	b.high = b.newVar()
	b.s.AddClause(b.high)
	return b
}

// newVar returns a new unknown bit for the term being built.
func (b *blaster) newVar() sat.Lit {
	b.builtFor = append(b.builtFor, b.building)
	b.made = append(b.made, gate{})
	return b.s.NewVar().Pos()
}

// tooHard is the error for when the solver is late. Making a circuit's bit
// counts as one step of work, and so does each conflict that involves it.
func (b *blaster) tooHard() error {
	effort := map[*term.Term]uint64{}
	for v, t := range b.builtFor {
		effort[t] += 1 + b.s.Effort(sat.Var(v))
	}
	why := ErrOutOfTime
	if b.s.IsFull() {
		why = ErrOutOfMemory
	}
	return &TooHardError{Effort: effort, Why: why}
}

func (b *blaster) low() sat.Lit { return b.high.Not() }

// assert makes l true from now on. It then notes that, and which inputs of the gates behind
// l have to be true, so that gates built later are simpler. An assertion that a number is
// small, say, leaves no circuits to build for its high bits.
func (b *blaster) assert(l sat.Lit) {
	b.s.AddClause(l)
	for todo := []sat.Lit{l}; len(todo) > 0; {
		l, todo = todo[len(todo)-1], todo[:len(todo)-1]
		if b.fixed[l] {
			continue
		}
		b.fixed[l] = true
		if made := b.made[l.Var()]; made.op == "and" && !l.IsNeg() {
			todo = append(todo, made.x, made.y)
		}
	}
}

// simplest returns the constant that l has to equal, if assert noted one, or else l.
func (b *blaster) simplest(l sat.Lit) sat.Lit {
	switch {
	case b.fixed[l]:
		return b.high
	case b.fixed[l.Not()]:
		return b.low()
	}
	return l
}

func (b *blaster) litValue(l sat.Lit) bool { return b.s.Value(l.Var()) != l.IsNeg() }

// blast returns the circuit for t, building it the first time. After the
// deadline it returns unknown bits instead.
func (b *blaster) blast(t *term.Term) []sat.Lit {
	if bits, ok := b.terms[t]; ok {
		return bits
	}
	if b.s.Late() {
		return b.unknown(max(1, t.Sort().Width()))
	}
	outer := b.building
	b.building = t
	bits := b.build(t)
	b.building = outer
	b.terms[t] = bits
	return bits
}

func (b *blaster) build(t *term.Term) []sat.Lit {
	switch t.Kind() {
	case term.KindVar:
		return b.variable(t)
	case term.KindConst:
		return b.constant(t)
	case term.KindEq, term.KindUlt, term.KindSlt:
		x, y := t.Args()[0], t.Args()[1]
		if isWorthSplitting(x, y) {
			return []sat.Lit{b.compared(t.Kind(), x, y, map[[2]*term.Term]sat.Lit{})}
		}
	}

	args := make([][]sat.Lit, len(t.Args()))
	for i, a := range t.Args() {
		args[i] = b.blast(a)
	}

	k := t.Kind()
	if int(k) >= len(circuits) || circuits[k] == nil {
		panic(fmt.Sprintf("solve: unsupported term kind %v", k))
	}
	return circuits[k](b, t, args)
}

// circuits builds each kind of term but variables and constants, from the
// bits of its arguments.
var circuits = [...]func(b *blaster, t *term.Term, args [][]sat.Lit) []sat.Lit{
	term.KindNot: func(_ *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit { return []sat.Lit{args[0][0].Not()} },
	term.KindAnd: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return []sat.Lit{b.and(args[0][0], args[1][0])}
	},
	term.KindOr: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return []sat.Lit{b.or(args[0][0], args[1][0])}
	},
	term.KindEq: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return []sat.Lit{b.equal(args[0], args[1])}
	},
	term.KindIte: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit { return b.ite(args[0][0], args[1], args[2]) },
	term.KindAdd: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.add(args[0], args[1], b.low())
	},
	term.KindSub: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit { return b.sub(args[0], args[1]) },
	term.KindNeg: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.sub(b.zeros(len(args[0])), args[0])
	},
	term.KindMul: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit { return b.mul(args[0], args[1]) },
	term.KindUlt: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return []sat.Lit{b.ult(args[0], args[1])}
	},
	term.KindSlt: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return []sat.Lit{b.slt(args[0], args[1])}
	},
	term.KindUdiv: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		q, _ := b.udivrem(args[0], args[1])
		return q
	},
	term.KindUrem: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		_, r := b.udivrem(args[0], args[1])
		return r
	},
	term.KindSdiv: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		q, _ := b.sdivrem(args[0], args[1])
		return q
	},
	term.KindSrem: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		_, r := b.sdivrem(args[0], args[1])
		return r
	},
	term.KindBvAnd: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.bitwise(args[0], args[1], b.and)
	},
	term.KindBvOr: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.bitwise(args[0], args[1], b.or)
	},
	term.KindBvXor: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.bitwise(args[0], args[1], b.xor)
	},
	term.KindBvNot: func(_ *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit { return invert(args[0]) },
	term.KindShl: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.shift(args[0], args[1], true, b.low())
	},
	term.KindLshr: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.shift(args[0], args[1], false, b.low())
	},
	term.KindAshr: func(b *blaster, _ *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.shift(args[0], args[1], false, args[0][len(args[0])-1])
	},
	term.KindZeroExt: func(b *blaster, t *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.extend(args[0], t.Sort().Width(), b.low())
	},
	term.KindSignExt: func(b *blaster, t *term.Term, args [][]sat.Lit) []sat.Lit {
		return b.extend(args[0], t.Sort().Width(), args[0][len(args[0])-1])
	},
	term.KindTrunc: func(_ *blaster, t *term.Term, args [][]sat.Lit) []sat.Lit { return args[0][:t.Sort().Width()] },
}

// These limit how many comparisons one is split into. Between plain values, such as
// the elements of a list being sorted, most are likely to have been made already.
const (
	maxComparisons      = 32
	maxPlainComparisons = 256
)

// isWorthSplitting reports whether to compare x and y one choice at a time.
func isWorthSplitting(x, y *term.Term) bool {
	ofX, ofY := choices(x), choices(y)
	pairs := len(ofX) * len(ofY)
	if pairs > maxComparisons && pairs <= maxPlainComparisons {
		return areAllPlain(ofX) && areAllPlain(ofY)
	}
	return pairs <= maxComparisons
}

func areAllPlain(ts map[*term.Term]bool) bool {
	for t := range ts {
		for t.Kind() == term.KindZeroExt || t.Kind() == term.KindSignExt {
			t = t.Args()[0]
		}
		if t.Kind() != term.KindVar && t.Kind() != term.KindConst {
			return false
		}
	}
	return true
}

// choices returns the values t may take: itself, or if it is an ite, those
// of its branches.
func choices(t *term.Term) map[*term.Term]bool {
	found, seen := map[*term.Term]bool{}, map[*term.Term]bool{}
	var visit func(t *term.Term)
	visit = func(t *term.Term) {
		if seen[t] {
			return
		}
		seen[t] = true
		if t.Kind() != term.KindIte {
			found[t] = true
			return
		}
		visit(t.Args()[1])
		visit(t.Args()[2])
	}
	visit(t)
	return found
}

// compared compares x and y by comparing each value x may take with each
// that y may. Those the code has compared itself are then the same gates,
// rather than something for the solver to work out.
func (b *blaster) compared(k term.Kind, x, y *term.Term, done map[[2]*term.Term]sat.Lit) sat.Lit {
	key := [2]*term.Term{x, y}
	if l, ok := done[key]; ok {
		return l
	}
	if b.s.Late() {
		return b.unknown(1)[0]
	}
	var l sat.Lit
	switch {
	case x.Kind() == term.KindIte:
		c := b.blast(x.Args()[0])[0]
		l = b.mux(c, b.compared(k, x.Args()[1], y, done), b.compared(k, x.Args()[2], y, done))
	case y.Kind() == term.KindIte:
		c := b.blast(y.Args()[0])[0]
		l = b.mux(c, b.compared(k, x, y.Args()[1], done), b.compared(k, x, y.Args()[2], done))
	case k == term.KindEq:
		l = b.equal(b.blast(x), b.blast(y))
	case k == term.KindUlt:
		l = b.ult(b.blast(x), b.blast(y))
	default:
		l = b.slt(b.blast(x), b.blast(y))
	}
	done[key] = l
	return l
}

func (b *blaster) variable(t *term.Term) []sat.Lit {
	if s, ok := b.sorts[t.Name()]; ok {
		if s != t.Sort() {
			panic(fmt.Sprintf("solve: variable %s used as both %v and %v", t.Name(), s, t.Sort()))
		}
		return b.vars[t.Name()]
	}
	bits := b.unknown(max(t.Sort().Width(), 1)) // a boolean is one bit
	b.vars[t.Name()] = bits
	b.sorts[t.Name()] = t.Sort()
	return bits
}

// unknown returns n new bits, for the solver to pick values for.
func (b *blaster) unknown(n int) []sat.Lit {
	bits := make([]sat.Lit, n)
	for i := range bits {
		bits[i] = b.newVar()
	}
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
func (b *blaster) add(x, y []sat.Lit, carry sat.Lit) []sat.Lit {
	sum := make([]sat.Lit, len(x))
	for i := range x {
		half := b.xor(x[i], y[i])
		sum[i] = b.xor(half, carry)
		carry = b.most(x[i], y[i], carry)
	}
	return sum
}

// sub computes x - y as x + ^y + 1, the two's complement trick CPUs use.
func (b *blaster) sub(x, y []sat.Lit) []sat.Lit {
	return b.add(x, invert(y), b.high)
}

// ult is x < y for unsigned values. Computing x + ^y + 1 carries out of the
// top bit exactly when x >= y, so "less than" is "no carry". The sum itself isn't
// needed.
func (b *blaster) ult(x, y []sat.Lit) sat.Lit {
	carry := b.high
	for i := range x {
		carry = b.most(x[i], y[i].Not(), carry)
	}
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
//
// The operands are put in a fixed order, so that x*y and y*x are the same
// circuit, with the one that has more known bits as y, to leave fewer adds.
func (b *blaster) mul(x, y []sat.Lit) []sat.Lit {
	if b.constants(x) > b.constants(y) || b.constants(x) == b.constants(y) && slices.Compare(x, y) > 0 {
		x, y = y, x
	}
	n := len(x)
	acc := b.zeros(n)
	for i := range n {
		partial := b.zeros(n)
		for j := i; j < n; j++ {
			partial[j] = b.and(x[j-i], y[i])
		}
		acc = b.add(acc, partial, b.low())
	}
	return acc
}

// constants counts the bits of x whose value is known.
func (b *blaster) constants(x []sat.Lit) int {
	n := 0
	for _, l := range x {
		if l == b.high || l == b.low() {
			n++
		}
	}
	return n
}

// udivrem says what the answers must satisfy, rather than working them out:
// the quotient and remainder are the only q and r with q*y + r == x and
// r < y. The sum is done at twice the width, where it can't overflow.
// Dividing by zero gives a quotient of all ones and a remainder of x,
// matching term.Eval.
func (b *blaster) udivrem(x, y []sat.Lit) (q, r []sat.Lit) {
	key := fmt.Sprint(x, y)
	if d, ok := b.divs[key]; ok {
		return d.q, d.r
	}
	n := len(x)
	q, r = b.unknown(n), b.unknown(n)
	b.divs[key] = division{q, r}

	wide := func(bits []sat.Lit) []sat.Lit { return b.extend(bits, 2*n, b.low()) }
	sum := b.add(b.mul(wide(q), wide(y)), wide(r), b.low())
	divided := b.and(b.equal(sum, wide(x)), b.ult(r, y))
	// These already follow, but are slow for the solver to work out.
	divided = b.and(divided, b.and(b.ult(x, q).Not(), b.ult(x, r).Not()))
	byZero := b.and(b.equal(q, invert(b.zeros(n))), b.equal(r, x))
	b.s.AddClause(b.mux(b.equal(y, b.zeros(n)), byZero, divided))
	return q, r
}

// sdivrem divides the magnitudes, then fixes the signs as Go does: the
// quotient is negative when exactly one operand is, and the remainder
// takes x's sign.
func (b *blaster) sdivrem(x, y []sat.Lit) (q, r []sat.Lit) {
	top := len(x) - 1
	xNeg, yNeg := x[top], y[top]
	absX := b.ite(xNeg, b.negate(x), x)
	absY := b.ite(yNeg, b.negate(y), y)
	uq, ur := b.udivrem(absX, absY)
	q = b.ite(b.xor(xNeg, yNeg), b.negate(uq), uq)
	r = b.ite(xNeg, b.negate(ur), ur)
	// This already follows, but is slow for the solver to work out.
	sum := b.add(b.mul(q, y), r, b.low())
	b.s.AddClause(b.equal(y, b.zeros(len(y))), b.equal(sum, x))
	return q, r
}

func (b *blaster) negate(x []sat.Lit) []sat.Lit { return b.sub(b.zeros(len(x)), x) }

func (b *blaster) bitwise(x, y []sat.Lit, gate func(sat.Lit, sat.Lit) sat.Lit) []sat.Lit {
	out := make([]sat.Lit, len(x))
	for i := range x {
		out[i] = gate(x[i], y[i])
	}
	return out
}

// shift is a barrel shifter: one stage per bit of the shift amount n,
// stage k shifting by 2^k when that bit is set. If n is at least the
// width, every bit is shifted out and the result is all fill bits.
func (b *blaster) shift(x, n []sat.Lit, left bool, fill sat.Lit) []sat.Lit {
	width := len(x)
	out := x
	tooFar := b.low()
	for k, bit := range n {
		dist := 1 << k
		if dist >= width {
			tooFar = b.or(tooFar, bit)
			continue
		}
		shifted := make([]sat.Lit, width)
		for i := range shifted {
			from := i + dist
			if left {
				from = i - dist
			}
			if from >= 0 && from < width {
				shifted[i] = out[from]
			} else {
				shifted[i] = fill
			}
		}
		out = b.ite(bit, shifted, out)
	}
	all := make([]sat.Lit, width)
	for i := range all {
		all[i] = fill
	}
	return b.ite(tooFar, all, out)
}

// extend widens x to width bits by repeating fill: zero, or the sign bit.
func (b *blaster) extend(x []sat.Lit, width int, fill sat.Lit) []sat.Lit {
	out := append([]sat.Lit(nil), x...)
	for len(out) < width {
		out = append(out, fill)
	}
	return out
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

// gate returns the output of a gate, and whether it was built before. If
// not, the caller must tie the output to the inputs.
func (b *blaster) gate(op string, x, y, z sat.Lit) (out sat.Lit, built bool) {
	g := gate{op, x, y, z}
	if out, built = b.gates[g]; !built {
		out = b.newVar()
		b.gates[g] = out
		if b.notes {
			b.made[out.Var()] = g
		}
	}
	return out, built
}

// and returns a literal that is true exactly when x and y are both true.
func (b *blaster) and(x, y sat.Lit) sat.Lit {
	x, y = b.simplest(x), b.simplest(y)
	switch {
	case x == b.low() || y == b.low() || x == y.Not():
		return b.low()
	case x == b.high:
		return y
	case y == b.high || x == y:
		return x
	}
	if out, ok := b.andWithin(x, y); ok {
		return out
	}
	if out, ok := b.andWithin(y, x); ok {
		return out
	}
	g, built := b.gate("and", min(x, y), max(x, y), 0)
	if built {
		return g
	}
	b.s.AddClause(g.Not(), x)          // g implies x
	b.s.AddClause(g.Not(), y)          // g implies y
	b.s.AddClause(g, x.Not(), y.Not()) // x and y imply g
	return g
}

// andWithin returns x and y where x is itself the output of an and gate, or the opposite
// of one, that has y or its opposite as an input.
//
// Rules like this keep numbers cheap that are small but may be negative, as lengths and
// positions are. Their top bits are all the same, and so what is worked out from each of
// those soon is too.
func (b *blaster) andWithin(x, y sat.Lit) (out sat.Lit, ok bool) {
	in := b.made[x.Var()]
	if in.op != "and" || y.Var() != in.x.Var() && y.Var() != in.y.Var() {
		return 0, false
	}
	same, other := in.x, in.y
	if y.Var() == other.Var() {
		same, other = other, same
	}
	switch {
	case !x.IsNeg() && y == same:
		return x, true
	case !x.IsNeg():
		return b.low(), true
	case y == same:
		return 0, false
	}
	return y, true
}

// or returns a literal that is true when x or y is true.
func (b *blaster) or(x, y sat.Lit) sat.Lit {
	return b.and(x.Not(), y.Not()).Not()
}

// xor returns a literal that is true when exactly one of x and y is true.
func (b *blaster) xor(x, y sat.Lit) sat.Lit {
	x, y = b.simplest(x), b.simplest(y)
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
	case x.IsNeg():
		return b.xor(x.Not(), y).Not()
	case y.IsNeg():
		return b.xor(x, y.Not()).Not()
	}
	for _, in := range []gate{{x: x, y: y}, {x: y, y: x}} {
		switch made := b.made[in.x.Var()]; {
		case made.op == "xor" && made.x == in.y:
			return made.y
		case made.op == "xor" && made.y == in.y:
			return made.x
		}
	}
	g, built := b.gate("xor", min(x, y), max(x, y), 0)
	if built {
		return g
	}
	b.s.AddClause(g.Not(), x, y)
	b.s.AddClause(g.Not(), x.Not(), y.Not())
	b.s.AddClause(g, x.Not(), y)
	b.s.AddClause(g, x, y.Not())
	return g
}

// most returns a literal that is true when at least two of x, y and z are, as the
// carry of a sum is.
func (b *blaster) most(x, y, z sat.Lit) sat.Lit {
	in := []sat.Lit{b.simplest(x), b.simplest(y), b.simplest(z)}
	slices.Sort(in) // which puts a literal next to its negation
	x, y, z = in[0], in[1], in[2]
	switch {
	case x == y || y == z:
		return y
	case x == y.Not():
		return z
	case y == z.Not():
		return x
	case x == b.high:
		return b.or(y, z)
	case x == b.low():
		return b.and(y, z)
	}
	for i, l := range in { // see andWithin
		if made := b.made[l.Var()]; made.op == "most" && made.has(in[(i+1)%3], l.IsNeg()) && made.has(in[(i+2)%3], l.IsNeg()) {
			return l
		}
	}
	g, built := b.gate("most", x, y, z)
	if built {
		return g
	}
	for _, two := range [][2]sat.Lit{{x, y}, {x, z}, {y, z}} {
		b.s.AddClause(g, two[0].Not(), two[1].Not()) // two that are true imply g
		b.s.AddClause(g.Not(), two[0], two[1])       // two that are false imply not g
	}
	return g
}

// mux returns a literal equal to x when c is true, and to y otherwise.
func (b *blaster) mux(c, x, y sat.Lit) sat.Lit {
	c, x, y = b.simplest(c), b.simplest(x), b.simplest(y)
	switch {
	case c == b.high || x == y:
		return x
	case c == b.low():
		return y
	case x == b.high:
		return b.or(c, y)
	case x == b.low():
		return b.and(c.Not(), y)
	case y == b.high:
		return b.or(c.Not(), x)
	case y == b.low():
		return b.and(c, x)
	case x == y.Not():
		return b.xor(c, y)
	}
	g, built := b.gate("mux", c, x, y)
	if built {
		return g
	}
	b.s.AddClause(c.Not(), x.Not(), g)
	b.s.AddClause(c.Not(), x, g.Not())
	b.s.AddClause(c, y.Not(), g)
	b.s.AddClause(c, y, g.Not())
	return g
}
