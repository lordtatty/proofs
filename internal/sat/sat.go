// Package sat is a small CDCL (conflict-driven clause learning) SAT solver.
//
// It answers one question: given a set of clauses, each an OR of literals,
// is there an assignment of true/false to the variables that makes every
// clause true? If so, Solve returns Satisfiable and Value reads the
// assignment back. If not, Solve returns Unsatisfiable.
//
// The solver uses the standard techniques found in MiniSat-style solvers:
// two watched literals for unit propagation, first-UIP clause learning,
// VSIDS-style variable activity, phase saving and Luby restarts. It favours
// clarity over raw speed.
package sat

import (
	"fmt"
	"math"
	"slices"
	"time"

	"github.com/lordtatty/proofs/internal/heap"
)

// Var is a true/false unknown the solver picks a value for, such as
// "bit 3 of x". Variables are numbered 0, 1, 2, ... in the order NewVar
// returns them.
type Var int

// Lit (a literal) is a variable or its negation: x, or "not x".
// Clauses are built from literals.
//
// A literal packs both facts into one int: the variable number times two,
// plus one if it is negated. So variable 3 gives literals 6 (x3) and
// 7 (¬x3). In binary the lowest bit is the "negated" flag and the rest is
// the variable number.
//
// Why: every literal gets its own small, dense number, so the solver can
// use it directly as a slice index (for example the per-literal watch
// lists), and negating it is a single bit flip. This is the encoding
// MiniSat and most other SAT solvers use.
type Lit int

// Pos returns the literal that is true when v is true: v*2.
func (v Var) Pos() Lit { return Lit(2 * v) }

// Neg returns the literal that is true when v is false: v*2 + 1.
func (v Var) Neg() Lit { return Lit(2*v + 1) }

// Var returns the variable underlying l: l / 2, dropping the negated bit.
func (l Lit) Var() Var { return Var(l >> 1) }

// IsNeg reports whether l is the negation of its variable: its low bit is 1.
func (l Lit) IsNeg() bool { return l&1 == 1 }

// Not returns the negation of l by flipping its low bit: 6 ↔ 7.
func (l Lit) Not() Lit { return l ^ 1 }

func (l Lit) String() string {
	if l.IsNeg() {
		return fmt.Sprintf("¬x%d", l.Var())
	}
	return fmt.Sprintf("x%d", l.Var())
}

// Result is the outcome of Solve.
type Result int

const (
	// Unknown means that Solve ran out of time or memory.
	Unknown Result = iota
	// Satisfiable means an assignment exists; read it with Value.
	Satisfiable
	// Unsatisfiable means no assignment satisfies every clause.
	Unsatisfiable
)

func (r Result) String() string {
	switch r {
	case Satisfiable:
		return "SAT"
	case Unsatisfiable:
		return "UNSAT"
	default:
		return "UNKNOWN"
	}
}

// lbool values for variable assignments.
const (
	lUndef int8 = 0
	lTrue  int8 = 1
	lFalse int8 = -1
)

const noReason = -1

// Solver holds clauses and searches for a satisfying assignment.
// The zero value is not usable; call New.
type Solver struct {
	clauses [][]Lit // original and learnt clauses; index is the clause id
	watches [][]int // watches[l] lists clauses watching l; visited when l becomes false

	assign []int8 // per variable: lUndef, lTrue or lFalse
	level  []int  // decision level at which each variable was assigned
	reason []int  // clause that forced each variable, or noReason
	phase  []bool // last value each variable had, reused on the next decision

	trail    []Lit // assigned literals in assignment order
	trailLim []int // trail length at the start of each decision level
	qhead    int   // next trail position to propagate

	activity []float64
	effort   []uint64 // see Effort
	varInc   float64
	order    varHeap

	// Deadline is when to give up, or zero for never.
	Deadline time.Time
	late     bool // see Late
	full     bool // see IsFull

	prefer   []Lit // literals to decide on before any others, in order
	settled  int   // how many of prefer, from the first, are known to have a value
	settleds []int // settled at the start of each decision level

	seen []bool // scratch space for analyze

	unsat bool   // a conflict at level 0 was found; no further search needed
	model []bool // assignment from the last Satisfiable result

	given  [][]Lit // every clause as added
	learnt [][]Lit // every clause learnt, in order
}

// Steps returns the clauses as given and those learnt from them, in order.
// After Unsatisfiable, each learnt clause follows from those before it by unit
// propagation, and a contradiction from them all.
func (s *Solver) Steps() (given, learnt [][]Lit) { return s.given, s.learnt }

// New returns an empty solver.
func New() *Solver {
	s := &Solver{varInc: 1}
	s.order.activity = &s.activity
	return s
}

// NewVar adds a fresh variable and returns it.
func (s *Solver) NewVar() Var {
	v := Var(len(s.assign))
	s.assign = append(s.assign, lUndef)
	s.level = append(s.level, 0)
	s.reason = append(s.reason, noReason)
	s.phase = append(s.phase, false)
	s.activity = append(s.activity, 0)
	s.effort = append(s.effort, 0)
	s.seen = append(s.seen, false)
	s.watches = append(s.watches, nil, nil)
	s.order.insert(v)
	return v
}

// NumVars returns how many variables have been created.
func (s *Solver) NumVars() int { return len(s.assign) }

// AddClause adds the clause l1 ∨ l2 ∨ ... . An empty clause makes the
// problem unsatisfiable. Clauses can be added before or between calls to
// Solve. It panics if a literal refers to a variable that does not exist.
func (s *Solver) AddClause(lits ...Lit) {
	s.given = append(s.given, slices.Clone(lits))
	if s.unsat {
		return
	}
	s.backtrack(0)

	clause := make([]Lit, 0, len(lits))
	for _, l := range lits {
		if int(l.Var()) >= len(s.assign) || l < 0 {
			panic(fmt.Sprintf("sat: literal %v refers to unknown variable", l))
		}
		switch s.value(l) {
		case lTrue:
			return // already satisfied at level 0
		case lFalse:
			continue // can never help
		}
		dup, taut := false, false
		for _, m := range clause {
			if m == l {
				dup = true
			}
			if m == l.Not() {
				taut = true
			}
		}
		if taut {
			return
		}
		if !dup {
			clause = append(clause, l)
		}
	}

	switch len(clause) {
	case 0:
		s.unsat = true
	case 1:
		s.enqueue(clause[0], noReason)
		if s.propagate() != noReason {
			s.unsat = true
		}
	default:
		s.attach(clause)
	}
}

// Solve searches for an assignment that satisfies every clause. It returns
// Unknown if it is Late first.
func (s *Solver) Solve() Result { return s.SolveWithin(math.MaxInt) }

// SolveWithin is Solve, but also returns Unknown once about maxConflicts guesses
// have turned out wrong. Unlike a deadline, that is after the same work each time.
func (s *Solver) SolveWithin(maxConflicts int) Result {
	s.model = nil
	if s.unsat {
		return Unsatisfiable
	}
	if s.propagate() != noReason {
		s.unsat = true
		return Unsatisfiable
	}

	const restartUnit = 100
	for restarts := 0; ; restarts++ {
		budget := restartUnit * luby(restarts)
		switch r := s.search(budget); r {
		case Satisfiable:
			s.keepModel()
			return Satisfiable
		case Unsatisfiable:
			s.unsat = true
			return Unsatisfiable
		}
		s.backtrack(0) // restart
		maxConflicts -= budget
		if maxConflicts <= 0 || s.Late() {
			return Unknown
		}
	}
}

// simplifySteps is how many parts Simplify takes its preferences in.
const simplifySteps = 32

// Simplify swaps the assignment found by the last Solve for one where each
// of prefer in turn is true, if that is possible given the earlier ones. It
// takes them a part at a time. It leaves a part as it is if that takes more than
// half of what is left of maxConflicts, and all the rest once until has passed.
func (s *Solver) Simplify(prefer []Lit, maxConflicts int, until time.Time) {
	if s.model == nil {
		panic("sat: Simplify called without a satisfying assignment")
	}
	s.backtrack(0)
	if !s.completeModel() {
		return
	}
	wanted := slices.Clone(prefer)
	size := max(1, (len(prefer)+simplifySteps-1)/simplifySteps)
	for start := 0; start < len(prefer) && !Passed(until); start += size {
		end := min(start+size, len(prefer))
		// Deciding on the preferences first, in order, means one is only ever
		// false because the clauses and the earlier ones force it to be.
		s.prefer, s.settled = wanted[:end], 0
		learnt := len(s.learnt)
		if s.search(maxConflicts/2) == Satisfiable {
			s.keepModel()
		}
		maxConflicts -= len(s.learnt) - learnt // one for each conflict
		s.backtrack(0)
		for i, l := range wanted[start:end] { // so that later parts don't undo this one
			if s.model[l.Var()] == l.IsNeg() {
				wanted[start+i] = l.Not()
			}
		}
	}
	s.prefer, s.settled = nil, 0
}

// completeModel gives a value to the variables made since the last Solve, if the
// clauses added since then allow it without changing any of the others.
func (s *Solver) completeModel() bool {
	if len(s.model) == len(s.assign) {
		return true
	}
	for v := range Var(len(s.assign)) { // in order, as the output of a gate is made after its inputs
		if s.Value(v) {
			s.prefer = append(s.prefer, v.Pos())
		} else {
			s.prefer = append(s.prefer, v.Neg())
		}
	}
	found := s.search(1) == Satisfiable
	if found {
		s.keepModel()
	}
	s.backtrack(0)
	s.prefer, s.settled = nil, 0
	return found
}

func (s *Solver) keepModel() {
	s.model = make([]bool, len(s.assign))
	for v, a := range s.assign {
		s.model[v] = a == lTrue
	}
	s.backtrack(0)
}

// Value returns v's value in the assignment found by the last Solve.
// It panics if the last Solve did not return Satisfiable.
func (s *Solver) Value(v Var) bool {
	if s.model == nil {
		panic("sat: Value called without a satisfying assignment")
	}
	if int(v) >= len(s.model) {
		// Created after the last Solve; unconstrained by that model.
		return false
	}
	return s.model[v]
}

// search runs CDCL until it finds an answer or hits maxConflicts,
// or is Late, in which case it returns Unknown so the caller can restart.
func (s *Solver) search(maxConflicts int) Result {
	conflicts := 0
	for steps := 0; ; steps++ {
		if steps%64 == 0 && s.Late() {
			return Unknown
		}
		confl := s.propagate()
		if confl != noReason {
			conflicts++
			if s.decisionLevel() == 0 {
				return Unsatisfiable
			}
			learnt, btLevel := s.analyze(confl)
			s.learnt = append(s.learnt, slices.Clone(learnt))
			s.backtrack(btLevel)
			if len(learnt) == 1 {
				s.enqueue(learnt[0], noReason)
			} else {
				id := s.attach(learnt)
				s.enqueue(learnt[0], id)
			}
			s.decayActivity()
			continue
		}

		if conflicts >= maxConflicts {
			return Unknown
		}

		lit, ok := s.nextDecision()
		if !ok {
			return Satisfiable
		}
		s.trailLim = append(s.trailLim, len(s.trail))
		s.settleds = append(s.settleds, s.settled)
		s.enqueue(lit, noReason)
	}
}

// Late reports whether to give up, as the Deadline has passed or there is too
// little memory left. Once it has said so it always does, so that whatever was
// left unfinished because of it is never relied on.
func (s *Solver) Late() bool {
	if !s.late {
		s.full = heap.IsFull()
		s.late = s.full || Passed(s.Deadline)
	}
	return s.late
}

// IsFull reports whether s is Late for want of memory.
func (s *Solver) IsFull() bool { return s.full }

// Passed reports whether deadline has. A zero deadline never does.
func Passed(deadline time.Time) bool { return !deadline.IsZero() && time.Now().After(deadline) }

// attach stores a clause of two or more literals and watches its first two.
func (s *Solver) attach(c []Lit) int {
	id := len(s.clauses)
	s.clauses = append(s.clauses, c)
	s.watches[c[0]] = append(s.watches[c[0]], id)
	s.watches[c[1]] = append(s.watches[c[1]], id)
	return id
}

func (s *Solver) value(l Lit) int8 {
	a := s.assign[l.Var()]
	if l.IsNeg() {
		return -a
	}
	return a
}

func (s *Solver) decisionLevel() int { return len(s.trailLim) }

func (s *Solver) enqueue(l Lit, reason int) {
	v := l.Var()
	if l.IsNeg() {
		s.assign[v] = lFalse
	} else {
		s.assign[v] = lTrue
	}
	s.level[v] = s.decisionLevel()
	s.reason[v] = reason
	s.trail = append(s.trail, l)
}

// propagate performs unit propagation over the trail. It returns the id of
// a conflicting clause, or noReason if there is no conflict.
//
// Each clause watches two of its literals, kept at positions 0 and 1. A
// clause only needs attention when a watched literal becomes false: either
// another non-false literal takes over the watch, or the clause has become
// unit (forcing its other watch) or conflicting.
func (s *Solver) propagate() int {
	for s.qhead < len(s.trail) {
		p := s.trail[s.qhead]
		s.qhead++
		falseLit := p.Not()

		ws := s.watches[falseLit]
		kept := ws[:0]
		for i := range ws {
			id := ws[i]
			c := s.clauses[id]
			if c[0] == falseLit {
				c[0], c[1] = c[1], c[0]
			}
			// Now c[1] == falseLit.
			if s.value(c[0]) == lTrue {
				kept = append(kept, id)
				continue
			}
			moved := false
			for k := 2; k < len(c); k++ {
				if s.value(c[k]) != lFalse {
					c[1], c[k] = c[k], c[1]
					s.watches[c[1]] = append(s.watches[c[1]], id)
					moved = true
					break
				}
			}
			if moved {
				continue
			}
			kept = append(kept, id)
			if s.value(c[0]) == lFalse {
				kept = append(kept, ws[i+1:]...)
				s.watches[falseLit] = kept
				s.qhead = len(s.trail)
				return id
			}
			s.enqueue(c[0], id)
		}
		s.watches[falseLit] = kept
	}
	return noReason
}

// analyze derives a learnt clause from a conflict using the first unique
// implication point. learnt[0] is the literal that becomes true after
// backtracking to the returned level; learnt[1], if any, is a literal from
// that level, so it can be watched.
func (s *Solver) analyze(confl int) ([]Lit, int) {
	learnt := []Lit{0} // placeholder for the asserting literal
	pathCount := 0
	var p Lit
	havePivot := false
	idx := len(s.trail) - 1

	for {
		c := s.clauses[confl]
		start := 0
		if havePivot {
			start = 1 // c[0] is the pivot itself
		}
		for _, q := range c[start:] {
			v := q.Var()
			if s.seen[v] || s.level[v] == 0 {
				continue
			}
			s.seen[v] = true
			s.bumpActivity(v)
			if s.level[v] >= s.decisionLevel() {
				pathCount++
			} else {
				learnt = append(learnt, q)
			}
		}
		for !s.seen[s.trail[idx].Var()] {
			idx--
		}
		p = s.trail[idx]
		idx--
		havePivot = true
		s.seen[p.Var()] = false
		pathCount--
		if pathCount == 0 {
			break
		}
		confl = s.reason[p.Var()]
	}
	learnt[0] = p.Not()

	for _, l := range learnt[1:] {
		s.seen[l.Var()] = false
	}

	btLevel := 0
	if len(learnt) > 1 {
		maxI := 1
		for i := 2; i < len(learnt); i++ {
			if s.level[learnt[i].Var()] > s.level[learnt[maxI].Var()] {
				maxI = i
			}
		}
		learnt[1], learnt[maxI] = learnt[maxI], learnt[1]
		btLevel = s.level[learnt[1].Var()]
	}
	return learnt, btLevel
}

// backtrack undoes every assignment above level.
func (s *Solver) backtrack(level int) {
	if s.decisionLevel() <= level {
		return
	}
	lim := s.trailLim[level]
	for i := len(s.trail) - 1; i >= lim; i-- {
		v := s.trail[i].Var()
		s.phase[v] = s.assign[v] == lTrue
		s.assign[v] = lUndef
		s.reason[v] = noReason
		s.order.insert(v)
	}
	s.trail = s.trail[:lim]
	s.trailLim = s.trailLim[:level]
	s.settled, s.settleds = s.settleds[level], s.settleds[:level]
	s.qhead = lim
}

// nextDecision returns a literal to try making true, or false if every
// variable has a value.
func (s *Solver) nextDecision() (Lit, bool) {
	for ; s.settled < len(s.prefer); s.settled++ { // not from the first each time, as there can be many thousands
		if l := s.prefer[s.settled]; s.value(l) == lUndef {
			return l, true
		}
	}
	for !s.order.empty() {
		v := s.order.removeMax()
		if s.assign[v] != lUndef {
			continue
		}
		if s.phase[v] {
			return v.Pos(), true
		}
		return v.Neg(), true
	}
	return 0, false
}

// Effort returns how many conflicts v has had a part in.
func (s *Solver) Effort(v Var) uint64 { return s.effort[v] }

func (s *Solver) bumpActivity(v Var) {
	s.effort[v]++
	s.activity[v] += s.varInc
	if s.activity[v] > 1e100 {
		for i := range s.activity {
			s.activity[i] *= 1e-100
		}
		s.varInc *= 1e-100
	}
	s.order.increased(v)
}

func (s *Solver) decayActivity() { s.varInc /= 0.95 }

// luby returns the i-th element (from 0) of the Luby sequence
// 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...
func luby(i int) int {
	size, seq := 1, 0
	for size < i+1 {
		seq++
		size = 2*size + 1
	}
	x := i
	for size-1 != x {
		size = (size - 1) >> 1
		seq--
		x %= size
	}
	return 1 << seq
}
