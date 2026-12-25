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

// clauses holds each clause as its length and then its literals, one after another
// in one slice. The solver spends most of its time reading them, which is several
// times quicker when they are close together.
type clauses []int32

// clauseID is where a clause starts in clauses.
type clauseID int32

const noReason clauseID = -1

func (cs *clauses) add(c []Lit) clauseID {
	id := clauseID(len(*cs))
	*cs = append(*cs, int32(len(c)))
	for _, l := range c {
		*cs = append(*cs, int32(l))
	}
	return id
}

// of returns the literals of the clause id. Changing them changes the clause.
func (cs clauses) of(id clauseID) []int32 {
	start := int(id) + 1
	return cs[start : start+int(cs[id])]
}

// watch is a clause that watches a literal. Most often other, another of its
// literals, is true, and then there is no need to look at the clause. If isPair, the
// clause has no more than those two.
type watch struct {
	other  int32
	clause clauseID
	isPair bool
}

// Solver holds clauses and searches for a satisfying assignment.
// The zero value is not usable; call New.
type Solver struct {
	clauses clauses   // those with two or more literals, given and learnt
	watches [][]watch // watches[l] lists clauses watching l; visited when l becomes false

	assign []int8     // per literal: lUndef, lTrue or lFalse
	level  []int32    // decision level at which each variable was assigned
	reason []clauseID // clause that forced each variable, or noReason
	phase  []bool     // last value each variable had, reused on the next decision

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

	conflicts int // how many there have been

	unsat bool   // a conflict at level 0 was found; no further search needed
	model []bool // assignment from the last Satisfiable result

	given  clauses // every clause as added
	learnt clauses // every clause learnt, in order
}

// Steps returns the clauses as given and those learnt from them, in order.
// After Unsatisfiable, each learnt clause follows from those before it by unit
// propagation, and a contradiction from them all.
func (s *Solver) Steps() (given, learnt [][]Lit) { return s.given.all(), s.learnt.all() }

func (cs clauses) all() [][]Lit {
	lits, all := make([]Lit, 0, len(cs)), [][]Lit(nil)
	for id := 0; id < len(cs); id += 1 + int(cs[id]) {
		start := len(lits)
		for _, l := range cs.of(clauseID(id)) {
			lits = append(lits, Lit(l))
		}
		all = append(all, lits[start:len(lits):len(lits)])
	}
	return all
}

// New returns an empty solver.
func New() *Solver {
	s := &Solver{varInc: 1}
	s.order.activity = &s.activity
	return s
}

// NewVar adds a fresh variable and returns it.
func (s *Solver) NewVar() Var {
	v := Var(s.NumVars())
	s.assign = append(s.assign, lUndef, lUndef)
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
func (s *Solver) NumVars() int { return len(s.level) }

// AddClause adds the clause l1 ∨ l2 ∨ ... . An empty clause makes the
// problem unsatisfiable. Clauses can be added before or between calls to
// Solve. It panics if a literal refers to a variable that does not exist.
func (s *Solver) AddClause(lits ...Lit) {
	s.given.add(lits)
	if s.unsat {
		return
	}
	s.backtrack(0)

	clause := make([]Lit, 0, len(lits))
	for _, l := range lits {
		if int(l) >= len(s.assign) || l < 0 {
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
		before := s.conflicts
		if s.search(maxConflicts/2) == Satisfiable {
			s.keepModel()
		}
		maxConflicts -= s.conflicts - before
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
	if len(s.model) == s.NumVars() {
		return true
	}
	for v := range Var(s.NumVars()) { // in order, as the output of a gate is made after its inputs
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
	s.model = make([]bool, s.NumVars())
	for v := range s.model {
		s.model[v] = s.value(Var(v).Pos()) == lTrue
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
			s.learnt.add(learnt)
			s.conflicts++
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
func (s *Solver) attach(c []Lit) clauseID {
	id, isPair := s.clauses.add(c), len(c) == 2
	s.watches[c[0]] = append(s.watches[c[0]], watch{int32(c[1]), id, isPair})
	s.watches[c[1]] = append(s.watches[c[1]], watch{int32(c[0]), id, isPair})
	return id
}

func (s *Solver) value(l Lit) int8 { return s.assign[l] }

func (s *Solver) decisionLevel() int { return len(s.trailLim) }

func (s *Solver) enqueue(l Lit, reason clauseID) {
	v := l.Var()
	s.assign[l], s.assign[l.Not()] = lTrue, lFalse
	s.level[v] = int32(s.decisionLevel())
	s.reason[v] = reason
	s.trail = append(s.trail, l)
}

// propagate performs unit propagation over the trail. It returns the id of
// a conflicting clause, or noReason if there is no conflict.
func (s *Solver) propagate() clauseID {
	for s.qhead < len(s.trail) {
		falseLit := s.trail[s.qhead].Not()
		s.qhead++
		if conflict := s.nowFalse(falseLit); conflict != noReason {
			s.qhead = len(s.trail)
			return conflict
		}
	}
	return noReason
}

// nowFalse visits the clauses that watch falseLit, which has become false.
//
// Each clause watches two of its literals, kept at positions 0 and 1. A
// clause only needs attention when a watched literal becomes false: either
// another non-false literal takes over the watch, or the clause has become
// unit (forcing its other watch) or conflicting.
func (s *Solver) nowFalse(falseLit Lit) clauseID {
	ws := s.watches[falseLit]
	kept := 0
	for i, w := range ws {
		if s.assign[w.other] == lTrue {
			ws[kept] = w
			kept++
			continue
		}
		if !w.isPair {
			var moved bool
			if w.other, moved = s.rewatch(w.clause, int32(falseLit)); moved {
				continue
			}
		}
		ws[kept] = w
		kept++
		switch s.assign[w.other] {
		case lFalse:
			kept += copy(ws[kept:], ws[i+1:])
			s.watches[falseLit] = ws[:kept]
			return w.clause
		case lUndef:
			s.enqueue(Lit(w.other), w.clause)
		}
	}
	s.watches[falseLit] = ws[:kept]
	return noReason
}

// rewatch finds another literal for the clause id to watch in place of falseLit, and
// reports whether there is one. It also returns the other one that it watches, which
// may be true already.
func (s *Solver) rewatch(id clauseID, falseLit int32) (other int32, moved bool) {
	c := s.clauses.of(id)
	if c[0] == falseLit {
		c[0], c[1] = c[1], c[0]
	}
	other = c[0]
	if s.assign[other] == lTrue {
		return other, false
	}
	for k := 2; k < len(c); k++ {
		if l := c[k]; s.assign[l] != lFalse {
			c[1], c[k] = l, falseLit
			s.watches[l] = append(s.watches[l], watch{other, id, false})
			return other, true
		}
	}
	return other, false
}

// analyze derives a learnt clause from a conflict using the first unique
// implication point. learnt[0] is the literal that becomes true after
// backtracking to the returned level; learnt[1], if any, is a literal from
// that level, so it can be watched.
func (s *Solver) analyze(confl clauseID) ([]Lit, int) {
	learnt := []Lit{0} // placeholder for the asserting literal
	pathCount := 0
	var p Lit
	havePivot := false
	idx := len(s.trail) - 1

	for {
		for _, l := range s.clauses.of(confl) {
			q := Lit(l)
			v := q.Var()
			if s.seen[v] || s.level[v] == 0 || havePivot && q == p {
				continue
			}
			s.seen[v] = true
			s.bumpActivity(v)
			if int(s.level[v]) >= s.decisionLevel() {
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
		btLevel = int(s.level[learnt[1].Var()])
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
		l := s.trail[i]
		v := l.Var()
		s.phase[v] = !l.IsNeg()
		s.assign[l], s.assign[l.Not()] = lUndef, lUndef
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
		if s.value(v.Pos()) != lUndef {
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
