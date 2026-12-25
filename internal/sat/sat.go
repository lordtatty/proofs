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
	clauses clauses   // those with two or more literals, given and learnt, each after its step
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
	needed   []Lit // see solve

	seen  []bool // scratch space for analyze
	fixed []Var  // see isFixed
	from  []step // what the last clause that analyze returned follows from

	conflicts int // how many there have been

	unsat bool   // a conflict at level 0 was found; no further search needed
	model []bool // assignment from the last Satisfiable result

	given   clauses // every clause as added
	learnt  clauses // every clause learnt, in order
	hints   clauses // for each clause learnt, see Hints
	givens  int     // how many clauses given has
	learnts int     // and how many learnt has

	fixedBy []step // per variable: the clause learnt that says its value, if it depends on any
}

// step is the number of a clause that was given, or a negative one for a clause learnt:
// -1 is the first, then -2 and so on.
type step int32

const noStep step = math.MaxInt32

// maxHints limits the memory that hints take, to a quarter of a gigabyte. Clauses learnt
// after that have none.
const maxHints = 1 << 26

// learn records a clause learnt, and the steps that it follows from by unit propagation.
func (s *Solver) learn(c []Lit, from []step) step {
	s.learnt.add(c)
	s.learnts++
	if len(s.hints)+len(from) > maxHints {
		from = nil
	}
	s.hints = append(s.hints, int32(len(from)))
	for _, id := range from {
		s.hints = append(s.hints, int32(id))
	}
	return step(-s.learnts)
}

// Hints returns, for each clause learnt, what it follows from by unit propagation, in
// an order in which each step says one more value. The clauses given are 0, 1 and so on,
// and those learnt are -1, -2 and so on. There are none for a clause that it doesn't know
// that of.
func (s *Solver) Hints() [][]int32 {
	var all [][]int32
	for id := 0; id < len(s.hints); id += 1 + int(s.hints[id]) {
		all = append(all, s.hints.of(clauseID(id)))
	}
	return all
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
	s.fixedBy = append(s.fixedBy, noStep)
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
	s.givens++
	if s.unsat {
		return
	}
	s.backtrack(0)

	clause := make([]Lit, 0, len(lits))
	var fixed []Lit // those that are false because of what was learnt
	for _, l := range lits {
		if int(l) >= len(s.assign) || l < 0 {
			panic(fmt.Sprintf("sat: literal %v refers to unknown variable", l))
		}
		switch s.value(l) {
		case lTrue:
			return // already satisfied at level 0
		case lFalse: // can never help
			if s.fixedBy[l.Var()] != noStep {
				fixed = append(fixed, l)
			}
			continue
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

	s.store(clause, fixed)
}

// store stores the last clause given, without the literals known to be false. Those in
// fixed are false because of what was learnt.
func (s *Solver) store(clause, fixed []Lit) {
	switch len(clause) {
	case 0:
		s.unsat = true
	case 1:
		s.enqueue(clause[0], noReason)
		s.fix(clause[0], step(s.givens-1), fixed)
		if s.propagate() != noReason {
			s.unsat = true
		}
	default:
		s.attach(append(clause, fixed...), step(s.givens-1))
	}
}

// fix records why l is true whatever is decided: by says so, as others are all false. It
// needs no record if that follows from the clauses given alone.
func (s *Solver) fix(l Lit, by step, others []Lit) {
	var from []step
	for _, other := range others {
		if id := s.fixedBy[other.Var()]; other != l && id != noStep {
			from = append(from, id)
		}
	}
	if by < 0 || len(from) > 0 {
		s.fixedBy[l.Var()] = s.learn([]Lit{l}, append(from, by))
	}
}

// Solve searches for an assignment that satisfies every clause. It returns
// Unknown if it is Late first.
func (s *Solver) Solve() Result { return s.SolveWithin(math.MaxInt) }

// SolveWithin is Solve, but also returns Unknown once about maxConflicts guesses
// have turned out wrong. Unlike a deadline, that is after the same work each time.
func (s *Solver) SolveWithin(maxConflicts int) Result { return s.solve(maxConflicts, nil) }

// SolveIf is Solve, but only for assignments that make l true. After Unsatisfiable, the
// clauses given and learnt lead to l being false, and other questions can still be asked.
func (s *Solver) SolveIf(l Lit) Result { return s.solve(math.MaxInt, []Lit{l}) }

// solve is SolveWithin for assignments that make each of needed true.
func (s *Solver) solve(maxConflicts int, needed []Lit) Result {
	s.model = nil
	s.backtrack(0)
	s.needed, s.prefer, s.settled = needed, needed, 0
	defer func() { s.needed, s.prefer, s.settled = nil, nil, 0 }()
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
			s.backtrack(0)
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
				s.unsat = true
				return Unsatisfiable
			}
			learnt, btLevel := s.analyze(confl)
			by := s.learn(learnt, s.from)
			s.conflicts++
			s.backtrack(btLevel)
			if len(learnt) == 1 {
				s.enqueue(learnt[0], noReason)
				s.fixedBy[learnt[0].Var()] = by
			} else {
				id := s.attach(learnt, by)
				s.enqueue(learnt[0], id)
			}
			s.decayActivity()
			continue
		}

		if slices.ContainsFunc(s.needed, func(l Lit) bool { return s.value(l) == lFalse }) { // decided on first, so nothing but the clauses can make one false
			return Unsatisfiable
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

// attach stores a clause of two or more literals, which by is, and watches its first two.
func (s *Solver) attach(c []Lit, by step) clauseID {
	s.clauses = append(s.clauses, int32(by))
	id, isPair := s.clauses.add(c), len(c) == 2
	s.watches[c[0]] = append(s.watches[c[0]], watch{int32(c[1]), id, isPair})
	s.watches[c[1]] = append(s.watches[c[1]], watch{int32(c[0]), id, isPair})
	return id
}

// stepOf returns which step the clause id is.
func (s *Solver) stepOf(id clauseID) step { return step(s.clauses[id-1]) }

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
			if s.decisionLevel() == 0 {
				s.fixFrom(Lit(w.other), w.clause)
			}
		}
	}
	s.watches[falseLit] = ws[:kept]
	return noReason
}

// fixFrom is fix for a literal that the clause id says is true.
func (s *Solver) fixFrom(l Lit, id clauseID) {
	var others []Lit
	for _, other := range s.clauses.of(id) {
		others = append(others, Lit(other))
	}
	s.fix(l, s.stepOf(id), others)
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
// that level, so it can be watched. It leaves what the clause follows from in s.from.
func (s *Solver) analyze(confl clauseID) ([]Lit, int) {
	learnt := []Lit{0} // placeholder for the asserting literal
	pathCount := 0
	var p Lit
	havePivot := false
	idx := len(s.trail) - 1
	s.from, s.fixed = s.from[:0], s.fixed[:0]

	for {
		s.from = append(s.from, s.stepOf(confl))
		for _, l := range s.clauses.of(confl) {
			q := Lit(l)
			v := q.Var()
			if s.seen[v] || havePivot && q == p || s.isFixed(v) {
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
	for _, v := range s.fixed {
		s.seen[v] = false
		s.from = append(s.from, s.fixedBy[v])
	}
	slices.Reverse(s.from) // so that each says something given those before it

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

// isFixed reports whether v has its value whatever is decided. If that depends on a clause
// learnt, it adds v to s.fixed.
func (s *Solver) isFixed(v Var) bool {
	if s.level[v] > 0 {
		return false
	}
	if s.fixedBy[v] != noStep {
		s.seen[v] = true
		s.fixed = append(s.fixed, v)
	}
	return true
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
