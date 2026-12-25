// Package refute checks the solver's work when it says that clauses can't all
// be true, which is what a proof rests on. It shares no code with package sat
// but the literals, so that a bug in one can't hide in the other.
package refute

import (
	"cmp"
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/lordtatty/proofs/internal/sat"
)

// ErrLate means that there was no time to check a refutation.
var ErrLate = errors.New("refute: no time to finish")

// Flaw returns what is wrong with lemmas as a refutation of clauses, or nil if
// nothing is. A contradiction must follow from the clauses and lemmas by unit
// propagation, and so must each lemma it depends on, from the clauses and the
// lemmas before it. Lemmas nothing depends on aren't checked.
func Flaw(clauses, lemmas [][]sat.Lit) error {
	return FlawUnless(func() bool { return false }, clauses, lemmas)
}

// FlawUnless is Flaw, but returns ErrLate if late says to give up first.
func FlawUnless(late func() bool, clauses, lemmas [][]sat.Lit) error {
	return FlawGiven(nil, late, clauses, lemmas)
}

// FlawGiven is FlawUnless, but quicker if hints says what each lemma follows from, as
// sat.Solver.Hints does. It doesn't rely on that being right.
func FlawGiven(hints [][]int32, late func() bool, clauses, lemmas [][]sat.Lit) error {
	k := newKnown(late, clauses, lemmas)
	if k == nil {
		return ErrLate
	}
	if k.stuck {
		return nil
	}
	if !k.follows(nil, len(k.clauses)) {
		return fmt.Errorf("refute: the last step doesn't reach a contradiction")
	}
	for i, lemma := range slices.Backward(lemmas) {
		if late() {
			return ErrLate
		}
		id := len(clauses) + i
		if !k.needed[id] || i < len(hints) && k.followsFrom(hints[i], lemma, id) {
			continue
		}
		if !k.follows(lemma, id) {
			return fmt.Errorf("refute: lemma %d (%s) doesn't follow", i+1, text(lemma))
		}
	}
	return nil
}

func text(c []sat.Lit) string {
	var parts []string
	for _, l := range c {
		parts = append(parts, l.String())
	}
	return strings.Join(parts, " ")
}

// known is the clauses then the lemmas, and the values that unit propagation
// gives the clauses alone. Those values never change.
type known struct {
	clauses [][]sat.Lit // copies: each watches its first two literals
	given   int         // how many of clauses are the clauses; the rest are lemmas
	watches [][]watch   // the clauses watching each literal, by literal
	values  []int8      // per literal: 0 if unknown, 1 if true, -1 if false
	reason  []int       // per variable set by follows, the clause that set it, or -1
	needed  []bool      // per lemma, by clause id: a contradiction found depends on it
	stuck   bool        // propagation alone already contradicts the clauses

	// units are the lemmas with at most one literal that isn't false by the
	// values of the clauses alone: they start propagation.
	units []int
}

// watch is a clause that watches a literal, and another of its literals. If that is
// true then so is the clause, and there is no need to look at the rest of it.
type watch struct {
	id    int32
	other int32 // a sat.Lit, in half the room
}

// newKnown returns nil if late says to give up.
func newKnown(late func() bool, clauses, lemmas [][]sat.Lit) *known {
	k := &known{given: len(clauses)}
	all, size := append(slices.Clone(clauses), lemmas...), 0
	for _, c := range all {
		size += len(c)
	}
	lits := make([]sat.Lit, 0, size) // of all the clauses, as it is quicker to have them close together
	for _, c := range all {
		if late() {
			return nil
		}
		start := len(lits)
		lits = append(lits, c...)
		c = lits[start:]
		slices.Sort(c)
		c = slices.Compact(c)
		k.clauses = append(k.clauses, c)
		for _, l := range c {
			for int(l.Var()) >= len(k.reason) {
				k.values = append(k.values, 0, 0)
				k.reason = append(k.reason, -1)
				k.watches = append(k.watches, nil, nil)
			}
		}
	}
	k.needed = make([]bool, len(k.clauses))
	var units []int
	for id, c := range k.clauses[:k.given] {
		if len(c) < 2 {
			units = append(units, id)
			continue
		}
		k.watch(id)
	}
	set, conflict := k.propagate(nil, units, k.given)
	k.stuck = conflict != none
	for _, l := range set {
		k.reason[l.Var()] = -1 // so follows traces no further than these
	}
	for id := k.given; id < len(k.clauses); id++ {
		c := k.clauses[id]
		// Put the literals not false first, so that the watched ones are
		// false only if all are.
		slices.SortStableFunc(c, func(a, b sat.Lit) int { return cmp.Compare(k.falseness(a), k.falseness(b)) })
		if len(c) < 2 || k.value(c[1]) == -1 {
			k.units = append(k.units, id)
		}
		if len(c) >= 2 {
			k.watch(id)
		}
	}
	return k
}

func (k *known) watch(id int) {
	c := k.clauses[id]
	k.watches[c[0]] = append(k.watches[c[0]], watch{int32(id), int32(c[1])})
	k.watches[c[1]] = append(k.watches[c[1]], watch{int32(id), int32(c[0])})
}

// follows reports whether making every literal of c false leads, by unit
// propagation over the clauses with ids below limit, to a contradiction. If
// so, it marks the lemmas that contradiction depends on as needed.
func (k *known) follows(c []sat.Lit, limit int) bool {
	var assumed []sat.Lit
	for _, l := range c {
		assumed = append(assumed, l.Not())
	}
	before, _ := slices.BinarySearch(k.units, limit) // as they are in order
	set, conflict := k.propagate(assumed, k.units[:before], limit)
	return k.ended(set, conflict)
}

// followsFrom is follows, but looks only at the clauses that hints lists, once each and in
// that order. So it may miss that c follows.
func (k *known) followsFrom(hints []int32, c []sat.Lit, limit int) bool {
	var set []sat.Lit
	conflict := none
	for _, l := range c {
		if conflict == none && !k.makeTrue(l.Not(), -1, &set) {
			conflict = clash
		}
	}
	for _, hint := range hints {
		id := int(hint)
		if id < 0 {
			id = k.given - id - 1
		}
		if conflict != none || id >= limit {
			break
		}
		switch last, count := k.left(k.clauses[id]); count {
		case 0:
			conflict = id
		case 1:
			k.makeTrue(last, id, &set)
		}
	}
	return k.ended(set, conflict)
}

// left returns how many literals of c aren't false, though it stops at the second, and
// the last that it found.
func (k *known) left(c []sat.Lit) (last sat.Lit, count int) {
	for _, l := range c {
		if k.value(l) != -1 {
			last = l
			if count++; count == 2 {
				break
			}
		}
	}
	return last, count
}

// ended reports whether propagation found conflict, once it has undone what that made
// true, which is set. If so, it marks the lemmas that conflict depends on as needed.
func (k *known) ended(set []sat.Lit, conflict int) bool {
	if conflict >= 0 {
		k.markFrom(conflict)
	}
	for _, l := range set {
		k.values[l], k.values[l.Not()] = 0, 0
		k.reason[l.Var()] = -1
	}
	return conflict != none
}

// markFrom marks as needed the lemmas that made each literal of clause id
// false, and those that they depend on.
func (k *known) markFrom(id int) {
	todo := []int{id}
	for len(todo) > 0 {
		id := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if id >= k.given {
			k.needed[id] = true
		}
		for _, l := range k.clauses[id] {
			if r := k.reason[l.Var()]; r >= 0 {
				k.reason[l.Var()] = -2 // visited; follows resets it
				if r != id {
					todo = append(todo, r)
				}
			}
		}
	}
}

// falseness is 1 for a false literal and 0 for any other.
func (k *known) falseness(l sat.Lit) int {
	if k.value(l) == -1 {
		return 1
	}
	return 0
}

func (k *known) value(l sat.Lit) int8 { return k.values[l] }

// propagate makes each of assumed true, then the one literal left of each
// clause in units, then repeats unit propagation over the clauses with ids
// below limit, which must be no higher than in the last call unless clauses were
// added since. It returns the literals it made true and a clause with every
// literal false. That is none if there is no contradiction, or clash if an
// assumption contradicts what is known without a clause.
func (k *known) propagate(assumed []sat.Lit, units []int, limit int) (set []sat.Lit, conflict int) {
	for _, l := range assumed {
		if !k.makeTrue(l, -1, &set) {
			if r := k.reason[l.Var()]; r >= 0 {
				return set, r
			}
			return set, clash
		}
	}
	for _, id := range units {
		c := k.clauses[id]
		if len(c) == 0 || !k.makeTrue(c[0], id, &set) {
			return set, id
		}
	}
	for next := 0; next < len(set); next++ {
		falseLit := set[next].Not()
		ws := k.watches[falseLit]
		for i := 0; i < len(ws); i++ {
			id := int(ws[i].id)
			if id >= limit { // no later call has a higher limit, so it's not needed again
				ws[i] = ws[len(ws)-1]
				ws = ws[:len(ws)-1]
				i--
				continue
			}
			if k.value(sat.Lit(ws[i].other)) == 1 {
				continue
			}
			switch k.rewatch(id, falseLit) {
			case kept:
				ws[i].other = int32(k.clauses[id][0])
			case moved:
				ws[i] = ws[len(ws)-1]
				ws = ws[:len(ws)-1]
				i--
			case forcing:
				if !k.makeTrue(k.clauses[id][0], id, &set) {
					k.watches[falseLit] = ws
					return set, id
				}
			}
		}
		k.watches[falseLit] = ws
	}
	return set, none
}

// makeTrue makes l true for the reason given, adding it to set, and
// reports false if l is false already.
func (k *known) makeTrue(l sat.Lit, reason int, set *[]sat.Lit) bool {
	switch k.value(l) {
	case 1:
		return true
	case -1:
		return false
	}
	k.values[l], k.values[l.Not()] = 1, -1
	k.reason[l.Var()] = reason
	*set = append(*set, l)
	return true
}

// watchChange is what rewatch did.
type watchChange int

const (
	kept    watchChange = iota // the clause is true, so it keeps its watch
	moved                      // it watches another literal instead
	forcing                    // it has one literal left: its first
)

// rewatch handles falseLit, which clause id watches, becoming false.
func (k *known) rewatch(id int, falseLit sat.Lit) watchChange {
	c := k.clauses[id]
	if c[0] == falseLit {
		c[0], c[1] = c[1], c[0]
	}
	if k.value(c[0]) == 1 {
		return kept
	}
	for j := 2; j < len(c); j++ {
		if k.value(c[j]) != -1 {
			c[1], c[j] = c[j], c[1]
			k.watches[c[1]] = append(k.watches[c[1]], watch{int32(id), int32(c[0])})
			return moved
		}
	}
	return forcing
}

const (
	none  = -1
	clash = -2
)
