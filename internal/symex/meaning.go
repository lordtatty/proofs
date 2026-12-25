package symex

import (
	"slices"

	"github.com/lordtatty/proofs/internal/term"
)

// Meaning is what unknowns stand for: numbers worked out from others in a way
// that is easier to describe than to carry out. Whatever those others are, there
// are values for the unknowns that fit.
type Meaning struct {
	Of    []*term.Term // the unknowns
	Range *term.Term   // which values they can have, whatever the others are
	Is    *term.Term   // the rest of what they mean
}

// Meanings is all of those that formulas use. An earlier one can't use the
// unknowns of a later one.
type Meanings []Meaning

// Ranges returns the ranges of all of ms.
func (ms Meanings) Ranges() *term.Term {
	ranges := term.True()
	for _, m := range ms {
		ranges = term.And(ranges, m.Range)
	}
	return ranges
}

// For returns those that say anything about conds. The rest can be left out: they
// can always be met, so they rule nothing out.
func (ms Meanings) For(conds ...*term.Term) *term.Term {
	means, seen := term.True(), map[*term.Term]bool{}
	names := map[string]bool{}
	var find func(t *term.Term)
	find = func(t *term.Term) {
		if seen[t] {
			return
		}
		seen[t] = true
		if t.Kind() == term.KindVar {
			names[t.Name()] = true
		}
		for _, arg := range t.Args() {
			find(arg)
		}
	}
	for _, cond := range conds {
		find(cond)
	}
	for _, m := range slices.Backward(ms) {
		if slices.ContainsFunc(m.Of, func(v *term.Term) bool { return names[v.Name()] }) {
			means = all(means, m.Range, m.Is)
			find(m.Is)
		}
	}
	return means
}
