package solve

import (
	"slices"
	"time"

	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/term"
)

// Questions answers many questions about much the same terms, using what it worked out
// for the earlier ones. Its answers may only be relied on once Check says so.
type Questions struct {
	deadline time.Time
	rounds   []*round
}

// round is some questions that one solver answers. They all assert what always does, so the
// solver takes that as given, which makes much simpler circuits.
type round struct {
	b        *blaster
	always   []fact
	ruledOut []sat.Lit // what can't be true, by the answers that aren't checked yet
}

// NewQuestions returns a Questions that gives up at deadline, or never if that is zero.
func NewQuestions(deadline time.Time) *Questions { return &Questions{deadline: deadline} }

// CanHold reports whether any values of the variables make every assertion true. The
// error is a *TooHardError or nil. It is quickest if the first assertion is in every
// question.
func (q *Questions) CanHold(assertions ...*term.Term) (bool, error) {
	r := q.round(assertions)
	holds := r.b.high
	for _, a := range assertions {
		holds = r.b.and(holds, r.b.blast(a)[0])
	}
	if r.b.s.Late() { // so the circuits may be incomplete
		return false, r.b.tooHard()
	}
	switch r.b.s.SolveIf(holds) {
	case sat.Unknown:
		return false, r.b.tooHard()
	case sat.Unsatisfiable:
		r.ruledOut = append(r.ruledOut, holds)
		return false, nil
	}
	return true, nil
}

// round returns the round for a question: the last one, if the assertions include what it
// always asserts, or else a new one.
func (q *Questions) round(assertions []*term.Term) *round {
	asserted := map[fact]bool{}
	for _, f := range factsIn(assertions...) {
		asserted[f] = true
	}
	if len(q.rounds) > 0 {
		last := q.rounds[len(q.rounds)-1]
		if !slices.ContainsFunc(last.always, func(f fact) bool { return !asserted[f] }) {
			return last
		}
	}
	r := &round{b: newBlaster(), always: factsIn(assertions[:min(1, len(assertions))]...)}
	r.b.s.Deadline, r.b.notes = q.deadline, true
	for _, f := range r.always {
		l := r.b.blast(f.t)[0]
		if f.isFalse {
			l = l.Not()
		}
		r.b.assert(l)
	}
	q.rounds = append(q.rounds, r)
	return r
}

// fact says that t is true, or that it is false.
type fact struct {
	t       *term.Term
	isFalse bool
}

// factsIn splits assertions into facts that together say the same.
func factsIn(assertions ...*term.Term) []fact {
	var facts []fact
	seen := map[fact]bool{} // as terms share their parts
	var split func(f fact)
	split = func(f fact) {
		if seen[f] {
			return
		}
		seen[f] = true
		switch k := f.t.Kind(); {
		case k == term.KindNot:
			split(fact{f.t.Args()[0], !f.isFalse})
		case k == term.KindAnd && !f.isFalse, k == term.KindOr && f.isFalse:
			for _, part := range f.t.Args() {
				split(fact{part, f.isFalse})
			}
		default:
			facts = append(facts, f)
		}
	}
	for _, a := range assertions {
		split(fact{t: a})
	}
	return facts
}

// Check checks every answer since the last Check that assertions can't hold, all at once.
// The error is a *TooHardError if there was no time for it.
func (q *Questions) Check() error {
	if q == nil {
		return nil
	}
	for _, r := range q.rounds {
		if len(r.ruledOut) > 0 && !r.b.isChecked(r.ruledOut...) {
			return r.b.tooHard()
		}
		r.ruledOut = nil
	}
	return nil
}

// AreAny reports whether any questions were asked, so that another is quicker to ask here.
func (q *Questions) AreAny() bool { return q != nil && len(q.rounds) > 0 }
