package solve

import (
	"time"

	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/term"
)

// Questions answers many questions about much the same terms, using what it worked out
// for the earlier ones. Its answers may only be relied on once Check says so.
type Questions struct {
	b        *blaster
	ruledOut []sat.Lit // what can't be true, by the answers that aren't checked yet
	asked    bool      // whether there were any questions
}

// NewQuestions returns a Questions that gives up at deadline, or never if that is zero.
func NewQuestions(deadline time.Time) *Questions {
	b := newBlaster()
	b.s.Deadline = deadline
	return &Questions{b: b}
}

// CanHold reports whether any values of the variables make every assertion true. The
// error is a *TooHardError or nil.
func (q *Questions) CanHold(assertions ...*term.Term) (bool, error) {
	q.asked = true
	holds := q.b.high
	for _, a := range assertions {
		holds = q.b.and(holds, q.b.blast(a)[0])
	}
	if q.b.s.Late() { // so the circuits may be incomplete
		return false, q.b.tooHard()
	}
	switch q.b.s.SolveIf(holds) {
	case sat.Unknown:
		return false, q.b.tooHard()
	case sat.Unsatisfiable:
		q.ruledOut = append(q.ruledOut, holds)
		return false, nil
	}
	return true, nil
}

// Check checks every answer since the last Check that assertions can't hold, all at once.
// The error is a *TooHardError if there was no time for it.
func (q *Questions) Check() error {
	if q == nil {
		return nil
	}
	if len(q.ruledOut) > 0 && !q.b.isChecked(q.ruledOut...) {
		return q.b.tooHard()
	}
	q.ruledOut = nil
	return nil
}

// AreAny reports whether any questions were asked, so that another is quicker to ask here.
func (q *Questions) AreAny() bool { return q != nil && q.asked }
