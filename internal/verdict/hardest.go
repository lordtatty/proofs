package verdict

import (
	"errors"
	"time"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
)

// Hardest returns the call that made a proof run out of time with err: one in
// the module to the function that took more than half of the work, or nil if
// none did. tr is the property's translation, if there was time for it. It
// returns nil too if there is too much to go through by deadline.
func Hardest(tr *symex.Translation, err error, deadline time.Time) *symex.Call {
	var slow *symex.TooSlowError
	var hard *solve.TooHardError
	switch {
	case errors.As(err, &slow):
		return hardest(slow.Calls, slow.Took.Seconds(), func(c *symex.Call) float64 { return c.Took.Seconds() })
	case errors.As(err, &hard) && tr != nil:
		by, work, total := tr.MadeBy(deadline), map[*symex.Call]float64{}, 0.0
		for t, effort := range hard.Effort {
			total += float64(effort)
			for c := by[t]; c != nil; c = c.Within {
				work[c] += float64(effort)
			}
		}
		return hardest(tr.Calls, total, func(c *symex.Call) float64 { return work[c] })
	}
	return nil
}

// hardest is Hardest, given how much work each call took of the total.
func hardest(calls []*symex.Call, total float64, took func(*symex.Call) float64) *symex.Call {
	root := moduleRoot()
	work := map[string]float64{}     // by function
	most := map[string]*symex.Call{} // the call to it that took most
	var names []string
	for _, c := range calls {
		if !isBeneath(root, c.Pos.Filename) || isRepeated(c) {
			continue
		}
		if most[c.Name] == nil {
			names = append(names, c.Name)
		}
		if most[c.Name] == nil || took(c) > took(most[c.Name]) {
			most[c.Name] = c
		}
		work[c.Name] += took(c)
	}
	var found *symex.Call
	for _, name := range names {
		// A function that calls the hard one takes as much or more.
		if work[name] > total/2 && (found == nil || work[name] <= work[found.Name]) {
			found = most[name]
		}
	}
	return found
}

// isRepeated reports whether c is part of another call to the same function.
func isRepeated(c *symex.Call) bool {
	for outer := c.Within; outer != nil; outer = outer.Within {
		if outer.Name == c.Name {
			return true
		}
	}
	return false
}
