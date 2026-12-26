package verdict

import (
	"errors"
	"fmt"
	"reflect"
	"time"

	"github.com/lordtatty/proofs/internal/heap"
	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
)

// Translator turns a property into formulas.
type Translator func(symex.Options) (*symex.Translation, error)

// Limits says how hard to try to prove a property.
type Limits struct {
	Translation symex.Options // but for Deadline, which Timeout decides

	Timeout        time.Duration
	ShorterFor     time.Duration // how long to try shorter lengths for after giving up
	RecheckAtLeast time.Duration
	RecheckAtMost  time.Duration
	RecheckAll     bool // however long it takes, until the timeout
	SkipRecheck    bool

	isRetry bool // with a shorter length, after giving up
}

// Within returns the verdict on prop, which translate translates, within limits. If
// time or memory runs out, it tries shorter inputs, to say how long an input it can
// prove. Once prop is proved, it runs it too, to recheck the proof and to show
// Go's coverage what the proof reaches.
func Within(limits Limits, prop reflect.Value, translate Translator) (Verdict, error) {
	v, gaveUp, err := limits.attempt(prop, translate)
	if gaveUp && takesLength(prop.Type(), limits.Translation.Package, true) {
		return limits.shorter(prop, translate, v)
	}
	return v, err
}

// options returns how to translate a property when starting now.
func (l Limits) options() symex.Options {
	opts := l.Translation
	opts.Deadline = time.Now().Add(l.Timeout)
	return opts
}

// attempt returns the verdict on prop within l, and whether it is
// that time or memory ran out.
func (l Limits) attempt(prop reflect.Value, translate Translator) (v Verdict, gaveUp bool, err error) {
	start := time.Now()
	opts := l.options()
	tr, err := translate(opts)
	if errors.Is(err, solve.ErrOutOfTime) {
		return l.gaveUp(nil, err), true, nil
	}
	if err != nil {
		return Verdict{}, false, err
	}
	v, err = Of(prop, tr, opts.Deadline)
	if errors.Is(err, solve.ErrOutOfTime) {
		return l.gaveUp(tr, err), true, nil
	}
	if err == nil && tr.Logs {
		defer hush()()
	}
	if err == nil && v.Outcome == Proved && !l.SkipRecheck {
		v = rechecked(prop, tr, l.recheckDeadline(time.Since(start), opts.Deadline), v)
	}
	if err == nil && v.Outcome == Proved && l.Translation.Arrivals {
		v, err = shownToCoverage(prop, tr, opts.Deadline, v)
	}
	return v, false, err
}

// shorter returns gaveUp, the verdict on prop when time or memory ran out, after adding
// the longest length it can prove in a little more time. If a short input breaks
// prop, or no input is any longer, the verdict is that instead.
func (l Limits) shorter(prop reflect.Value, translate Translator, gaveUp Verdict) (Verdict, error) {
	limit, option := &l.Translation.MaxLength, "MaxLength"
	if l.Translation.MaxTextLength > 0 && !takesLength(prop.Type(), l.Translation.Package, false) {
		limit, option = &l.Translation.MaxTextLength, "MaxTextLength"
	}
	longest, proved := *limit, 0
	if longest <= 0 {
		longest = symex.DefaultMaxLength
	}
	last, of := longest-1, fmt.Sprintf(" of %d", longest)
	if l.Translation.MaxLength <= 0 && limit == &l.Translation.MaxLength && takesNested(prop.Type(), l.Translation.Package) {
		last, of = symex.DefaultMaxNested, "" // more would make those types bigger than they were
	}
	l.isRetry = true
	end := time.Now().Add(l.ShorterFor)
	for n := 1; n <= last; n++ {
		*limit, l.Timeout = n, time.Until(end)
		v, late, err := l.attempt(prop, translate)
		if err != nil {
			return Verdict{}, err
		}
		if late {
			break
		}
		if v.Outcome == CannotProve {
			continue // it may be just that no input this short gets to a check
		}
		upTo := v.UpTo
		if limit == &l.Translation.MaxTextLength {
			upTo = v.TextUpTo
		}
		if v.Outcome != Proved || upTo == 0 {
			return v, nil
		}
		proved = n
	}
	if proved > 0 {
		gaveUp.Reason += fmt.Sprintf(", but it is proved up to length %d%s", proved, of)
		gaveUp.Remedy = fmt.Sprintf("longer inputs may still break it: %s, or leave them unproved with prove.%s(%d)", gaveUp.Remedy, option, proved)
	}
	return gaveUp, nil
}

// maxBlaming limits how long gaveUp takes, on top of the timeout, to find out
// what the hardest part was.
const maxBlaming = 5 * time.Second

// gaveUp is the verdict when time or memory runs out with err. tr is the
// property's translation, if it got that far.
func (l Limits) gaveUp(tr *symex.Translation, err error) Verdict {
	v := Verdict{
		Outcome: CannotProve,
		Reason:  fmt.Sprintf("gave up after %v s", l.Timeout.Seconds()),
		Remedy:  "limit the inputs with prove.Given, or allow more time with prove.Timeout",
	}
	if errors.Is(err, solve.ErrOutOfMemory) {
		v.Reason = fmt.Sprintf("gave up as the tests were using %.3g GB of memory", float64(heap.Limit())/(1<<30))
		v.Remedy = "limit the inputs with prove.Given, or allow more memory by setting GOMEMLIMIT"
	}
	if l.isRetry {
		return v // nobody will see it
	}
	if hardest := Hardest(tr, err, time.Now().Add(maxBlaming)); hardest != nil {
		v.Pos = hardest.Pos
		v.Reason += ", and the hardest part was the call to " + hardest.Name
	}
	return v
}

// recheckDeadline returns when a recheck that starts now must stop, after a
// proof that took took and had to end by limit.
func (l Limits) recheckDeadline(took time.Duration, limit time.Time) time.Time {
	if l.RecheckAll {
		return limit
	}
	budget := time.Now().Add(min(max(took, l.RecheckAtLeast), l.RecheckAtMost))
	if budget.Before(limit) {
		return budget
	}
	return limit
}

// rechecked is proved, the verdict on prop translated as tr, after running
// prop on every input, or some small ones, as it has time for before deadline.
func rechecked(prop reflect.Value, tr *symex.Translation, deadline time.Time, proved Verdict) Verdict {
	v, tried, of := Rechecked(prop, tr, deadline, proved)
	if v.Outcome == Proved && tried < of {
		v.Remedy = fmt.Sprintf("rechecked %d of %d inputs before its time ran out; PROOFS_RECHECK=all gives it longer, and prove.Recheck(false) turns it off", tried, of)
	}
	return v
}

// shownToCoverage is proved, the verdict on prop translated as tr, after running
// prop on inputs that reach all the code that the proof does, if there is time
// before deadline.
func shownToCoverage(prop reflect.Value, tr *symex.Translation, deadline time.Time, proved Verdict) (Verdict, error) {
	v, finished, err := ShownToCoverage(prop, tr, deadline, proved)
	if err == nil && !finished {
		note := "coverage may leave out some code it reaches, as time ran out; allow more with prove.Timeout"
		if v.Remedy != "" {
			note = v.Remedy + "; " + note
		}
		v.Remedy = note
	}
	return v, err
}
