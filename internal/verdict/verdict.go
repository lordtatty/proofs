// Package verdict decides what a translated property's formulas say about it:
// that it is proved, that some inputs break it, or that it can't be proved.
//
// It returns plain data, and leaves passing or failing a test to package
// prove.
package verdict

import (
	"fmt"
	"go/token"
	"reflect"
	"slices"
	"strings"
	"time"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// Outcome is the kind of verdict.
type Outcome int

const (
	// InternalError means the formulas and the running code disagree, which
	// is a bug in this module. It is the zero value, so that a verdict nobody
	// filled in never passes.
	InternalError Outcome = iota
	// Proved means the property is true for every input.
	Proved
	// Counterexample means the property is false for Inputs.
	Counterexample
	// Panics means the code panics for Inputs, at Pos because of Reason.
	Panics
	// FailsCheck means a prove.Check fails for Inputs, at Pos because of Reason.
	FailsCheck
	// CannotProve means nothing is known, because of Reason.
	CannotProve
)

// Verdict is what is known about a property.
type Verdict struct {
	Outcome Outcome
	UpTo    int // for Proved, the longest slice or string covered, if longer ones were left out
	// TextUpTo is for Proved when strings have a limit of their own: the longest
	// covered, if longer ones were left out. UpTo is then only about the rest.
	TextUpTo int
	Inputs   string         // inputs that show the outcome, such as "x = 1, y = 2", if there are any to show
	Pos      token.Position // where in the code, if it is about one place
	Reason   string
	Remedy   string // what the user can do about it, if anything

	Reached []term.Env // for Proved, inputs that Given allows, one of them for each check
}

func (v Verdict) String() string {
	switch v.Outcome {
	case Proved:
		text := "proved for all inputs" + v.lengths()
		if v.Remedy != "" {
			text += "; " + v.Remedy
		}
		return text
	case Counterexample:
		if v.Inputs == "" {
			return "the property is false"
		}
		return "counterexample: " + v.Inputs
	case Panics:
		if v.Inputs == "" {
			return fmt.Sprintf("panics: %s at %v", v.Reason, v.Pos)
		}
		return fmt.Sprintf("panics with %s: %s at %v", v.Inputs, v.Reason, v.Pos)
	case FailsCheck:
		text := "fails"
		if v.Inputs != "" {
			text += " when " + v.Inputs
		}
		return text + "\n" + v.Reason
	case CannotProve:
		text := "cannot prove: "
		if v.Pos.IsValid() {
			text += v.Pos.String() + ": "
		}
		text += v.Reason
		if v.Inputs != "" {
			text += ", for example with " + v.Inputs
		}
		if v.Remedy != "" {
			text += "; " + v.Remedy
		}
		return text
	}
	if v.Reason != "" {
		return fmt.Sprintf("prove: internal error: the property is proved, but running it with %s %s", v.Inputs, v.Reason)
	}
	return fmt.Sprintf("prove: internal error: the solver claims %s breaks the property, but running it does not", v.Inputs)
}

// lengths says how long the inputs that were proved can be, if longer ones were
// left out.
func (v Verdict) lengths() string {
	switch {
	case v.UpTo > 0 && v.TextUpTo > 0:
		return fmt.Sprintf(" up to length %d, with text up to length %d", v.UpTo, v.TextUpTo)
	case v.UpTo > 0:
		return fmt.Sprintf(" up to length %d", v.UpTo)
	case v.TextUpTo > 0:
		return fmt.Sprintf(" with text up to length %d", v.TextUpTo)
	}
	return ""
}

// Of returns the verdict on the property prop, given its translation. It
// runs prop to confirm any inputs that seem to break it. If it can't tell by
// deadline, the error is solve.ErrOutOfTime.
func Of(prop reflect.Value, tr *symex.Translation, deadline time.Time) (Verdict, error) {
	prefer := preferences(prop, tr)
	q := question{tr: tr, deadline: deadline}
	if CompareWithGo {
		if v, wrong := q.comparedWithGo(prop); wrong {
			return v, nil
		}
	}

	pastLimit, tooLong := anyOf(tr.Limits), anyOf(tr.LongInputs)
	isBroken := term.Or(anyOf(tr.Panics), term.Not(tr.Result))
	if v, decided, err := q.notProved(prop, prefer, pastLimit, tooLong, isBroken); decided || err != nil {
		return v, err
	}

	proved, err := q.proved(tooLong)
	if err != nil || proved.Outcome != Proved {
		return proved, err
	}
	if err := tr.Asked.Check(); err != nil { // what the translation went by, and what canHappen said
		return Verdict{}, err
	}
	if tr.ReturnsNothing && len(tr.Checks) == 0 {
		proved.Remedy = "it calls no prove.Check, so this only says that it never panics"
	}
	return q.covering(proved, tooLong)
}

// notProved is the verdict on prop if some input that isn't tooLong breaks it or is
// past a limit, and whether one does.
func (q question) notProved(prop reflect.Value, prefer []*term.Term, pastLimit, tooLong, isBroken *term.Term) (v Verdict, decided bool, err error) {
	// Asking both at once takes half the time if the answer to both is no.
	if !pastLimit.IsFalse() || q.tr.Asked.AreAny() {
		if can, err := q.canHappen(term.Not(tooLong), term.Or(pastLimit, isBroken)); err != nil || !can {
			return Verdict{}, false, err
		}
	}

	// First: within the limits, is there an input that panics or makes the
	// property false?
	breaks := []*term.Term{term.Not(tooLong), term.Not(pastLimit), isBroken}
	model, found, err := q.solution(prefer, breaks...)
	if err != nil {
		return Verdict{}, false, err
	}
	if found {
		v, err := q.brokenOnSomeRow(prop, model, prefer, breaks)
		return v, true, err
	}

	// Then: is there an input past the limits?
	model, found, err = q.solution(prefer, term.Not(tooLong), pastLimit)
	if err != nil || !found {
		return Verdict{}, false, err
	}
	v = cannotProve(firing(q.tr.Limits, model))
	v.Inputs = q.inputsIn(prop, model)
	return v, true, nil
}

// proved is the verdict, Proved or CannotProve, when nothing within the
// limits breaks the property, given whether inputs are too long.
func (q question) proved(tooLong *term.Term) (Verdict, error) {
	model, found, err := q.solution(nil, tooLong)
	if err != nil {
		return Verdict{}, err
	}
	if !found {
		return Verdict{Outcome: Proved}, nil
	}
	_, coversAny, err := q.solution(nil, term.Not(tooLong))
	if err != nil {
		return Verdict{}, err
	}
	if !coversAny {
		return cannotProve(firing(q.tr.LongInputs, model)), nil // too long to show an example
	}
	if q.tr.MaxTextLength > 0 {
		return q.provedWithText()
	}
	if q.tr.MaxLength == 0 {
		return cannotProve(firing(q.tr.LongInputs, model)), nil
	}
	return Verdict{Outcome: Proved, UpTo: q.tr.MaxLength}, nil
}

// provedWithText is proved when some inputs are too long, and strings have a
// limit of their own.
func (q question) provedWithText() (Verdict, error) {
	var texts, others []symex.Site
	for _, s := range q.tr.LongInputs {
		if s.OfText {
			texts = append(texts, s)
		} else {
			others = append(others, s)
		}
	}
	longText, longOther := anyOf(texts), anyOf(others)
	proved := Verdict{Outcome: Proved}
	_, found, err := q.solution(nil, longText)
	if err != nil {
		return Verdict{}, err
	}
	if found {
		proved.TextUpTo = q.tr.MaxTextLength
	}
	if q.tr.MaxLength == 0 { // only long text may be left out
		longOther = term.And(longOther, term.Not(longText))
	}
	model, found, err := q.solution(nil, longOther)
	switch {
	case err != nil:
		return Verdict{}, err
	case found && q.tr.MaxLength == 0:
		return cannotProve(firing(others, model)), nil
	case found:
		proved.UpTo = q.tr.MaxLength
	}
	return proved, nil
}

// covering returns proved, unless Given rules out every input, or every
// input with some row of a table. A proof that covers none proves nothing.
func (q question) covering(proved Verdict, tooLong *term.Term) (Verdict, error) {
	model, covered, err := q.solution(nil, term.Not(tooLong))
	if err != nil {
		return Verdict{}, err
	}
	if !covered {
		return Verdict{Outcome: CannotProve, Reason: "the Given conditions can never all be true, so no input is covered"}, nil
	}
	v, known, err := q.reachingChecks(tooLong)
	if err != nil || v.Outcome == CannotProve {
		return v, err
	}
	known = append(known, model)
	proved.Reached = known
	for _, r := range q.tr.Rows {
		for _, i := range r.Of {
			row := term.Eq(r.Index, term.Int(64, int64(i)))
			_, covered, err := q.solution(nil, row)
			if err != nil {
				return Verdict{}, err
			}
			if !covered {
				reason := fmt.Sprintf("the Given conditions can never all be true with %s, so no input is covered", rowText(r, uint64(i)))
				return Verdict{Outcome: CannotProve, Reason: reason}, nil
			}
		}
	}
	return proved, nil
}

// inputsIn describes the inputs in model, and any rows of tables that it has.
func (q question) inputsIn(prop reflect.Value, model term.Env) string {
	var parts []string
	if args, inside, isWhole := builtArgs(q.tr, prop, model); len(args) > 0 && isWhole {
		parts = append(parts, described(q.tr.Params, args, inside))
	}
	for _, r := range q.tr.Rows {
		parts = append(parts, rowText(r, term.Eval(r.Index, model)))
	}
	return strings.Join(parts, ", ")
}

func rowText(r symex.Row, index uint64) string {
	return fmt.Sprintf("%s = row %d of its table", r.Name, index+1)
}

// maxRowTries limits how many rows brokenOnSomeRow tries, so that the tests
// for rows that hold end quickly.
const maxRowTries = 16

// brokenOnSomeRow is broken, but when running the property doesn't confirm
// model and it uses rows of tables, the run may be on other rows. It then tries
// others until one confirms.
func (q question) brokenOnSomeRow(prop reflect.Value, model term.Env, prefer, breaks []*term.Term) (Verdict, error) {
	first, confirmed, err := q.broken(prop, model)
	if err != nil || confirmed || len(q.tr.Rows) == 0 {
		return first, err
	}
	elsewhere := Verdict{
		Outcome: CannotProve,
		Reason:  q.tr.Rows[0].Name + " may be any row of its table, and one breaks this",
		Inputs:  q.inputsIn(prop, model),
		Remedy:  "to prove one row at a time, run each with t.Run, under a name from the row that no other has",
	}
	combinations := 1
	for _, r := range q.tr.Rows {
		combinations = min(combinations*len(r.Of), maxRowTries+1)
	}
	for tries := 1; tries <= maxRowTries; tries++ {
		same := term.True()
		for _, r := range q.tr.Rows {
			same = term.And(same, term.Eq(r.Index, term.Int(64, int64(term.Eval(r.Index, model)))))
		}
		breaks = append(breaks, term.Not(same))
		next, found, err := q.solution(prefer, breaks...)
		if err != nil {
			return Verdict{}, err
		}
		if !found && tries == combinations {
			return first, nil // every row breaks it, including the one that ran
		}
		if !found {
			return elsewhere, nil
		}
		v, confirmed, err := q.broken(prop, next)
		if err != nil || confirmed {
			return v, err
		}
		if first.Outcome == InternalError {
			first = v // a reason, such as a guess, says more
		}
		model = next
	}
	return elsewhere, nil
}

// broken returns the verdict for a model that breaks the property, after
// running the real property on it, and whether that confirmed it. If this can't
// make the inputs, as one points at something else, there is nothing to run and
// no other row will do better.
func (q question) broken(prop reflect.Value, model term.Env) (Verdict, bool, error) {
	if site := firing(q.tr.Elsewhere, model); site != nil {
		v := cannotProve(site)
		v.Inputs = q.inputsIn(prop, model)
		return v, true, nil
	}
	return q.confirmed(prop, model)
}

// confirmed is broken for inputs that this can make.
func (q question) confirmed(prop reflect.Value, model term.Env) (Verdict, bool, error) {
	tr := q.tr
	args, inside := goArgs(tr, prop, model)
	inputs := described(tr.Params, args, inside)
	returned, panicked := call(prop, args)

	site := firing(tr.Panics, model)
	confirmed := panicked == nil && !returned
	if site != nil {
		_, checkFailed := panicked.(CheckError)
		confirmed = panicked != nil && checkFailed == site.IsCheck
	}
	guess := firing(tr.Guesses, model)
	if guess != nil {
		varies, err := q.varies(model)
		if err != nil {
			return Verdict{}, false, err
		}
		if varies || !confirmed {
			v := cannotProve(guess)
			v.Inputs = inputs
			return v, confirmed, nil
		}
	}
	switch {
	case !confirmed && site != nil && site.BeforeACall:
		unordered := site.Unordered()
		v := cannotProve(&unordered)
		v.Inputs = inputs
		return v, false, nil
	case !confirmed:
		return Verdict{Outcome: InternalError, Inputs: inputs}, false, nil
	case site != nil && site.IsCheck:
		return Verdict{Outcome: FailsCheck, Inputs: inputs, Pos: site.Pos, Reason: explained(site, model)}, true, nil
	case site != nil:
		pos, reason := placed(site)
		return Verdict{Outcome: Panics, Inputs: inputs, Pos: pos, Reason: reason}, true, nil
	}
	return Verdict{Outcome: Counterexample, Inputs: inputs}, true, nil
}

// varies reports whether the inputs in model, which break the property, could
// have led to anything else if Go had chosen differently. What a run of the
// property shows is then down to luck.
func (q question) varies(model term.Env) (bool, error) {
	sameInputs := term.True()
	for _, v := range q.tr.Vars {
		if !slices.Contains(q.tr.Choices, v) {
			sameInputs = term.And(sameInputs, term.Eq(v, term.Const(v.Sort(), model[v.Name()])))
		}
	}
	panics := anyOf(q.tr.Panics)
	otherwise := term.Not(panics)
	if firing(q.tr.Panics, model) == nil {
		otherwise = term.Or(panics, q.tr.Result)
	}
	_, found, err := q.solution(nil, sameInputs, term.Or(otherwise, anyOf(q.tr.Limits)))
	return found, err
}

func cannotProve(site *symex.Site) Verdict {
	pos, reason := placed(site)
	return Verdict{Outcome: CannotProve, Pos: pos, Reason: reason, Remedy: site.Remedy}
}

// call runs the property, catching any panic.
func call(prop reflect.Value, args []reflect.Value) (result bool, panicked any) {
	defer func() { panicked = recover() }()
	results := prop.Call(args)
	return len(results) == 0 || results[0].Bool(), nil
}

// question is what to ask the solver about, and by when.
type question struct {
	tr       *symex.Translation
	deadline time.Time
}

// solution looks for inputs within the assumptions that make every one of
// conds true, and as many of prefer as it can. It gives a value to every
// variable, relevant or not.
func (q question) solution(prefer []*term.Term, conds ...*term.Term) (term.Env, bool, error) {
	conds = append(slices.Clone(conds), q.tr.Assumptions)
	if len(q.tr.Meanings) > 0 && solve.IsImpossible(q.deadline, append(conds, q.tr.Meanings.Ranges())...) {
		return nil, false, nil // whatever else they mean, which can be much harder to work with
	}
	model, found, err := solve.Simplest(q.deadline, prefer, append(conds, q.tr.Meanings.For(slices.Concat(prefer, conds)...))...)
	if !found {
		return nil, false, err
	}
	for _, v := range q.tr.Vars {
		if _, set := model[v.Name()]; !set {
			model[v.Name()] = 0
		}
	}
	return model, true, nil
}

// canHappen reports whether any inputs within the assumptions make every one of conds
// true. It uses what the solver worked out while the code was translated, if anything.
func (q question) canHappen(conds ...*term.Term) (bool, error) {
	if !q.tr.Asked.AreAny() || len(q.tr.Meanings) > 0 { // which solution has a quicker way with
		_, found, err := q.solution(nil, conds...)
		return found, err
	}
	return q.tr.Asked.CanHold(append(conds, q.tr.Assumptions)...)
}

// anyOf is true when any of the sites happens.
func anyOf(sites []symex.Site) *term.Term {
	result := term.False()
	for _, s := range sites {
		result = term.Or(result, s.When)
	}
	return result
}

// firing returns the first site that happens with the model's inputs.
func firing(sites []symex.Site, model term.Env) *symex.Site {
	for i := range sites {
		if term.Eval(sites[i].When, model) == 1 {
			return &sites[i]
		}
	}
	return nil
}
