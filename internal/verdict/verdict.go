// Package verdict decides what a translated property's formulas say about it:
// that it is proved, that some inputs break it, or that it can't be proved.
//
// It returns plain data, and leaves passing or failing a test to package
// proof.
package verdict

import (
	"fmt"
	"go/token"
	"reflect"
	"slices"
	"time"

	"github.com/lordtatty/provably/internal/solve"
	"github.com/lordtatty/provably/internal/symex"
	"github.com/lordtatty/provably/internal/term"
)

// Outcome is the kind of verdict.
type Outcome int

const (
	// InternalError means the formulas and the running code disagree, which
	// is a bug in provably. It is the zero value, so that a verdict nobody
	// filled in never passes.
	InternalError Outcome = iota
	// Proved means the property is true for every input.
	Proved
	// Counterexample means the property is false for Inputs.
	Counterexample
	// Panics means the code panics for Inputs, at Pos because of Reason.
	Panics
	// CannotProve means nothing is known, because of Reason.
	CannotProve
)

// Verdict is what is known about a property.
type Verdict struct {
	Outcome Outcome
	UpTo    int            // for Proved, the longest slice or string covered, if longer ones were left out
	Inputs  string         // inputs that show the outcome, such as "x = 1, y = 2", if there are any to show
	Pos     token.Position // where in the code, if it is about one place
	Reason  string
	Remedy  string // what the user can do about it, if anything
}

func (v Verdict) String() string {
	switch v.Outcome {
	case Proved:
		if v.UpTo > 0 {
			return fmt.Sprintf("proved for all inputs up to length %d", v.UpTo)
		}
		return "proved for all inputs"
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
	return fmt.Sprintf("provably: internal error: the solver claims %s breaks the property, but running it does not", v.Inputs)
}

// Of returns the verdict on the property prop, given its translation. It
// runs prop to confirm any inputs that seem to break it. If it can't tell by
// deadline, the error is solve.ErrOutOfTime.
func Of(prop reflect.Value, tr *symex.Translation, deadline time.Time) (Verdict, error) {
	prefer := preferences(prop, tr.Params)
	q := question{tr: tr, deadline: deadline}

	// First: within the limits, is there an input that panics or makes the
	// property false?
	panics := anyOf(tr.Panics)
	pastLimit := anyOf(tr.Limits)
	tooLong := anyOf(tr.LongInputs)
	model, found, err := q.solution(prefer, term.Not(tooLong), term.Not(pastLimit), term.Or(panics, term.Not(tr.Result)))
	if err != nil {
		return Verdict{}, err
	}
	if found {
		return q.broken(prop, model)
	}

	// Then: is there an input past the limits?
	model, found, err = q.solution(prefer, term.Not(tooLong), pastLimit)
	if err != nil {
		return Verdict{}, err
	}
	if found {
		v := cannotProve(firing(tr.Limits, model))
		v.Inputs = described(tr.Params, goArgs(tr, prop, model))
		return v, nil
	}

	proved := Verdict{Outcome: Proved}
	model, found, err = q.solution(nil, tooLong)
	if err != nil {
		return Verdict{}, err
	}
	if found {
		_, coversAny, err := q.solution(nil, term.Not(tooLong))
		if err != nil {
			return Verdict{}, err
		}
		if tr.MaxLength == 0 || !coversAny {
			return cannotProve(firing(tr.LongInputs, model)), nil // too long to show an example
		}
		proved.UpTo = tr.MaxLength
	}

	// A proof that covers no inputs at all proves nothing, so say so.
	_, covered, err := q.solution(nil)
	if err != nil {
		return Verdict{}, err
	}
	if !covered {
		return Verdict{Outcome: CannotProve, Reason: "the Given conditions can never all be true, so no input is covered"}, nil
	}
	return proved, nil
}

// broken returns the verdict for a model that breaks the property, after
// running the real property on it to confirm.
func (q question) broken(prop reflect.Value, model term.Env) (Verdict, error) {
	tr := q.tr
	args := goArgs(tr, prop, model)
	inputs := described(tr.Params, args)
	returned, panicked := call(prop, args)

	site := firing(tr.Panics, model)
	confirmed := panicked == nil && !returned
	if site != nil {
		confirmed = panicked != nil
	}
	guess := firing(tr.Guesses, model)
	if guess != nil {
		varies, err := q.varies(model)
		if err != nil {
			return Verdict{}, err
		}
		if varies || !confirmed {
			v := cannotProve(guess)
			v.Inputs = inputs
			return v, nil
		}
	}
	switch {
	case !confirmed:
		return Verdict{Outcome: InternalError, Inputs: inputs}, nil
	case site != nil:
		return Verdict{Outcome: Panics, Inputs: inputs, Pos: site.Pos, Reason: site.Reason}, nil
	}
	return Verdict{Outcome: Counterexample, Inputs: inputs}, nil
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
	return Verdict{Outcome: CannotProve, Pos: site.Pos, Reason: site.Reason, Remedy: site.Remedy}
}

// call runs the property, catching any panic.
func call(prop reflect.Value, args []reflect.Value) (result bool, panicked any) {
	defer func() { panicked = recover() }()
	return prop.Call(args)[0].Bool(), nil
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
	model, found, err := solve.Simplest(q.deadline, prefer, append(conds, q.tr.Assumptions)...)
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
