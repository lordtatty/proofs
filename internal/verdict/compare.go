package verdict

import (
	"fmt"
	"reflect"

	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// CompareWithGo makes Of first run every property on small inputs, whether or not
// it holds, and give an internal error if Go does anything that the formulas rule
// out. It is for this module's own tests, and may only be set before any proof.
var CompareWithGo bool

// ending is how a run of a property can end.
type ending int

const (
	holds ending = iota
	isFalse
	failsCheck
	panics
	isLeftOut
	endings // how many there are
)

func (e ending) String() string {
	return [...]string{"holds", "returns false", "fails a check", "panics", "is left out by Given"}[e]
}

// endingOf runs prop to see how it ends.
func endingOf(prop reflect.Value, args []reflect.Value) (e ending, panicked any) {
	returned, panicked := recheckCall(prop, args)
	_, isCheck := panicked.(CheckError)
	switch {
	case panicked == LeftOut:
		return isLeftOut, nil
	case isCheck:
		return failsCheck, nil
	case panicked != nil:
		return panics, panicked
	case !returned:
		return isFalse, nil
	}
	return holds, nil
}

// endingsIn returns when the formulas of tr allow each ending, or don't say.
func endingsIn(tr *symex.Translation) []*term.Term {
	unclear, checks, others := anyOf(tr.Limits), term.False(), term.False()
	for _, p := range tr.Panics {
		if p.IsCheck {
			checks = term.Or(checks, p.When)
		} else {
			others = term.Or(others, p.When)
		}
		if p.BeforeACall {
			unclear = term.Or(unclear, p.When)
		}
	}
	goesOn := term.Not(term.Or(checks, others))
	whens := make([]*term.Term, endings)
	whens[holds] = term.And(goesOn, tr.Result)
	whens[isFalse] = term.And(goesOn, term.Not(tr.Result))
	whens[failsCheck], whens[panics] = checks, others
	for i := range whens[:isLeftOut] {
		whens[i] = term.And(tr.Assumptions, whens[i])
	}
	whens[isLeftOut] = term.Not(tr.Assumptions)
	means := tr.Meanings.For(tr.Choices...)
	for i := range whens {
		whens[i] = term.Or(unclear, term.And(means, whens[i]))
	}
	return whens
}

// comparedWithGo returns what is wrong with q's formulas, if running prop on
// small inputs shows that anything is.
func (q question) comparedWithGo(prop reflect.Value) (wrong Verdict, found bool) {
	whens := endingsIn(q.tr)
	steps := term.StepsOf(whens...)
	s := newSmallInputs(prop, q.tr)
	for n := 0; s.next(n, nil) && !sat.Passed(q.deadline); n++ {
		if s.runsTooLong() {
			continue
		}
		args, inside, isWhole := builtArgs(q.tr, prop, s.env)
		if !isWhole {
			continue
		}
		inputs := described(q.tr.Params, args, inside) // before prop can change them
		did, panicked := endingOf(prop, args)
		if steps.EvalAll(s.env)[did] == 1 || q.allows(whens[did], s.env) {
			continue
		}
		reason := did.String() + ", which the formulas rule out"
		if panicked != nil {
			reason = fmt.Sprintf("%v: %v", reason, panicked)
		}
		return Verdict{Outcome: InternalError, Inputs: inputs, Reason: reason}, true
	}
	return Verdict{}, false
}

// allows reports whether when can hold for the input in env, whichever way the
// code goes where Go doesn't promise one, and whichever row of a table it uses.
func (q question) allows(when *term.Term, env term.Env) bool {
	if len(q.tr.Choices)+len(q.tr.Rows) == 0 {
		return false
	}
	varies := map[string]bool{}
	for _, c := range q.tr.Choices {
		varies[c.Name()] = true
	}
	for _, r := range q.tr.Rows {
		varies[r.Index.Name()] = true
	}
	inputs := term.True()
	for _, v := range q.tr.Vars {
		if !varies[v.Name()] {
			inputs = term.And(inputs, term.Eq(v, term.Const(v.Sort(), env[v.Name()])))
		}
	}
	_, found, err := solve.Check(q.deadline, inputs, when)
	return found || err != nil
}
