package verdict_test

import (
	"go/token"
	"reflect"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably/internal/symex"
	"github.com/lordtatty/provably/internal/term"
	"github.com/lordtatty/provably/internal/verdict"
)

// These tests write each property twice: as Go, and as the formulas symex
// would make from it. No source code is loaded, so they are quick.

var x = term.Var("x", term.BV(64))

// translated returns the translation of a func(x int) bool that returns
// result and has nothing else to report.
func translated(result *term.Term) *symex.Translation {
	return &symex.Translation{
		Params:      []symex.Input{{Name: "x", Var: x}},
		Vars:        []*term.Term{x},
		Result:      result,
		Assumptions: term.True(),
	}
}

func is(n int64) *term.Term { return term.Eq(x, term.Int(64, n)) }

func at(line int) token.Position { return token.Position{Filename: "shop.go", Line: line, Column: 1} }

func of(prop any, tr *symex.Translation) verdict.Verdict {
	v, err := verdict.Of(reflect.ValueOf(prop), tr, time.Time{})
	if err != nil {
		panic(err)
	}
	return v
}

func TestPropertyTrueForEveryInputIsProved(t *testing.T) {
	got := of(func(x int) bool { return x == x+0 }, translated(term.Eq(x, term.Add(x, term.Int(64, 0)))))

	assert.Equal(t, verdict.Verdict{Outcome: verdict.Proved}, got)
}

func TestInputThatMakesThePropertyFalseIsACounterexample(t *testing.T) {
	got := of(func(x int) bool { return x != 7 }, translated(term.Not(is(7))))

	assert.Equal(t, verdict.Verdict{Outcome: verdict.Counterexample, Inputs: "x = 7"}, got)
}

func TestInputThatPanicsIsReportedWithThePlaceItHappens(t *testing.T) {
	// given a property that divides by x
	tr := translated(term.True())
	tr.Panics = []symex.Site{{When: is(0), Pos: at(3), Reason: "integer divide by zero"}}

	got := of(func(x int) bool { return 10/x <= 10 || true }, tr)

	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.Panics, Inputs: "x = 0", Pos: at(3), Reason: "integer divide by zero",
	}, got)
}

func TestInputPastALimitCannotBeProvedAndIsShown(t *testing.T) {
	// given a loop that runs too often when x is 40
	tr := translated(term.True())
	tr.Limits = []symex.Site{{When: is(40), Pos: at(5), Reason: "loop runs too often", Remedy: "raise the limit"}}

	got := of(func(int) bool { return true }, tr)

	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.CannotProve, Inputs: "x = 40", Pos: at(5), Reason: "loop runs too often", Remedy: "raise the limit",
	}, got)
}

func TestCounterexampleIsReportedRatherThanALimit(t *testing.T) {
	// given a property that is false for 7, and has a limit at 40
	tr := translated(term.Not(is(7)))
	tr.Limits = []symex.Site{{When: is(40), Pos: at(5), Reason: "loop runs too often"}}

	got := of(func(x int) bool { return x != 7 }, tr)

	assert.Equal(t, verdict.Verdict{Outcome: verdict.Counterexample, Inputs: "x = 7"}, got)
}

func TestResultPastALimitIsNotACounterexample(t *testing.T) {
	// given formulas that come out false only where they say nothing
	tr := translated(term.Not(is(40)))
	tr.Limits = []symex.Site{{When: is(40), Pos: at(5), Reason: "loop runs too often"}}

	got := of(func(int) bool { return true }, tr)

	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.CannotProve, Inputs: "x = 40", Pos: at(5), Reason: "loop runs too often",
	}, got)
}

func TestInputThatIsTooLongCannotBeProvedAndIsNotShown(t *testing.T) {
	tr := translated(term.True())
	tr.LongInputs = []symex.Site{{When: is(9), Pos: at(1), Reason: "slice is too long", Remedy: "limit it"}}

	got := of(func(int) bool { return true }, tr)

	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.CannotProve, Pos: at(1), Reason: "slice is too long", Remedy: "limit it",
	}, got)
}

func TestInputsRuledOutByGivenAreNotCounterexamples(t *testing.T) {
	// given a property that is false only for 7, which a Given rules out
	tr := translated(term.Not(is(7)))
	tr.Assumptions = term.Not(is(7))

	got := of(func(x int) bool { return x != 7 }, tr)

	assert.Equal(t, verdict.Verdict{Outcome: verdict.Proved}, got)
}

func TestGivensThatRuleOutEveryInputProveNothing(t *testing.T) {
	tr := translated(term.True())
	tr.Assumptions = term.And(is(1), is(2))

	got := of(func(int) bool { return true }, tr)

	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.CannotProve,
		Reason:  "the Given conditions can never all be true, so no input is covered",
	}, got)
}

func TestInputThatPanicsOnlyBySomeChoicesCannotBeProved(t *testing.T) {
	// given a property that is false for 7, or panics if Go chooses to
	choice := term.Var("order#0", term.Bool)
	tr := translated(term.Not(is(7)))
	tr.Vars, tr.Choices = append(tr.Vars, choice), []*term.Term{choice}
	tr.Panics = []symex.Site{{When: term.And(is(7), choice), Pos: at(3), Reason: "too big"}}
	tr.Guesses = []symex.Site{{When: is(7), Pos: at(8), Reason: "depends on the order"}}

	// when running it happens not to panic
	got := of(func(x int) bool { return x != 7 }, tr)

	// then that isn't what the verdict rests on
	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.CannotProve, Inputs: "x = 7", Pos: at(8), Reason: "depends on the order",
	}, got)
}

func TestResultThatRestsOnAGuessCannotBeProved(t *testing.T) {
	// given formulas that are false for 7 only by a guess about Go
	tr := translated(term.Not(is(7)))
	tr.Guesses = []symex.Site{{When: is(7), Pos: at(8), Reason: "depends on spare capacity", Remedy: "copy it"}}

	// when running the code with 7 doesn't show it
	got := of(func(int) bool { return true }, tr)

	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.CannotProve, Inputs: "x = 7", Pos: at(8), Reason: "depends on spare capacity", Remedy: "copy it",
	}, got)
}

func TestCounterexampleThatRunningTheCodeContradictsIsAnInternalError(t *testing.T) {
	// given formulas that wrongly say the property is false for 7
	tr := translated(term.Not(is(7)))

	got := of(func(int) bool { return true }, tr)

	assert.Equal(t, verdict.Verdict{Outcome: verdict.InternalError, Inputs: "x = 7"}, got)
}

func TestVerdictReadsAsAMessage(t *testing.T) {
	cases := map[string]verdict.Verdict{
		"proved for all inputs":                {Outcome: verdict.Proved},
		"proved for all inputs up to length 3": {Outcome: verdict.Proved, UpTo: 3},
		"counterexample: x = 7":                {Outcome: verdict.Counterexample, Inputs: "x = 7"},
		"panics with x = 0: integer divide by zero at shop.go:3:1": {
			Outcome: verdict.Panics, Inputs: "x = 0", Pos: at(3), Reason: "integer divide by zero",
		},
		"cannot prove: shop.go:5:1: loop runs too often, for example with x = 40; raise the limit": {
			Outcome: verdict.CannotProve, Inputs: "x = 40", Pos: at(5), Reason: "loop runs too often", Remedy: "raise the limit",
		},
		"cannot prove: shop.go:1:1: slice is too long; limit it": {
			Outcome: verdict.CannotProve, Pos: at(1), Reason: "slice is too long", Remedy: "limit it",
		},
		"cannot prove: no input is covered": {Outcome: verdict.CannotProve, Reason: "no input is covered"},
		"provably: internal error: the solver claims x = 7 breaks the property, but running it does not": {
			Outcome: verdict.InternalError, Inputs: "x = 7",
		},
	}
	for want, v := range cases {
		assert.Equal(t, want, v.String())
	}
}

func TestInputsAreBuiltFromTheirDescriptionWhateverTheVariablesAreCalled(t *testing.T) {
	type order struct {
		Paid bool
		Tags []string
		Refs []int8
	}
	// given an order described by variables with unrelated names
	paid, tags, noTags := term.Var("p", term.Bool), term.Var("q", term.BV(64)), term.Var("r", term.Bool)
	tag, char := term.Var("s", term.BV(64)), term.Var("t", term.BV(8))
	refs, noRefs := term.Var("u", term.BV(64)), term.Var("v", term.Bool)
	described := symex.Input{Name: "o", Parts: []symex.Input{
		{Name: "o.Paid", Var: paid},
		{Name: "o.Tags", Len: tags, IsNil: noTags, Parts: []symex.Input{
			{Name: "o.Tags[0]", Len: tag, Parts: []symex.Input{{Name: "o.Tags[0][0]", Var: char}}},
		}},
		{Name: "o.Refs", Len: refs, IsNil: noRefs},
	}}

	// when the property is false only for a paid order tagged "a"
	same := term.And(paid, term.And(term.Eq(tags, term.Int(64, 1)), term.Not(noTags)))
	same = term.And(same, term.And(term.Eq(tag, term.Int(64, 1)), term.Eq(char, term.Int(8, 'a'))))
	same = term.And(same, term.And(term.Eq(refs, term.Int(64, 0)), noRefs))
	got := of(func(o order) bool {
		return !reflect.DeepEqual(o, order{Paid: true, Tags: []string{"a"}})
	}, &symex.Translation{
		Params:      []symex.Input{described},
		Vars:        []*term.Term{paid, tags, noTags, tag, char, refs, noRefs},
		Result:      term.Not(same),
		Assumptions: term.True(),
	})

	// then that order is the counterexample
	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.Counterexample, Inputs: `o = {Paid:true Tags:["a"] Refs:nil}`,
	}, got)
}
