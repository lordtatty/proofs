package verdict_test

import (
	"reflect"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
	"github.com/lordtatty/proofs/internal/verdict"
)

// These tests decide themselves when time runs out, so they don't depend on how
// fast the computer is.

// plenty is time enough for any proof here.
const plenty = time.Minute

// hardFrom returns a translator that runs out of time from the given length up.
// Below it, it gives what translate does.
func hardFrom(length int, translate func(length int) *symex.Translation) verdict.Translator {
	return func(opts symex.Options) (*symex.Translation, error) {
		if opts.MaxLength == 0 || opts.MaxLength >= length {
			return nil, solve.ErrOutOfTime
		}
		return translate(opts.MaxLength), nil
	}
}

var size = term.Var("len(text)", term.BV(64))

// ofText returns the translation of a func(text string) bool that returns
// result, when text is followed for the given number of bytes.
func ofText(result *term.Term, length int) *symex.Translation {
	text := symex.Input{Name: "text", Len: size}
	vars := []*term.Term{size}
	for i := range length {
		b := term.Var("text"+string(rune('0'+i)), term.BV(8))
		text.Parts = append(text.Parts, symex.Input{Var: b})
		vars = append(vars, b)
	}
	return &symex.Translation{
		Params:      []symex.Input{text},
		Vars:        vars,
		Result:      result,
		Assumptions: term.Not(term.Slt(size, term.Int(64, 0))),
		LongInputs:  []symex.Site{{When: term.Slt(term.Int(64, int64(length)), size), Reason: "text is too long"}},
		MaxLength:   length,
	}
}

func within(t *testing.T, maxLength int, prop any, translate verdict.Translator) verdict.Verdict {
	limits := verdict.Limits{Translation: symex.Options{MaxLength: maxLength}, Timeout: plenty, ShorterFor: plenty}
	v, err := verdict.Within(limits, reflect.ValueOf(prop), translate)
	require.NoError(t, err)
	return v
}

func TestGivingUpSaysTheLongestLengthProved(t *testing.T) {
	alwaysTrue := func(length int) *symex.Translation { return ofText(term.True(), length) }
	prop := func(string) bool { return true }

	got := within(t, 6, prop, hardFrom(4, alwaysTrue))

	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.CannotProve,
		Reason:  "gave up after 60 s, but it is proved up to length 3 of 6",
		Remedy:  "longer inputs may still break it: limit the inputs with prove.Given, or allow more time with prove.Timeout, or leave them unproved with prove.MaxLength(3)",
	}, got)
}

func TestGivingUpAtEveryLengthIsOnlyGivingUp(t *testing.T) {
	got := within(t, 6, func(string) bool { return true }, hardFrom(1, nil))

	assert.Equal(t, verdict.Verdict{
		Outcome: verdict.CannotProve,
		Reason:  "gave up after 60 s",
		Remedy:  "limit the inputs with prove.Given, or allow more time with prove.Timeout",
	}, got)
}

func TestShorterInputThatBreaksThePropertyIsTheVerdict(t *testing.T) {
	notTwo := func(length int) *symex.Translation {
		return ofText(term.Not(term.Eq(size, term.Int(64, 2))), length)
	}

	got := within(t, 6, func(text string) bool { return len(text) != 2 }, hardFrom(4, notTwo))

	assert.Equal(t, verdict.Verdict{Outcome: verdict.Counterexample, Inputs: `text = "aa"`}, got)
}

func TestShorterLengthsAreNotTriedForInputsWithoutOne(t *testing.T) {
	tries := 0
	translate := func(symex.Options) (*symex.Translation, error) {
		tries++
		return nil, solve.ErrOutOfTime
	}

	got := within(t, 6, func(int) bool { return true }, translate)

	assert.Equal(t, verdict.CannotProve, got.Outcome)
	assert.Equal(t, 1, tries)
}

func TestProofIsRecheckedUnlessToldNotTo(t *testing.T) {
	// given formulas that wrongly say that a false property is true
	wrong := func(symex.Options) (*symex.Translation, error) { return translatedSmall(term.True()), nil }
	prop := reflect.ValueOf(func(int8) bool { return false })
	limits := verdict.Limits{Timeout: plenty, RecheckAtLeast: plenty, RecheckAtMost: plenty}

	rechecked, err := verdict.Within(limits, prop, wrong)
	require.NoError(t, err)
	limits.SkipRecheck = true
	skipped, err := verdict.Within(limits, prop, wrong)
	require.NoError(t, err)

	assert.Equal(t, verdict.InternalError, rechecked.Outcome)
	assert.Equal(t, verdict.Proved, skipped.Outcome)
}
