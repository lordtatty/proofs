package verdict_test

import (
	"reflect"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
	"github.com/lordtatty/proofs/internal/verdict"
	"github.com/lordtatty/proofs/prove"
)

// compared returns how the formulas in tr are wrong about prop, or "".
func compared(prop any, tr *symex.Translation) string {
	v, _ := verdict.ComparedWithGo(reflect.ValueOf(prop), tr, time.Time{})
	if v.Outcome != verdict.InternalError {
		return "outcome " + v.String()
	}
	return v.Reason
}

func TestFormulasThatRuleOutWhatGoDoesAreWrong(t *testing.T) {
	t.Parallel()
	check := func(when *term.Term, isCheck bool) *symex.Translation {
		tr := translated(term.True())
		tr.Panics = []symex.Site{{When: when, IsCheck: isCheck}}
		return tr
	}
	given := translated(term.True())
	given.Assumptions = is(3)

	for name, c := range map[string]struct {
		prop  any
		right *symex.Translation
		wrong *symex.Translation
		does  string
	}{
		"false where the formulas say true": {func(x int) bool { return x != 3 },
			translated(term.Not(is(3))), translated(term.True()), "returns false"},
		"true where the formulas say false": {func(x int) bool { return x == 3 },
			translated(is(3)), translated(term.False()), "holds"},
		"a check that fails": {func(x int) bool { prove.Check(x != 3); return true },
			check(is(3), true), check(is(2), true), "holds"},
		"a panic": {func(x int) bool { return 1/x < 2 },
			check(is(0), false), check(is(0), true), "panics, which"},
		"an input that Given leaves out": {func(x int) bool { prove.Given(x == 3); return true },
			given, translated(term.True()), "is left out by Given"},
	} {
		assert.Empty(t, compared(c.prop, c.right), name)
		if got := compared(c.prop, c.wrong); assert.Contains(t, got, "which the formulas rule out", name) {
			assert.Contains(t, got, c.does, name)
		}
	}
}

func TestFormulasMayAllowMoreThanOneAnswerWhereGoPromisesNone(t *testing.T) {
	t.Parallel()
	either := func() *symex.Translation {
		choice := term.Var("order", term.Bool)
		tr := translated(choice)
		tr.Vars, tr.Choices = append(tr.Vars, choice), []*term.Term{choice}
		return tr
	}
	assert.Empty(t, compared(func(x int) bool { return x > 2 }, either()))

	one := either()
	one.Assumptions = one.Choices[0] // so false is never right
	assert.Contains(t, compared(func(x int) bool { return x > 2 }, one), "returns false")
}
