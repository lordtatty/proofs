package solve_test

import (
	"math/rand"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/term"
)

func TestQuestionsGetTheAnswerThatEachWouldAlone(t *testing.T) {
	rng := rand.New(rand.NewSource(4))
	names := []string{"a", "b", "c"}
	yes, no := 0, 0
	for range 100 {
		q := solve.NewQuestions(time.Time{})
		assert.False(t, q.AreAny())
		var conds []*term.Term
		for range 12 {
			conds = append(conds, randomCondition(rng, term.BV(5), names, 3))
			asked := []*term.Term{conds[rng.Intn(len(conds))], conds[rng.Intn(len(conds))], conds[len(conds)-1]}
			_, want := check(asked...)
			got, err := q.CanHold(asked...)
			require.NoError(t, err)
			require.Equal(t, want, got, "%v", asked)
			if got {
				yes++
			} else {
				no++
			}
		}
		assert.True(t, q.AreAny())
		require.NoError(t, q.Check())
	}
	assert.Greater(t, yes, 200)
	assert.Greater(t, no, 200)
}

func TestQuestionsStartFromTheirFirstAssertionAndNoMore(t *testing.T) {
	a, b, c := term.Var("a", term.Bool), term.Var("b", term.Bool), term.Var("c", term.Bool)
	tests := map[string]struct {
		first, second *term.Term
		want          bool
	}{
		"one part of an or that is true may be false":    {term.Or(a, b), term.Not(a), true},
		"one part of an and that is false may be true":   {term.Not(term.And(a, b)), a, true},
		"no part of an and that is true is false":        {term.And(a, term.And(b, c)), term.Not(c), false},
		"no part of an or that is false is true":         {term.Not(term.Or(a, term.Or(b, c))), c, false},
		"a part that is an or may still be true by half": {term.And(c, term.Or(a, b)), term.Not(b), true},
	}
	for name, tt := range tests {
		t.Run(name, func(t *testing.T) {
			q := solve.NewQuestions(time.Time{})
			got, err := q.CanHold(tt.first, tt.second)
			require.NoError(t, err)
			assert.Equal(t, tt.want, got)
			require.NoError(t, q.Check())
		})
	}
}

func TestAnAnswerThatIsWrongDoesNotCheck(t *testing.T) {
	a, b := term.Var("a", term.BV(8)), term.Var("b", term.BV(8))
	q := solve.NewQuestions(time.Time{})
	can, err := q.CanHold(term.Ult(a, b), term.Ult(b, a))
	require.NoError(t, err)
	require.False(t, can)
	require.NoError(t, q.Check())
	q.RuleOut(term.Ult(a, b))
	assert.Panics(t, func() { _ = q.Check() })
}

func TestQuestionsGiveUpAtTheDeadline(t *testing.T) {
	q := solve.NewQuestions(time.Now().Add(-time.Second))
	_, err := q.CanHold(term.Var("a", term.Bool))
	require.ErrorIs(t, err, solve.ErrOutOfTime)
}
