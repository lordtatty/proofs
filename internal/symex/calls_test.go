package symex_test

import (
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

func TestWhichCallMadeEachTermIsOnlyWorkedOutIfThereIsTime(t *testing.T) {
	tr := translate(t, build(t, `package p

import "strings"

func Same(a, b string) bool { return strings.ToLower(a) == strings.ToLower(b) }
`), "Same")
	assert.Greater(t, len(tr.MadeBy(time.Time{})), 1000)
	assert.Nil(t, tr.MadeBy(time.Now().Add(-time.Second)))
}

// Following a deferred call changes when the panics before it happen, and takes
// some out.
func TestWhenNoSiteHappensIsWorkedOutAgainIfAnyChanged(t *testing.T) {
	a, b, c := term.Var("a", term.Bool), term.Var("b", term.Bool), term.Var("c", term.Bool)
	none := symex.NoneOf()
	for _, whens := range [][]*term.Term{{}, {a}, {a, b}, {a, b, c}, {a, c, b}, {a, c}, {b}, {b, a}, {}, {c, c}} {
		formula := none(whens...)
		for bits := range uint64(8) {
			env := term.Env{"a": bits & 1, "b": bits >> 1 & 1, "c": bits >> 2}
			want := uint64(1)
			for _, w := range whens {
				want &^= term.Eval(w, env)
			}
			assert.Equal(t, want, term.Eval(formula, env), "%v with %v", whens, env)
		}
	}
}
