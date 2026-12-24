package symex_test

import (
	_ "embed"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/term"
)

//go:embed deep_shapes_test.go
var deepShapesSrc string

func TestDeepEqualIsAsInGo(t *testing.T) {
	t.Parallel()
	tr := translate(t, build(t, strings.Replace(deepShapesSrc, "package symex_test", "package p", 1)), "deepSame")
	formulas := []*term.Term{tr.Result, term.False(), term.False()}
	for _, l := range tr.Limits {
		formulas[1] = term.Or(formulas[1], l.When)
	}
	for _, p := range tr.Panics {
		formulas[2] = term.Or(formulas[2], p.When)
	}
	same, limited := 0, 0
	for a := range 128 {
		for b := range 128 {
			if abs := max(a-b, b-a); abs > 7 && (a+b)%9 != 0 { // most of those are of different types
				continue
			}
			env := term.Env{}
			for _, v := range tr.Vars {
				env[v.Name()] = 0
			}
			env[tr.Params[0].Var.Name()], env[tr.Params[1].Var.Name()] = uint64(a), uint64(b)

			got, want := term.EvalAll(formulas, env), deepSame(uint8(a), uint8(b))
			switch {
			case got[1] == 1:
				limited++
				continue
			case want && a != b:
				same++
			}
			assert.Equal(t, []uint64{bit(want), 0, 0}, got, "shapes %d and %d", a, b)
		}
	}
	assert.Greater(t, same, 50)
	assert.Less(t, limited, 40)
}
