package solve_test

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/solve"
)

// values says which of the variables 0 to 4 are true.
type values [5]bool

func (v values) of(l sat.Lit) bool { return v[l.Var()] != l.IsNeg() }

// allow reports whether each clause has a literal that is true.
func (v values) allow(clauses [][]sat.Lit) bool {
	for _, clause := range clauses {
		holds := false
		for _, l := range clause {
			holds = holds || v.of(l)
		}
		if !holds {
			return false
		}
	}
	return true
}

// TestGateIsWhatItsClausesSay tries each gate on every choice of inputs, which
// may repeat, be constant or be negated, and with every value of the variables.
// The clauses must allow just those where the output is right: allowing more
// would give wrong counterexamples, and allowing fewer would hide real ones.
func TestGateIsWhatItsClausesSay(t *testing.T) {
	gates := map[string]struct {
		build func(g solve.Gates, c, x, y sat.Lit) sat.Lit
		want  func(c, x, y bool) bool
	}{
		"and": {
			func(g solve.Gates, _, x, y sat.Lit) sat.Lit { return g.And(x, y) },
			func(_, x, y bool) bool { return x && y },
		},
		"or": {
			func(g solve.Gates, _, x, y sat.Lit) sat.Lit { return g.Or(x, y) },
			func(_, x, y bool) bool { return x || y },
		},
		"xor": {
			func(g solve.Gates, _, x, y sat.Lit) sat.Lit { return g.Xor(x, y) },
			func(_, x, y bool) bool { return x != y },
		},
		"most": {
			func(g solve.Gates, c, x, y sat.Lit) sat.Lit { return g.Most(c, x, y) },
			func(c, x, y bool) bool { return c && x || c && y || x && y },
		},
		"mux": {
			func(g solve.Gates, c, x, y sat.Lit) sat.Lit { return g.Mux(c, x, y) },
			func(c, x, y bool) bool { return c && x || !c && y },
		},
	}
	const literals = 8 // of variables 0 to 3
	for name, gate := range gates {
		t.Run(name, func(t *testing.T) {
			for i := range sat.Lit(literals * literals * literals) {
				c, x, y := i/literals/literals, i/literals%literals, i%literals
				g := solve.NewGates()
				out := gate.build(g, c, x, y)
				again := gate.build(g, c, x, y)
				require.Equal(t, out, again, "the same gate is built once")
				eachValues(func(v values) {
					right := v.of(out) == gate.want(v.of(c), v.of(x), v.of(y))
					require.Equal(t, right, v.allow(g.Clauses()), "%s of %v, %v, %v is %v, with %v", name, c, x, y, out, v)
				})
			}
		})
	}
}

// eachValues visits every values where variable 0 is true, as it always is.
func eachValues(visit func(v values)) {
	for bits := range 1 << 4 {
		v := values{true}
		for i := range 4 {
			v[i+1] = bits>>i&1 == 1
		}
		visit(v)
	}
}
