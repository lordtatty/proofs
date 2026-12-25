package solve_test

import (
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/solve"
)

// values says which of the first variables are true.
type values [7]bool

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

// gate is how to build a gate, and what it should do.
type gate struct {
	build func(g solve.Gates, c, x, y sat.Lit) sat.Lit
	want  func(c, x, y bool) bool
}

var gates = map[string]gate{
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

// TestGateIsWhatItsClausesSay tries each gate on every choice of inputs, which
// may repeat, be constant or be negated, and with every value of the variables.
// The clauses must allow just those where the output is right: allowing more
// would give wrong counterexamples, and allowing fewer would hide real ones.
func TestGateIsWhatItsClausesSay(t *testing.T) {
	const literals = 8 // of variables 0 to 3
	for name, gate := range gates {
		t.Run(name, func(t *testing.T) {
			for i := range sat.Lit(literals * literals * literals) {
				c, x, y := i/literals/literals, i/literals%literals, i%literals
				g := solve.NewGates()
				out := gate.build(g, c, x, y)
				again := gate.build(g, c, x, y)
				require.Equal(t, out, again, "the same gate is built once")
				eachValues(4, func(v values) {
					right := v.of(out) == gate.want(v.of(c), v.of(x), v.of(y))
					require.Equal(t, right, v.allow(g.Clauses()), "%s of %v, %v, %v is %v, with %v", name, c, x, y, out, v)
				})
			}
		})
	}
}

// TestGateOnAGateIsWhatItsClausesSay tries each gate on another's output, with that output
// left open or asserted to be true or false. A gate that is simpler for what is known of its
// inputs must still allow just what is right.
func TestGateOnAGateIsWhatItsClausesSay(t *testing.T) {
	t.Parallel()
	const literals = 10 // of variables 0 to 3, and the first gate's output
	for _, inner := range []string{"and", "or", "xor", "most"} {
		for outer, gate := range gates {
			t.Run(outer+" of "+inner, func(t *testing.T) {
				t.Parallel()
				for i := range 3 * literals * literals * literals {
					l := func(i int) sat.Lit { return sat.Lit(i % literals) }
					c, x, y := l(i/literals/literals), l(i/literals), l(i)
					g := solve.NewGates()
					first := gates[inner].build(g, 2, 4, 7) // variables 1 and 2, and the opposite of 3
					asserted := i / literals / literals / literals
					if asserted > 0 {
						g.Assert(first ^ sat.Lit(asserted-1))
					}
					out := gate.build(g, c, x, y)
					clauses := g.Clauses()
					eachValues(g.Variables()-1, func(v values) {
						right := v.of(first) == gates[inner].want(v.of(2), v.of(4), v.of(7)) &&
							v.of(out) == gate.want(v.of(c), v.of(x), v.of(y)) &&
							(asserted == 0 || v.of(first) == (asserted == 1))
						if v.allow(clauses) != right {
							require.Failf(t, "wrong clauses", "%s of %v, %v, %v is %v, with %v, asserted %d", outer, c, x, y, out, v, asserted)
						}
					})
				}
			})
		}
	}
}

// eachValues visits every values of variables 1 to n where variable 0 is true, as it always
// is, and the rest are false.
func eachValues(n int, visit func(v values)) {
	for bits := range 1 << n {
		v := values{true}
		for i := range n {
			v[i+1] = bits>>i&1 == 1
		}
		visit(v)
	}
}
