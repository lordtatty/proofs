package solve

import (
	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/term"
)

// Gates builds logic gates for tests, over three unknowns: the variables 1, 2
// and 3. Variable 0 is always true.
type Gates struct{ b *blaster }

// NewGates returns Gates with none built.
func NewGates() Gates {
	b := newBlaster()
	b.notes = true
	b.unknown(3)
	return Gates{b}
}

// And is blaster.and.
func (g Gates) And(x, y sat.Lit) sat.Lit { return g.b.and(x, y) }

// Or is blaster.or.
func (g Gates) Or(x, y sat.Lit) sat.Lit { return g.b.or(x, y) }

// Xor is blaster.xor.
func (g Gates) Xor(x, y sat.Lit) sat.Lit { return g.b.xor(x, y) }

// Mux is blaster.mux.
func (g Gates) Mux(c, x, y sat.Lit) sat.Lit { return g.b.mux(c, x, y) }

// Most is blaster.most.
func (g Gates) Most(x, y, z sat.Lit) sat.Lit { return g.b.most(x, y, z) }

// Assert is blaster.assert.
func (g Gates) Assert(l sat.Lit) { g.b.assert(l) }

// Variables returns how many variables there are.
func (g Gates) Variables() int { return len(g.b.made) }

// Clauses returns what the solver has been told of the gates built.
func (g Gates) Clauses() [][]sat.Lit {
	given, _ := g.b.s.Steps()
	return given
}

// RuleOut makes q say that t can't be true, whether or not that is right.
func (q *Questions) RuleOut(t *term.Term) {
	r := q.rounds[len(q.rounds)-1]
	r.ruledOut = append(r.ruledOut, r.b.blast(t)[0])
}
