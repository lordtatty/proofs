package symex_test

import (
	"fmt"
	"math/rand/v2"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// Terms that alike gives the same number must have the same value wherever the
// code is reached. This tries many small terms, so that a lot of them do.
func TestAlikeTermsAreEqual(t *testing.T) {
	t.Parallel()
	pairs, rearranged := 0, 0
	for seed := range uint64(300) {
		r := &randomAlike{Rand: rand.New(rand.NewPCG(seed, 0))}
		alike := symex.NewAlike(r.reach(), func() {})
		groups := map[int][]*term.Term{}
		for range 60 {
			for _, x := range []*term.Term{r.number(3), r.cond(2)} {
				id := alike(x)
				groups[id] = append(groups[id], x)
			}
		}
		envs := r.reached()
		for _, group := range groups {
			for _, x := range group[1:] {
				pairs++
				if x.String() != group[0].String() {
					rearranged++
				}
				for _, env := range envs {
					assert.Equal(t, term.Eval(group[0], env), term.Eval(x, env), "%v and %v, where %v and %v", group[0], x, r.where, env)
				}
			}
		}
	}
	assert.Greater(t, rearranged, 500, "of %d pairs", pairs)
}

// What looks like a sum may be the same as something that isn't one.
func TestAlikeTellsSumsFromTheRest(t *testing.T) {
	x, y, p := term.Var("x", term.BV(4)), term.Var("y", term.BV(4)), term.Var("p", term.Bool)
	xor := term.Ite(p, term.BvXor(x, y), term.BvXor(y, x))
	alike := symex.NewAlike(term.True(), func() {})
	assert.Equal(t, alike(term.BvXor(x, y)), alike(xor))
	assert.NotEqual(t, alike(term.Add(term.Add(x, y), term.Int(4, 1))), alike(term.Add(xor, term.Int(4, 1))))
}

func TestExactTermsAreWrittenTheSameWay(t *testing.T) {
	t.Parallel()
	exact, written := symex.NewExact(), map[int]string{}
	numbers := map[string]int{}
	r := &randomAlike{Rand: rand.New(rand.NewPCG(1, 0))}
	for range 5000 {
		for _, x := range []*term.Term{r.number(2), r.cond(2), term.Var("p", term.Bool), term.Var("p", term.BV(4)), term.Int(4, 1), term.Int(8, 1)} {
			id, text := exact(x), x.Sort().String()+x.String()
			if other, ok := written[id]; ok {
				assert.Equal(t, other, text)
			}
			if other, ok := numbers[text]; ok {
				assert.Equal(t, other, id, text)
			}
			written[id], numbers[text] = text, id
		}
	}
	assert.Greater(t, len(written), 1000)
}

// A condition may have the same parts in it more often than there is time for.
func TestLargeConditions(t *testing.T) {
	cond := term.Var("p", term.Bool)
	for i := range 200 {
		a, b := term.Var(fmt.Sprint("a", i), term.Bool), term.Var(fmt.Sprint("b", i), term.Bool)
		cond = term.And(term.Or(cond, a), term.Or(cond, b))
	}
	sum := term.Ite(cond, term.Int(8, 1), term.Var("x", term.BV(8)))
	exact := symex.NewExact()
	assert.NotEqual(t, exact(sum), exact(cond))
	assert.PanicsWithValue(t, "late", func() { symex.NewAlike(term.True(), func() { panic("late") })(sum) })
}

// randomAlike makes random terms out of a few parts.
type randomAlike struct {
	*rand.Rand
	where *term.Term
}

func (r *randomAlike) reach() *term.Term {
	r.where = term.True()
	if r.IntN(3) > 0 {
		r.where = r.cond(3)
	}
	return r.where
}

// reached returns values for the variables where r.where holds.
func (r *randomAlike) reached() []term.Env {
	var envs []term.Env
	for range 40 {
		env := term.Env{"x": r.Uint64N(16), "y": r.Uint64N(16), "p": r.Uint64N(2), "q": r.Uint64N(2)}
		if term.Eval(r.where, env) == 1 {
			envs = append(envs, env)
		}
	}
	return envs
}

func (r *randomAlike) cond(depth int) *term.Term {
	if depth == 0 {
		return []*term.Term{term.Var("p", term.Bool), term.Var("q", term.Bool), term.Slt(term.Var("x", term.BV(4)), term.Int(4, 1))}[r.IntN(3)]
	}
	switch r.IntN(6) {
	case 0:
		return term.And(r.cond(depth-1), r.cond(depth-1))
	case 1:
		return term.Or(r.cond(depth-1), r.cond(depth-1))
	case 2:
		return term.Not(r.cond(depth - 1))
	case 3:
		return term.Ite(r.cond(0), r.cond(depth-1), r.cond(depth-1))
	case 4:
		return term.Eq(r.number(1), r.number(1))
	}
	return r.cond(0)
}

func (r *randomAlike) number(depth int) *term.Term {
	if depth == 0 {
		return []*term.Term{term.Var("x", term.BV(4)), term.Var("y", term.BV(4)), term.Int(4, int64(r.IntN(3)))}[r.IntN(3)]
	}
	x, y := r.number(depth-1), r.number(depth-1)
	switch r.IntN(10) {
	case 0:
		return term.Sub(x, y)
	case 1:
		return term.Mul(x, y)
	case 2:
		return []func(a, b *term.Term) *term.Term{term.BvAnd, term.BvOr, term.BvXor}[r.IntN(3)](x, y)
	case 3, 4, 5:
		return term.Ite(r.cond(1), x, y)
	case 6:
		return r.number(0)
	}
	return term.Add(x, y)
}
