package sat_test

import (
	"math/rand"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/go-proof/internal/sat"
)

func newVars(s *sat.Solver, n int) []sat.Var {
	vs := make([]sat.Var, n)
	for i := range vs {
		vs[i] = s.NewVar()
	}
	return vs
}

func TestLit(t *testing.T) {
	v := sat.Var(3)
	assert.Equal(t, v, v.Pos().Var())
	assert.Equal(t, v, v.Neg().Var())
	assert.False(t, v.Pos().IsNeg())
	assert.True(t, v.Neg().IsNeg())
	assert.Equal(t, v.Neg(), v.Pos().Not())
	assert.Equal(t, v.Pos(), v.Neg().Not())
	assert.Equal(t, "x3", v.Pos().String())
	assert.Equal(t, "¬x3", v.Neg().String())
}

func TestEmptyProblemIsSatisfiable(t *testing.T) {
	assert.Equal(t, sat.Satisfiable, sat.New().Solve())
}

func TestEmptyClauseIsUnsatisfiable(t *testing.T) {
	s := sat.New()
	s.AddClause()
	assert.Equal(t, sat.Unsatisfiable, s.Solve())
}

func TestUnitClauses(t *testing.T) {
	s := sat.New()
	x := newVars(s, 2)
	s.AddClause(x[0].Pos())
	s.AddClause(x[1].Neg())
	require.Equal(t, sat.Satisfiable, s.Solve())
	assert.True(t, s.Value(x[0]))
	assert.False(t, s.Value(x[1]))
}

func TestContradiction(t *testing.T) {
	s := sat.New()
	x := s.NewVar()
	s.AddClause(x.Pos())
	s.AddClause(x.Neg())
	assert.Equal(t, sat.Unsatisfiable, s.Solve())
}

func TestTautologyAndDuplicatesAreHarmless(t *testing.T) {
	s := sat.New()
	x := newVars(s, 2)
	s.AddClause(x[0].Pos(), x[0].Neg())
	s.AddClause(x[1].Pos(), x[1].Pos())
	require.Equal(t, sat.Satisfiable, s.Solve())
	assert.True(t, s.Value(x[1]))
}

func TestNeedsBacktracking(t *testing.T) {
	// (a ∨ b) ∧ (¬a ∨ b) ∧ (a ∨ ¬b) ∧ (¬a ∨ c) forces a, b and c true.
	s := sat.New()
	x := newVars(s, 3)
	a, b, c := x[0], x[1], x[2]
	s.AddClause(a.Pos(), b.Pos())
	s.AddClause(a.Neg(), b.Pos())
	s.AddClause(a.Pos(), b.Neg())
	s.AddClause(a.Neg(), c.Pos())
	require.Equal(t, sat.Satisfiable, s.Solve())
	assert.True(t, s.Value(a))
	assert.True(t, s.Value(b))
	assert.True(t, s.Value(c))
}

func TestIncrementalClauses(t *testing.T) {
	s := sat.New()
	x := newVars(s, 2)
	s.AddClause(x[0].Pos(), x[1].Pos())
	require.Equal(t, sat.Satisfiable, s.Solve())

	s.AddClause(x[0].Neg())
	require.Equal(t, sat.Satisfiable, s.Solve())
	assert.False(t, s.Value(x[0]))
	assert.True(t, s.Value(x[1]))

	s.AddClause(x[1].Neg())
	assert.Equal(t, sat.Unsatisfiable, s.Solve())
}

func TestValueWithoutModelPanics(t *testing.T) {
	s := sat.New()
	x := s.NewVar()
	s.AddClause(x.Pos())
	s.AddClause(x.Neg())
	require.Equal(t, sat.Unsatisfiable, s.Solve())
	assert.Panics(t, func() { s.Value(x) })
}

func TestUnknownVariablePanics(t *testing.T) {
	assert.Panics(t, func() { sat.New().AddClause(sat.Var(0).Pos()) })
}

// Pigeonhole: n+1 pigeons can't sit in n holes, one per hole. Small cases
// are a classic hard-ish UNSAT benchmark that exercises clause learning.
func TestPigeonhole(t *testing.T) {
	for holes := 1; holes <= 7; holes++ {
		s := sat.New()
		pigeons := holes + 1
		in := make([][]sat.Var, pigeons)
		for p := range in {
			in[p] = newVars(s, holes)
			clause := make([]sat.Lit, holes)
			for h := range clause {
				clause[h] = in[p][h].Pos()
			}
			s.AddClause(clause...) // every pigeon sits somewhere
		}
		for h := 0; h < holes; h++ {
			for p := 0; p < pigeons; p++ {
				for q := p + 1; q < pigeons; q++ {
					s.AddClause(in[p][h].Neg(), in[q][h].Neg()) // no sharing
				}
			}
		}
		assert.Equal(t, sat.Unsatisfiable, s.Solve(), "%d holes", holes)
	}
}

// TestAgainstBruteForce solves thousands of random 3-SAT problems around
// the hardest clause/variable ratio, and checks every answer: a claimed
// model must satisfy every clause, and SAT/UNSAT must match an exhaustive
// search over all assignments.
func TestAgainstBruteForce(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	counts := map[sat.Result]int{}
	for iter := 0; iter < 3000; iter++ {
		n := 3 + rng.Intn(10)
		m := int(float64(n) * (3 + 2.5*rng.Float64()))
		clauses := make([][]sat.Lit, m)
		for i := range clauses {
			width := 2 + rng.Intn(2)
			for j := 0; j < width; j++ {
				v := sat.Var(rng.Intn(n))
				l := v.Pos()
				if rng.Intn(2) == 0 {
					l = v.Neg()
				}
				clauses[i] = append(clauses[i], l)
			}
		}

		s := sat.New()
		newVars(s, n)
		for _, c := range clauses {
			s.AddClause(c...)
		}
		got := s.Solve()
		counts[got]++

		want := sat.Unsatisfiable
		if bruteForce(n, clauses) {
			want = sat.Satisfiable
		}
		require.Equal(t, want, got, "iteration %d: %v", iter, clauses)

		if got == sat.Satisfiable {
			for _, c := range clauses {
				assert.True(t, satisfied(c, s.Value), "model breaks clause %v", c)
			}
		}
	}
	// Make sure the generator produced plenty of both answers.
	assert.Greater(t, counts[sat.Satisfiable], 300)
	assert.Greater(t, counts[sat.Unsatisfiable], 300)
	t.Logf("answers: %v", counts)
}

func satisfied(c []sat.Lit, value func(sat.Var) bool) bool {
	for _, l := range c {
		if value(l.Var()) != l.IsNeg() {
			return true
		}
	}
	return false
}

func bruteForce(n int, clauses [][]sat.Lit) bool {
	for bits := 0; bits < 1<<n; bits++ {
		value := func(v sat.Var) bool { return bits&(1<<v) != 0 }
		ok := true
		for _, c := range clauses {
			if !satisfied(c, value) {
				ok = false
				break
			}
		}
		if ok {
			return true
		}
	}
	return false
}

// TestLargerRandomModels checks that models found for bigger problems,
// too big to brute force, really satisfy every clause.
func TestLargerRandomModels(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	found := 0
	for iter := 0; iter < 50; iter++ {
		n := 150
		m := int(float64(n) * 4.0)
		clauses := make([][]sat.Lit, m)
		for i := range clauses {
			for j := 0; j < 3; j++ {
				v := sat.Var(rng.Intn(n))
				l := v.Pos()
				if rng.Intn(2) == 0 {
					l = v.Neg()
				}
				clauses[i] = append(clauses[i], l)
			}
		}
		s := sat.New()
		newVars(s, n)
		for _, c := range clauses {
			s.AddClause(c...)
		}
		if s.Solve() != sat.Satisfiable {
			continue
		}
		found++
		for _, c := range clauses {
			require.True(t, satisfied(c, s.Value), "iteration %d: model breaks clause %v", iter, c)
		}
	}
	assert.Greater(t, found, 10)
}

// TestSimplifyMakesEachPreferenceTrueIfEarlierOnesAllow compares with trying
// every assignment, on random problems.
func TestSimplifyMakesEachPreferenceTrueIfEarlierOnesAllow(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	const n = 8
	for iter := range 1000 {
		// given a problem with an answer, and some preferences
		clauses := make([][]sat.Lit, 20)
		for i := range clauses {
			for range 3 {
				clauses[i] = append(clauses[i], sat.Lit(rng.Intn(2*n)))
			}
		}
		s := sat.New()
		newVars(s, n)
		for _, c := range clauses {
			s.AddClause(c...)
		}
		if s.Solve() != sat.Satisfiable {
			continue
		}
		var prefer []sat.Lit
		for _, v := range rng.Perm(n)[:5] {
			prefer = append(prefer, sat.Lit(2*v+rng.Intn(2)))
		}

		// when simplifying the answer
		s.Simplify(prefer, 1000)

		// then no other answer suits the preferences better
		for _, c := range clauses {
			require.True(t, satisfied(c, s.Value), "iteration %d: model breaks clause %v", iter, c)
		}
		require.Equal(t, bestFit(n, clauses, prefer), fit(prefer, s.Value), "iteration %d", iter)
	}
}

// fit scores an assignment by which of prefer it makes true, where each
// counts for more than all those after it.
func fit(prefer []sat.Lit, value func(sat.Var) bool) int {
	score := 0
	for _, l := range prefer {
		score *= 2
		if satisfied([]sat.Lit{l}, value) {
			score++
		}
	}
	return score
}

func bestFit(n int, clauses [][]sat.Lit, prefer []sat.Lit) int {
	best := 0
	for bits := range 1 << n {
		value := func(v sat.Var) bool { return bits&(1<<v) != 0 }
		ok := true
		for _, c := range clauses {
			ok = ok && satisfied(c, value)
		}
		if ok {
			best = max(best, fit(prefer, value))
		}
	}
	return best
}

func TestSimplifyThatTakesTooLongKeepsTheAnswer(t *testing.T) {
	// given an answer, and a preference that can't be met
	s := sat.New()
	x, y, a, b := s.NewVar(), s.NewVar(), s.NewVar(), s.NewVar()
	clauses := [][]sat.Lit{{x.Neg(), y.Pos()}, {x.Neg(), y.Neg()}, {a.Pos(), b.Pos()}}
	for _, c := range clauses {
		s.AddClause(c...)
	}
	require.Equal(t, sat.Satisfiable, s.Solve())

	// when there is no time to work around it
	s.Simplify([]sat.Lit{x.Pos()}, 0)

	// then the answer still holds
	for _, c := range clauses {
		assert.True(t, satisfied(c, s.Value), "answer breaks clause %v", c)
	}
}
