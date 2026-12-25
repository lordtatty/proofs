package prove_test

import (
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type step struct {
	Cost uint8
	Next *step
}

type branch struct {
	Key         int8
	Left, Right *branch
}

type (
	room struct{ Exit *door }
	door struct{ To *room }
)

type loop *loop

type ring [2]*ring

// ends reports whether there are at most most steps from s on.
func ends(s *step, most int) bool {
	for range most {
		if s == nil {
			return true
		}
		s = s.Next
	}
	return s == nil
}

func countSteps(s *step) int {
	n := 0
	for ; s != nil; s = s.Next {
		n++
	}
	return n
}

func reversed(s *step) *step {
	var before *step
	for s != nil {
		s.Next, before, s = before, s, s.Next
	}
	return before
}

func isShallow(b *branch, most int) bool {
	return b == nil || most > 0 && isShallow(b.Left, most-1) && isShallow(b.Right, most-1)
}

func add(b *branch, key int8) *branch {
	switch {
	case b == nil:
		return &branch{Key: key}
	case key < b.Key:
		b.Left = add(b.Left, key)
	case key > b.Key:
		b.Right = add(b.Right, key)
	}
	return b
}

func has(b *branch, key int8) bool {
	for b != nil && b.Key != key {
		if key < b.Key {
			b = b.Left
		} else {
			b = b.Right
		}
	}
	return b != nil
}

func TestRulesAboutChainsAreProved(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"reversing a list keeps its length": func(t testing.TB) {
			prove.ForAll(t, func(s *step) {
				prove.Given(ends(s, 5))
				before := countSteps(s)
				prove.Check(countSteps(reversed(s)) == before)
			})
		},
		"a tree has what is added to it": func(t testing.TB) {
			prove.ForAll(t, func(b *branch, key int8) {
				prove.Given(isShallow(b, 2))
				prove.Check(has(add(b, key), key))
			}, prove.MaxLength(2))
		},
	})
	r := newRecorder(t)
	prove.ForAll(r, func(s *step) {
		if s != nil && s.Next != nil && s.Next != s {
			before := s.Cost
			s.Next.Cost++
			prove.Check(s.Cost == before)
		}
	}, prove.MaxLength(3))
	prove.Same(r, func(s *step) bool { return s != nil && s.Next == s }, func(s *step) bool { return s != nil && s == s.Next }, prove.MaxLength(2))
	assert.Equal(t, []string{"proved for all inputs up to length 3", "proved for all inputs up to length 2"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestRulesThatSomeChainBreaks(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		"counterexample: s = &{Next:s}": func(t testing.TB) {
			prove.ForAll(t, func(s *step) bool { return s == nil || s.Next != s }, prove.MaxLength(2))
		},
		"counterexample: s = &{Next:&{Next:s}}": func(t testing.TB) {
			prove.ForAll(t, func(s *step) bool {
				return s == nil || s.Next == nil || s.Next == s || s.Next.Next != s
			}, prove.MaxLength(2))
		},
		"counterexample: a = &{Next:&{Next:a}}, b = a.Next": func(t testing.TB) {
			prove.ForAll(t, func(a, b *step) bool {
				return a == nil || b == nil || a == b || a.Next != b || b.Next != a
			}, prove.MaxLength(2))
		},
		"counterexample: b = &{Left:&{Left:b.Left Right:b.Left} Right:b.Left}": func(t testing.TB) {
			prove.ForAll(t, func(b *branch) bool { return b == nil || b.Left == nil || b.Left != b.Right }, prove.MaxLength(2))
		},
		"counterexample: r = &{Exit:&{To:r}}": func(t testing.TB) {
			prove.ForAll(t, func(r *room) bool { return r == nil || r.Exit == nil || r.Exit.To != r }, prove.MaxLength(2))
		},
		"counterexample: r = &[&[(*r)[0] (*r)[0]] (*r)[0]]": func(t testing.TB) {
			prove.ForAll(t, func(r *ring) bool { return r == nil || r[0] == nil || r[0] == r || r[0] != r[1] }, prove.MaxLength(2))
		},
		"counterexample: l = &l": func(t testing.TB) {
			prove.ForAll(t, func(l loop) bool { return l == nil || *l != l }, prove.MaxLength(2))
		},
		"counterexample: s = &{Next:&{Next:&{}}}": func(t testing.TB) {
			prove.ForAll(t, func(s *step) bool { return !ends(s, 3) || ends(s, 2) }, prove.MaxLength(3))
		},
		"loop runs more than 16 times, for example with s = ": func(t testing.TB) {
			prove.ForAll(t, func(s *step) bool { return countSteps(s) >= 0 }, prove.MaxLength(3))
		},
	})
}

func TestChainsLongerThanAreCovered(t *testing.T) {
	t.Parallel()
	const tooLong = "an input may have more than 8 of prove_test.step in a row, each leading to the next; say how long to cover with prove.MaxLength, or limit the length with prove.Given"
	findsAll(t, map[string]func(testing.TB){
		tooLong: func(t testing.TB) {
			prove.ForAll(t, func(s *step) bool { return s == nil || s.Next == nil || s.Next.Cost|1 != 0 })
		},
		tooLong[:len(tooLong)-1]: func(t testing.TB) {
			// Only a chain longer than is covered breaks this.
			prove.ForAll(t, func(s *step) bool {
				prove.Given(ends(s, 1) || ends(s, 10) && !ends(s, 9))
				return ends(s, 1)
			})
		},
		"counterexample: s = &{Next:&{": func(t testing.TB) {
			prove.ForAll(t, func(s *step) bool {
				prove.Given(ends(s, 1) || ends(s, 10) && !ends(s, 9))
				return ends(s, 1)
			}, prove.MaxLength(10))
		},
	})
}

func TestTreeTooBigToCoverStopsInTime(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(b *branch) bool { return b == nil || b.Left != b.Right || b.Left == b.Right }, prove.MaxLength(20), prove.Timeout(100*time.Millisecond))
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "gave up after 0.1 s")
	}
}
