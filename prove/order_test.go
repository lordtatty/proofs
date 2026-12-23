package prove_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type tally struct {
	n     int
	inner *tally
	list  []int
}

func (c *tally) next() int { c.n++; return 0 }

// team has a tally that can be swapped for another.
type team struct{ *tally }

func (c tally) plus(m int) int { return c.n + m }

func first(a, _ int) int { return a }

func readAndNext(c *tally) (int, int) { return c.n, c.next() }

// Each property is only true if Go reads a variable before a call in the same
// statement changes it. Go doesn't promise that, and most fail when run.
func TestPropertyThatDependsOnWhenAVariableIsReadIsNotProved(t *testing.T) {
	for name, proof := range map[string]func(testing.TB){
		"captured variable": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return 0 }
				return x+change() == a
			})
		},
		"field": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				c := &tally{n: a}
				return c.n+c.next() == a
			})
		},
		"field behind a field": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				c := tally{inner: &tally{n: a}}
				return c.inner.n+c.inner.next() == a
			})
		},
		"pointer": func(t testing.TB) {
			prove.ForAll(t, func(p *int) bool {
				prove.Given(p != nil)
				was := *p
				change := func() int { *p++; return 0 }
				return *p+change() == was
			})
		},
		"element": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				s := []int{a}
				change := func() int { s[0]++; return 0 }
				return s[0]+change() == a
			})
		},
		"entry of a map": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				m := map[int]int{0: a}
				change := func() int { m[0]++; return 0 }
				return m[0]+change() == a
			})
		},
		"size of a map": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				m := map[int]int{}
				change := func() int { m[a] = 1; return 0 }
				return len(m)+change() == 0
			})
		},
		"bytes made a string": func(t testing.TB) {
			prove.ForAll(t, func(int) bool {
				b := []byte("a")
				change := func() string { b[0] = 'b'; return "" }
				return string(b)+change() == "a"
			})
		},
		"argument": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return 0 }
				return first(x, change()) == a
			})
		},
		"receiver": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				c := &tally{n: a}
				return c.plus(c.next()) == a
			})
		},
		"receiver of a promoted method": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := team{&tally{n: a}}
				change := func() int { x.tally = &tally{n: a + 1}; return 0 }
				return x.plus(change()) == a
			})
		},
		"promoted field": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := team{&tally{n: a}}
				change := func() int { x.tally = &tally{n: a + 1}; return 0 }
				return x.n+change() == a
			})
		},
		"result": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				was, _ := readAndNext(&tally{n: a})
				return was == a
			})
		},
		"element of a literal": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return 0 }
				return []int{x, change()}[0] == a
			})
		},
		"field of a literal": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() []int { x++; return nil }
				c := tally{n: x, list: change()}
				return c.n == a
			})
		},
		"value assigned": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return 0 }
				was, _ := x, change()
				return was == a
			})
		},
		"value declared": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return 0 }
				var was, _ = x, change()
				return was == a
			})
		},
		"index assigned to": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				s, i := []int{a, a}, 0
				change := func() int { i++; return a + 1 }
				s[i] = change()
				return s[0] == a+1
			})
		},
		"pointer assigned through": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				c := &tally{}
				was := c
				change := func() int { c = &tally{}; return a }
				c.n = change()
				return was.n == a
			})
		},
		"slice appended to": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				var s []int
				change := func() int { s = []int{a}; return a }
				s = append(s, change())
				return len(s) == 1
			})
		},
		"converted": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() uint8 { x++; return 0 }
				return uint8(x)+change() == uint8(a)
			})
		},
		"only read for some inputs": func(t testing.TB) {
			prove.ForAll(t, func(_ int, ok bool) bool {
				x := true
				change := func() bool { x = false; return true }
				got := [2]bool{ok && x, change()}
				return got[0] == ok
			})
		},
		"in a loop over a function": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return 0 }
				once := func(yield func() bool) { yield() }
				for range once {
					if x+change() != a {
						return false
					}
				}
				return true
			})
		},
		"in a condition": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return a }
				if x != change() {
					a = 1
				}
				return a != 1
			})
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			proof(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Regexp(t, `^cannot prove: order_test\.go:\d+:\d+: the result depends on whether Go reads .* before or after a call in the same statement changes it, which Go doesn't promise, for example with .*; do one of them in a statement of its own first$`, r.errors[0])
			}
		})
	}
}

func TestOrderThatGoPromisesIsProved(t *testing.T) {
	for name, proof := range map[string]func(testing.TB){
		"calls run in order": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				read := func() int { return x }
				change := func() int { x++; return 0 }
				return read()+change() == a
			})
		},
		"an earlier call has its arguments": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return 0 }
				return first(x, 0)+change() == a
			})
		},
		"an earlier method has its receiver": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				c := &tally{n: a}
				return c.plus(0)+c.next() == a
			})
		},
		"the left of && comes first": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() bool { x++; return true }
				return x == a && change()
			})
		},
		"a statement of its own": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; return 0 }
				was := x
				return was+change() == a
			})
		},
		"a call that changes something else": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				c := &tally{n: a, inner: &tally{}}
				return c.n+c.inner.next() == a
			})
		},
		"a call that puts back what it changes": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x++; x--; return 0 }
				return x+change() == a
			})
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			proof(r)
			assert.Equal(t, []string{"proved for all inputs"}, r.logs)
			assert.Empty(t, r.errors)
		})
	}
}

func TestCheckThatDependsOnWhenAVariableIsReadIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a int) {
		c := &tally{n: a}
		prove.Check(c.n+c.next() == a)
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "the result depends on whether Go reads c.n before or after a call")
	}
}
