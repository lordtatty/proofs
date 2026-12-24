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

func sum(a [2]int, b int) int { return a[0] + a[1] + b }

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
		"slice turned into an array": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				list := []int{a, 1}
				change := func() int { list[0]++; return 0 }
				return sum([2]int(list), change()) == a+1
			})
		},
		"slice turned into an array through a pointer": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				list := []int{a, 1}
				change := func() int { list[0]++; return 0 }
				return sum(*(*[2]int)(list), change()) == a+1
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
		"variable added to": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x = 5; return 1 }
				x += change()
				return x == 6
			})
		},
		"variable shifted": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				x := a
				change := func() int { x = 5; return 1 }
				x <<= change()
				return x == 10
			})
		},
		"text added to": func(t testing.TB) {
			prove.ForAll(t, func(a string) bool {
				x := a
				change := func() string { x = "b"; return "c" }
				x += change()
				return x == "bc"
			})
		},
		"field added to": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				c := tally{n: a}
				change := func() int { c.n = 5; return 1 }
				c.n += change()
				return c.n == 6
			})
		},
		"field of a field added to": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				var c struct{ in tally }
				c.in.n = a
				change := func() int { c.in.n = 5; return 1 }
				c.in.n += change()
				return c.in.n == 6
			})
		},
		"pointer added through": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				p := &a
				change := func() int { a = 5; return 1 }
				*p += change()
				return a == 6
			})
		},
		"element added to": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				s := []int{a}
				change := func() int { s[0] = 5; return 1 }
				s[0] += change()
				return s[0] == 6
			})
		},
		"element of an array added to": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				s := [2]int{a}
				change := func() int { s[0] = 5; return 1 }
				s[0] += change()
				return s[0] == 6
			})
		},
		"entry added to": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				m := map[int]int{0: a}
				change := func() int { m[0] = 5; return 1 }
				m[0] += change()
				return m[0] == 6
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
		"adding what a call that changes something else gives": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				c := &tally{list: []int{a, 1}, inner: &tally{}}
				c.n += c.inner.next()
				c.list[0] += c.inner.next()
				c.list[1] += c.next()
				return c.n == 1 && c.list[0] == a && c.list[1] == 1 && c.inner.n == 2
			})
		},
		"a slice turned into an array, and a call that changes the rest of it": func(t testing.TB) {
			prove.ForAll(t, func(a int) bool {
				list := []int{a, 1, 2}
				change := func() int { list[2]++; return 0 }
				return sum([2]int(list), change()) == a+1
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

// oneAndNext reads past the end of a list for most i, in the same statement as
// a call, and returns how many calls had been made by the time it panicked.
func oneAndNext(i int) (calls int) {
	c := &tally{list: []int{1}}
	defer func() {
		_ = recover()
		calls = c.n
	}()
	_ = c.list[i] + c.next()
	return 0
}

func oneThenNext(i int) (calls int) {
	c := &tally{list: []int{1}}
	defer func() {
		_ = recover()
		calls = c.n
	}()
	one := c.list[i]
	_ = first(c.list[i], one) + c.list[i+c.next()]
	return 0
}

func TestRecoveringFromAPanicThatMayComeAfterACallIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(i int) bool { return i == 0 || oneAndNext(i) == 0 }) // the call comes first when run
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: order_test\.go:\d+:\d+: Go doesn't promise whether a panic \(index out of range\) comes before or after a call in the same statement, for example with i = .*; do one of them in a statement of its own first$`, r.errors[0])
	}
}

func TestRecoveringFromAPanicThatComesBeforeACallIsProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(i int) bool { return i == 0 || oneThenNext(i) == 0 })
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestPanicThatACallPreventsIsNotReportedAsOne(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(a int) bool {
		s, i := []int{a}, 1
		change := func() int { i = 0; return 0 }
		return s[i]+change() == a // Go's compiler reads i after the call
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "cannot prove: ")
		assert.Contains(t, r.errors[0], "Go doesn't promise whether a panic (index out of range) comes before or after a call")
	}
}
