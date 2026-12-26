package prove_test

import (
	"math"
	"slices"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

// channelIfZero uses a channel, which proofs don't support, if x is zero.
func channelIfZero(x int) int {
	if x == 0 {
		return cap(make(chan int, 1))
	}
	return x
}

// alwaysUnsupported can't be translated, whatever it is given.
func alwaysUnsupported() int { return cap(make(chan int, 1)) }

func deferred(x int) (n int) {
	defer func() { n = channelIfZero(x) }()
	return 7
}

func afterPanic(x int) (n int) {
	defer func() {
		if recover() != nil {
			n = -1
		}
	}()
	if x == 0 {
		panic("zero")
	}
	return channelIfZero(x)
}

func inGoroutines(x, y int) int {
	var wg sync.WaitGroup
	var a, b int
	wg.Go(func() { a = channelIfZero(x) })
	wg.Go(func() { b = channelIfZero(y) })
	wg.Wait()
	return a ^ b
}

func sortedByChannels(xs []int) []int {
	xs = slices.Clone(xs)
	slices.SortFunc(xs, func(a, b int) int {
		if channelIfZero(a) < channelIfZero(b) {
			return -1
		}
		return 1
	})
	return xs
}

func TestUnsupportedCodeThatNoInputReaches(t *testing.T) {
	for name, prove := range map[string]func(*testing.T){
		"in the property": func(t *testing.T) {
			prove.ForAll(t, func(x int) {
				prove.Given(x != 0)
				got := x
				if x == 0 {
					got = cap(make(chan int, 1))
				}
				prove.Check(got == x)
			})
		},
		"in a call": func(t *testing.T) {
			prove.ForAll(t, func(x int) {
				prove.Given(x != 0)
				prove.Check(channelIfZero(x) == x)
			})
		},
		"a function that is never supported": func(t *testing.T) {
			prove.ForAll(t, func(x int) {
				prove.Given(x > 3)
				if x <= 3 {
					x += alwaysUnsupported()
				}
				prove.Check(x > 3)
			})
		},
		"when a sum rules it out": func(t *testing.T) {
			prove.ForAll(t, func(x, y int8) {
				prove.Given(x > 0 && y > 0)
				prove.Check(channelIfZero(int(x)+int(y)) >= 2)
			})
		},
		"in a loop": func(t *testing.T) {
			prove.ForAll(t, func(xs []int8) {
				prove.Given(len(xs) <= 3 && !slices.Contains(xs, 0))
				for _, x := range xs {
					prove.Check(channelIfZero(int(x)) == int(x))
				}
			})
		},
		"in a deferred function": func(t *testing.T) {
			prove.ForAll(t, func(x int) {
				prove.Given(x != 0)
				prove.Check(deferred(x) == x)
			})
		},
		"after a panic": func(t *testing.T) {
			prove.ForAll(t, func(x int) {
				got := afterPanic(x)
				prove.Check(x != 0 && got == x || x == 0 && got == -1)
			})
		},
		"in goroutines": func(t *testing.T) {
			prove.ForAll(t, func(x, y int) {
				prove.Given(x != 0 && y != 0)
				prove.Check(inGoroutines(x, y) == x^y)
			})
		},
		"in a function given to sort.Slice": func(t *testing.T) {
			prove.ForAll(t, func(xs []int) {
				prove.Given(len(xs) <= 3 && !slices.Contains(xs, 0))
				sort.Slice(xs, func(i, j int) bool { return channelIfZero(xs[i]) < channelIfZero(xs[j]) })
				prove.Check(len(xs) < 2 || xs[0] <= xs[1])
			})
		},
	} {
		t.Run(name, prove)
	}
}

func TestUnsupportedCodeThatSomeInputReaches(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) { prove.Check(channelIfZero(x) != 0) })
	prove.ForAll(r, func(x int) { // rules out all but one
		prove.Given(x != 1)
		prove.Check(channelIfZero(x) != 1)
	})
	prove.ForAll(r, func(x int) { // too late
		got := channelIfZero(x)
		prove.Given(x != 0)
		prove.Check(got == x)
	})
	prove.ForAll(r, func(x, y int) {
		prove.Given(x != 0)
		prove.Check(inGoroutines(x, y) == x^y)
	})
	prove.ForAll(r, func(x int) {
		prove.Given(x != 1)
		prove.Check(deferred(x) == x)
	})
	prove.ForAll(r, func(xs []int) {
		prove.Given(len(xs) <= 2)
		prove.Check(len(sortedByChannels(xs)) == len(xs))
	})

	require.Len(t, r.errors, 6)
	for _, e := range r.errors {
		assert.Contains(t, e, "unsupported: channels")
	}
}

// Code that isn't followed must not hide what else is wrong.
func TestRulesBesideUnsupportedCodeThatNoInputReaches(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) {
		prove.Given(x != 0)
		prove.Check(channelIfZero(x) != 5)
	})
	prove.ForAll(r, func(x int) {
		prove.Given(x != 0)
		if x == 0 {
			x = alwaysUnsupported()
			prove.Check(x == 1)
		}
	})

	require.Len(t, r.errors, 2)
	assert.Contains(t, r.errors[0], "fails when x = 5")
	assert.Contains(t, r.errors[1], "cannot prove")
}

func TestUnsupportedCodeThatOnlyLongInputsReach(t *testing.T) {
	short := func(s string) {
		n := len(s)
		if n > 4 {
			n += alwaysUnsupported()
		}
		prove.Check(n == len(s))
	}

	r := newRecorder(t)
	prove.ForAll(r, short, prove.MaxLength(4))
	require.Empty(t, r.errors)
	assert.Contains(t, strings.Join(r.logs, "\n"), "proved for all inputs up to length 4")

	prove.ForAll(r, short, prove.MaxLength(5))
	prove.ForAll(r, short)
	prove.ForAll(r, func(s string) { // which reaches it past the default length
		n := 0
		if len(s) > 8 {
			n = alwaysUnsupported()
		}
		prove.Check(n == 0)
	})
	require.Len(t, r.errors, 3)
	assert.Contains(t, r.errors[0], "unsupported: channels")
	assert.Contains(t, r.errors[1], "unsupported: channels")
	assert.Contains(t, r.errors[2], "string s may have more than 8 bytes; say how long to cover with prove.MaxLength")
}

// inTurn has b set by a goroutine that needs a channel if another has gone first.
func inTurn() int {
	var mu sync.Mutex
	var wg sync.WaitGroup
	a, b := 1, 0
	wg.Go(func() {
		mu.Lock()
		defer mu.Unlock()
		b = channelIfZero(a)
	})
	wg.Go(func() {
		mu.Lock()
		defer mu.Unlock()
		a = 0
	})
	wg.Wait()
	return b
}

func TestUnsupportedCodeReachedInAnotherOrder(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) { prove.Check(inTurn() == 1) })

	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "unsupported: channels")
}

// changing is a variable that proofs can't use, as more than one place changes it.
var changing = 1

func change(to int) { changing = to }

func TestUnsupportedVariableThatOnlySomeCodeReaches(t *testing.T) {
	change(1)
	r := newRecorder(t)
	prove.ForAll(r, func(x int) {
		prove.Given(x != 0)
		if x == 0 {
			x = changing
		}
		prove.Check(x+changing > x || x == math.MaxInt)
	})

	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "package-level variable changing, which other code may change")
}

// Giving up on a function halfway through following what calls it must leave the rest as it
// was. Proofs give up on these at once, as goto enters a loop in two places.
func TestRestOfCodeBesideAFunctionThatNoInputReaches(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int, xs []int) {
		prove.Given(x != 0)
		if x == 7 {
			panic("seven")
		}
		if x == 0 {
			sort.Slice(xs, func(i, j int) bool {
				if i > j {
					goto second
				}
			first:
				i++
			second:
				j++
				if i < j {
					goto first
				}
				return true
			})
		}
	}, prove.MaxLength(2))
	prove.ForAll(r, func(x int) {
		prove.Given(x != 0)
		var wg sync.WaitGroup
		total := 0
		wg.Go(func() { total++ })
		if x == 0 {
			wg.Go(func() {
				i, j := x, 1
				if i > j {
					goto second
				}
			first:
				i++
			second:
				j++
				if i < j {
					goto first
				}
			})
		}
		total++
		wg.Wait()
		prove.Check(total == 2)
	})

	require.Len(t, r.errors, 2)
	assert.Contains(t, r.errors[0], "panics with x = 7")
	assert.Contains(t, r.errors[1], "cannot prove")
	assert.NotContains(t, r.errors[1], "unsupported")
}
