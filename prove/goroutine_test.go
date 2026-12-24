package prove_test

import (
	"context"
	"errors"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/sync/errgroup"

	"github.com/lordtatty/proofs/prove"
)

var errNoPrice = errors.New("missing")

type prices interface {
	Price(ctx context.Context, id int) (int, error)
}

// shop is a stand-in for prices that doesn't have the price of missing.
type shop struct {
	prices  map[int]int
	missing int
}

func (s shop) Price(_ context.Context, id int) (int, error) {
	if id == s.missing {
		return 0, errNoPrice
	}
	return s.prices[id], nil
}

// allPrices asks for several prices at once.
func allPrices(ctx context.Context, from prices, ids []int) ([]int, error) {
	g, ctx := errgroup.WithContext(ctx)
	g.SetLimit(4)
	out := make([]int, len(ids))
	for i, id := range ids {
		g.Go(func() error {
			p, err := from.Price(ctx, id)
			if err != nil {
				return err
			}
			out[i] = p
			return nil
		})
	}
	if err := g.Wait(); err != nil {
		return nil, err //nolint:wrapcheck // like most code that uses errgroup
	}
	return out, nil
}

func TestFetchingAtTheSameTime(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(ids []int, listed map[int]int, missing int) {
		got, err := allPrices(context.Background(), shop{listed, missing}, ids)
		if err != nil {
			prove.Check(errors.Is(err, errNoPrice))
			prove.Check(got == nil)
			return
		}
		prove.Check(len(got) == len(ids))
		for i, id := range ids {
			prove.Check(id != missing)
			prove.Check(got[i] == listed[id])
		}
	}, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestFetchingAtTheSameTimeWithAMistake(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(ids []int, listed map[int]int, missing int) {
		got, err := allPrices(context.Background(), shop{listed, missing}, ids)
		prove.Check(err == nil)
		_ = got
	}, prove.MaxLength(2))
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "ids = [0]")
	assert.Contains(t, r.errors[0], "missing = 0")
}

type crew struct {
	wg    sync.WaitGroup
	parts [2]int
}

func (c *crew) set(i, x int) {
	defer c.wg.Done()
	c.parts[i] = x
}

func expect(wg *sync.WaitGroup, more int) { wg.Add(more) }

func doubledSum(xs []int) (sum int) {
	var wg sync.WaitGroup
	parts := make([]int, len(xs))
	for i := range xs {
		wg.Add(1)
		go func() {
			defer wg.Done()
			parts[i] = xs[i] * 2
		}()
	}
	wg.Wait()
	for _, p := range parts {
		sum += p
	}
	return sum
}

func TestWaitingForGoroutines(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(xs []int) {
		sum := 0
		for _, x := range xs {
			sum += 2 * x
		}
		prove.Check(doubledSum(xs) == sum)
	}, prove.MaxLength(4))
	prove.ForAll(r, func(x int) {
		var c crew
		for i := range c.parts {
			c.wg.Add(1)
			go c.set(i, x+i)
		}
		c.wg.Wait()
		prove.Check(c.parts == [2]int{x, x + 1})
	})
	prove.ForAll(r, func(xs []int) { // each has a slice of its own
		var wg sync.WaitGroup
		var above, below []int
		wg.Go(func() {
			for _, x := range xs {
				if x > 0 {
					above = append(above, x)
				}
			}
		})
		wg.Go(func() {
			for _, x := range xs {
				if x <= 0 {
					below = append(below, x)
				}
			}
		})
		wg.Wait()
		prove.Check(len(above)+len(below) == len(xs))
	}, prove.MaxLength(3))
	prove.ForAll(r, func(x int) { // one goroutine waits for another
		var first, second sync.WaitGroup
		n, m := 0, 0
		first.Go(func() { n = x })
		second.Go(func() { first.Wait(); m = n + 1 })
		second.Wait()
		first.Wait()
		prove.Check(n == x && m == x+1)
	})
	prove.ForAll(r, func(i, j uint8, x int) {
		prove.Given(i < 3 && j < 3 && i != j)
		var wg sync.WaitGroup
		var a [3]int
		wg.Go(func() { a[i] = x })
		wg.Go(func() { a[j] = x + 1 })
		wg.Wait()
		prove.Check(a[i] == x && a[j] == x+1)
	})
	assert.Len(t, r.logs, 5)
	assert.Empty(t, r.errors)
}

func plainDoubledSum(xs []int) (sum int) {
	for _, x := range xs {
		sum += 2 * x
	}
	return sum
}

func doubledSumUnwaited(xs []int) (sum int) {
	for _, x := range xs {
		go func() { sum += 2 * x }()
	}
	return sum
}

func TestSameAsWithoutGoroutines(t *testing.T) {
	r := newRecorder(t)
	prove.Same(r, plainDoubledSum, doubledSum, prove.MaxLength(4))
	assert.Equal(t, []string{"proved for all inputs up to length 4"}, r.logs)
	assert.Empty(t, r.errors)
	prove.Same(r, plainDoubledSum, doubledSumUnwaited, prove.MaxLength(1))
	assert.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "cannot prove: ")
}

func TestContextOfAGroupMayEndAtAnyTime(t *testing.T) {
	r := newRecorder(t)
	start := func(x int, fails bool) (n int, err error) {
		g, ctx := errgroup.WithContext(context.Background())
		g.Go(func() error {
			if fails {
				return errNoPrice
			}
			return nil
		})
		g.Go(func() error {
			if ctx.Err() != nil {
				return ctx.Err() // it can't be nil again
			}
			n = x
			return nil
		})
		err = g.Wait()
		return n, err //nolint:wrapcheck // the test compares it
	}
	prove.ForAll(r, func(x int, fails bool) {
		n, err := start(x, fails)
		if err == nil {
			prove.Check(!fails)
			prove.Check(n == x)
		}
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	prove.ForAll(r, func(x int, fails bool) {
		n, _ := start(x, fails)
		prove.Check(n == x) // Go nearly always does this, but doesn't promise to
	})
	assert.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "cannot prove")
}

type tray struct{ Cups, Plates int }

var trayPrices = [4]int{3, 1, 4, 1}

// A pointer in the inputs may point inside something else, so a goroutine that
// uses one may be using what the code around it does.
func TestGoroutinesThatUsePointersInsideOtherInputs(t *testing.T) {
	r := newRecorder(t)
	addsOne := func(p *int) func() error { return func() error { *p++; return nil } }
	prove.ForAll(r, func(on *tray, p *int) { // p may be &on.Cups
		prove.Given(on != nil && p != nil)
		var g errgroup.Group
		g.Go(addsOne(p))
		_ = on.Cups
		_ = g.Wait()
		prove.Check(on.Cups == on.Cups+0)
	})
	prove.ForAll(r, func(p *int, i uint8) { // p may be &trayPrices[0]
		prove.Given(p != nil)
		var g errgroup.Group
		total := 0
		g.Go(func() error { total = trayPrices[i%4]; return nil })
		*p = 5
		_ = g.Wait()
		prove.Check(total > 0)
	})
	prove.ForAll(r, func(on *tray, p *int) {
		prove.Given(on != nil && p != nil)
		var g errgroup.Group
		g.Go(addsOne(p))
		_ = g.Wait() // only then is on used
		before := *p
		on.Plates = 7
		prove.Check(*p == before || p == &on.Plates)
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	require.Len(t, r.errors, 2)
	for _, err := range r.errors {
		assert.Contains(t, err, "may be using at the same time")
	}
}

// copyOf copies what go vet says not to copy, without go vet noticing.
func copyOf[T any](p *T) T { return *p }

type lockedSum struct {
	mu      sync.Mutex
	balance int
}

func (a *lockedSum) add(x int) int {
	a.mu.Lock()
	defer a.mu.Unlock()
	a.balance += x
	return a.balance
}

func TestMutexThatOneGoroutineUses(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x, y int) {
		var a lockedSum
		_ = a.add(x)
		prove.Check(a.add(y) == x+y)
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestGoroutinesThatMayGoWrong(t *testing.T) {
	t.Parallel()
	const (
		clash   = "may be using at the same time"
		noWait  = "Wait may never return"
		running = "may still be running when the property ends"
	)
	type wg = sync.WaitGroup
	cases := []struct {
		name, reason string
		property     func(testing.TB)
	}{
		{"adding to one variable", clash, func(r testing.TB) {
			prove.ForAll(r, func(xs [3]int) {
				var g wg
				sum := 0
				for _, x := range xs {
					g.Go(func() { sum += x })
				}
				g.Wait()
				prove.Check(sum == xs[0]+xs[1]+xs[2])
			})
		}},
		{"reading before waiting", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				n := 0
				g.Go(func() { n = x })
				prove.Check(n == x)
				g.Wait()
			})
		}},
		{"waiting on one path", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int, wait bool) {
				var g wg
				n := 0
				g.Go(func() { n = x })
				if wait {
					g.Wait()
				}
				prove.Check(n == x)
			})
		}},
		{"done too soon", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				n := 0
				g.Add(1)
				go func() { g.Done(); n = x }()
				g.Wait()
				prove.Check(n == x)
			})
		}},
		{"done by another", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int, own bool) {
				var g wg
				n := 0
				g.Add(2)
				go func() {
					n = x
					if own {
						g.Done()
					}
				}()
				go func() {
					g.Done()
					if !own {
						g.Done()
					}
				}()
				g.Wait()
				prove.Check(n == x)
			})
		}},
		{"adding inside", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				n := 0
				go func() { expect(&g, 1); defer g.Done(); n = x }()
				g.Wait()
				prove.Check(n == x)
			})
		}},
		{"adding nothing", clash, func(r testing.TB) {
			prove.ForAll(r, func(x, d int) {
				prove.Given(d == 0)
				var g wg
				n := 0
				go func() { n = x; g.Add(-d) }()
				g.Wait()
				prove.Check(n == x)
			})
		}},
		{"waited for by another", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var first, second wg
				n := 0
				first.Go(func() { n = x })
				second.Go(func() { first.Wait() })
				prove.Check(n == x)
				second.Wait()
			})
		}},
		{"spare capacity", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				base := make([]int, 1, 4)
				var a, b int
				g.Go(func() { a = append(base, 1)[1] })
				g.Go(func() { b = append(base, 2)[1] })
				g.Wait()
				prove.Check(a == 1 && b == 2)
			})
		}},
		{"one map", clash, func(r testing.TB) {
			prove.ForAll(r, func(x, y int) {
				var g wg
				m := map[int]int{}
				g.Go(func() { m[1] = x })
				g.Go(func() { m[2] = y })
				g.Wait()
				prove.Check(m[1] == x && m[2] == y)
			})
		}},
		{"what may be one element", clash, func(r testing.TB) {
			prove.ForAll(r, func(i, j uint8, x int) {
				prove.Given(i < 3 && j < 3)
				var g wg
				var a [3]int
				g.Go(func() { a[i] = x })
				g.Go(func() { a[j] = x + 1 })
				g.Wait()
				prove.Check(a[j] == x+1)
			})
		}},
		{"what may be one variable", clash, func(r testing.TB) {
			prove.ForAll(r, func(p, q *int) {
				prove.Given(p != nil && q != nil)
				var g wg
				g.Go(func() { *p = 1 })
				g.Go(func() { *q = 2 })
				g.Wait()
				prove.Check(*q == 2)
			})
		}},
		{"one builder", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				var b strings.Builder
				g.Go(func() { b.WriteString("a") })
				g.Go(func() { b.WriteString("a") })
				g.Wait()
				prove.Check(b.String() == "aa")
			})
		}},
		{"sorting", clash, func(r testing.TB) {
			prove.ForAll(r, func(xs [3]int) {
				var g wg
				g.Go(func() { sort.Ints(xs[:]) })
				prove.Check(xs[0] <= xs[1])
				g.Wait()
			})
		}},
		{"done missed on one path", noWait, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				g.Add(1)
				go func() {
					if x == 7 {
						return
					}
					g.Done()
				}()
				g.Wait()
				prove.Check(x != 7)
			})
		}},
		{"waiting for itself", noWait, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				g.Go(func() { g.Wait() })
				g.Wait()
				prove.Check(true)
			})
		}},
		{"waiting for each other", noWait, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var a, b errgroup.Group
				a.Go(func() error {
					b.Go(func() error { return a.Wait() })
					return b.Wait()
				})
				prove.Check(a.Wait() == nil)
			})
		}},
		{"never waiting", running, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				go func() { _ = x }()
				prove.Check(true)
			})
		}},
		{"a limit of 0", "with a limit of 0", func(r testing.TB) {
			prove.ForAll(r, func(limit uint8) {
				var g errgroup.Group
				g.SetLimit(int(limit))
				g.Go(func() error { return nil })
				prove.Check(g.Wait() == nil)
			})
		}},
		{"a limit that a goroutine of the group may wait for", "Go may never return", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g errgroup.Group
				var started sync.WaitGroup
				n := 0
				g.SetLimit(1)
				started.Add(1)
				g.Go(func() error {
					g.Go(func() error { n = x; return nil })
					started.Done()
					return nil
				})
				started.Wait()
				_ = g.Wait()
				prove.Check(n == x)
			}, prove.Recheck(false)) // it would hang if this were ever proved
		}},
		{"a limit that another goroutine may use up", "Go may never return", func(r testing.TB) {
			prove.ForAll(r, func(limit int8) {
				prove.Given(limit != 0)
				var g, h errgroup.Group
				g.SetLimit(int(limit))
				h.Go(func() error { g.Go(func() error { return nil }); return nil })
				g.Go(h.Wait)
				_ = h.Wait()
				prove.Check(g.Wait() == nil)
			}, prove.Recheck(false))
		}},
		{"a copy of a group with a limit", "is a copy of one with a limit", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g errgroup.Group
				g.SetLimit(1)
				h := copyOf(&g) // that is the mistake
				h.Go(func() error { return nil })
				g.SetLimit(2) // it panics if that is still running
				prove.Check(h.Wait() == nil)
			}, prove.Recheck(false))
		}},
		{"which fails first", "which goroutine fails first", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g errgroup.Group
				g.Go(func() error { return errNoPrice })
				g.Go(func() error { return context.Canceled })
				prove.Check(errors.Is(g.Wait(), errNoPrice))
			})
		}},
		{"too many calls to Done", "negative WaitGroup counter", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				g.Go(func() { g.Done() })
				g.Wait()
				prove.Check(true)
			})
		}},
		{"a count that wraps around", "too large for a WaitGroup", func(r testing.TB) {
			prove.ForAll(r, func(more int) {
				prove.Given(more >= 0)
				var g wg
				g.Add(more) // Go only counts up to 1<<31 - 1
				g.Add(-more)
				prove.Check(true)
			})
		}},
		// If this one ran, it would stop the tests.
		{"a panic", "a goroutine panics, which stops the whole program: integer divide by zero", func(r testing.TB) {
			prove.ForAll(r, func(x int8) {
				var g wg
				n := 0
				g.Go(func() { n = 1 / int(x) })
				g.Wait()
				prove.Given(x != 0)
				prove.Check(n <= 1)
			})
		}},
		{"a check inside", "prove.Check", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g wg
				g.Go(func() { prove.Check(x == x+0) })
				g.Wait()
			})
		}},
		{"a mutex", "a sync.Mutex may be used while goroutines are running", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var mu sync.Mutex
				var wg sync.WaitGroup
				total := 0
				wg.Go(func() {
					mu.Lock()
					defer mu.Unlock()
					total += x
				})
				wg.Wait()
				prove.Check(total == x)
			})
		}},
		{"locking twice", "Lock would never return", func(r testing.TB) {
			prove.ForAll(r, func(twice bool) {
				var mu sync.Mutex
				mu.Lock()
				if twice {
					mu.Lock()
				}
				prove.Check(true)
			}, prove.Recheck(false)) // it would hang if this were ever proved
		}},
		{"unlocking twice", "Unlock stops the whole program", func(r testing.TB) {
			prove.ForAll(r, func(twice bool) {
				var mu sync.Mutex
				mu.Lock()
				if twice {
					mu.Unlock()
				}
				mu.Unlock()
				prove.Check(true)
			}, prove.Recheck(false))
		}},
		{"sleeping", "time.Sleep", func(r testing.TB) {
			prove.ForAll(r, func(x int8) {
				time.Sleep(time.Duration(x))
				prove.Check(true)
			})
		}},
		{"once", "sync.Once", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var once sync.Once
				once.Do(func() {})
				prove.Check(true)
			})
		}},
		{"the end of a context", "channels, such as what a context's Done returns; use its Err", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				g, ctx := errgroup.WithContext(context.Background())
				g.Go(func() error {
					select {
					case <-ctx.Done():
						return ctx.Err()
					default:
						return nil
					}
				})
				prove.Check(g.Wait() == nil)
			})
		}},
		{"a context with a time limit", "", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				ctx, cancel := context.WithTimeout(context.Background(), time.Second)
				defer cancel()
				prove.Check(ctx.Err() == nil)
			})
		}},
		{"trying to start", "TryGo", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var g errgroup.Group
				prove.Check(g.TryGo(func() error { return nil }))
				_ = g.Wait()
			})
		}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			c.property(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], "cannot prove: ")
				assert.Contains(t, r.errors[0], c.reason)
			}
		})
	}
}
