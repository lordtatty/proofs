package prove_test

import (
	"context"
	"errors"
	"slices"
	"sync"
	"sync/atomic"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/mock"
	"golang.org/x/sync/errgroup"

	"github.com/lordtatty/proofs/prove"
)

// inParallel calls f for each of xs, in a goroutine each, and waits for them.
func inParallel[T any](xs []T, f func(T)) {
	var wg sync.WaitGroup
	for _, x := range xs {
		wg.Go(func() { f(x) })
	}
	wg.Wait()
}

// results gathers what goroutines find.
type results struct {
	mu    sync.RWMutex
	found []int
	byKey map[int]int
	first error
}

func (r *results) add(x int) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.found = append(r.found, x)
}

func (r *results) set(key, x int) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.byKey[key] = x
}

func (r *results) get(key int) int {
	r.mu.RLock()
	defer r.mu.RUnlock()
	return r.byKey[key]
}

func (r *results) fail(err error) {
	r.mu.Lock()
	if r.first == nil {
		r.first = err
	}
	r.mu.Unlock()
}

func TestGoroutinesThatTakeTurns(t *testing.T) {
	t.Parallel()
	isNegative := func(x int) bool { return x < 0 }
	bad := errors.New("bad")
	ctx := context.Background()
	cases := map[string]func(testing.TB){
		"a total": func(r testing.TB) {
			prove.ForAll(r, func(xs []int) {
				var total lockedSum
				inParallel(xs, func(x int) { total.add(x) })
				prove.Check(total.balance == sumOf(xs))
			}, prove.MaxLength(4))
		},
		"a total of some": func(r testing.TB) {
			prove.ForAll(r, func(xs []int) {
				var total lockedSum
				var wg sync.WaitGroup
				want := 0
				for _, x := range xs {
					if x > 0 {
						want += x
						wg.Go(func() { total.add(x) })
					}
				}
				wg.Wait()
				prove.Check(total.balance == want)
			}, prove.MaxLength(3))
		},
		"the largest": func(r testing.TB) {
			prove.ForAll(r, func(xs [4]int) {
				var mu sync.Mutex
				best := xs[0]
				inParallel(xs[1:], func(x int) {
					mu.Lock()
					defer mu.Unlock()
					best = max(best, x)
				})
				prove.Check(best == max(xs[0], xs[1], xs[2], xs[3]))
			})
		},
		"a list": func(r testing.TB) {
			prove.ForAll(r, func(xs []int) {
				var all results
				inParallel(xs, all.add)
				prove.Check(len(all.found) == len(xs))
				for _, x := range xs {
					prove.Check(slices.Contains(all.found, x))
				}
			}, prove.MaxLength(3))
		},
		"a map": func(r testing.TB) {
			prove.ForAll(r, func(xs []int) {
				all := results{byKey: map[int]int{}}
				inParallel(xs, func(x int) { all.set(x, x/2) })
				for _, x := range xs {
					prove.Check(all.get(x) == x/2)
				}
			}, prove.MaxLength(3))
		},
		"whether any failed": func(r testing.TB) {
			prove.ForAll(r, func(xs []int) {
				var all results
				inParallel(xs, func(x int) {
					if x < 0 {
						all.fail(bad)
					}
				})
				prove.Check((all.first != nil) == slices.ContainsFunc(xs, isNegative))
			}, prove.MaxLength(4))
		},
		"readers and a writer": func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				all := results{byKey: map[int]int{}}
				var g errgroup.Group
				var a, b int
				g.Go(func() error { a = all.get(1); return nil })
				g.Go(func() error { all.set(1, x); return nil })
				g.Go(func() error { b = all.get(1); return nil })
				prove.Check(g.Wait() == nil && (a == 0 || a == x) && (b == 0 || b == x))
			})
		},
		"two mutexes": func(r testing.TB) {
			prove.ForAll(r, func(x, y int) {
				var a, b lockedSum
				var wg sync.WaitGroup
				wg.Go(func() { a.add(x) })
				wg.Go(func() { b.add(y) })
				wg.Go(func() { a.add(y) })
				wg.Wait()
				prove.Check(a.balance == x+y && b.balance == y)
			})
		},
		"one batch and then another": func(r testing.TB) {
			prove.ForAll(r, func(x, y int) {
				var total lockedSum
				inParallel([]int{x, y}, func(x int) { total.add(x) })
				inParallel([]int{x, y}, func(x int) { total.add(x) })
				prove.Check(total.add(0) == 2*(x+y))
			})
		},
		"an atomic total": func(r testing.TB) {
			prove.ForAll(r, func(xs []int64) {
				var total, count atomic.Int64
				want := int64(0)
				for _, x := range xs {
					want += x
				}
				inParallel(xs, func(x int64) {
					total.Add(x)
					count.Add(1)
				})
				prove.Check(total.Load() == want && count.Load() == int64(len(xs)))
			}, prove.MaxLength(4))
		},
		"atomic tickets": func(r testing.TB) {
			prove.ForAll(r, func(start int32) {
				next := start
				var got [3]int32
				inParallel([]int{0, 1, 2}, func(i int) { got[i] = atomic.AddInt32(&next, 1) })
				prove.Check(got[0] != got[1] && got[1] != got[2] && got[0] != got[2] && next == start+3)
			})
		},
		"the first to swap": func(r testing.TB) {
			prove.ForAll(r, func(x bool) {
				var isTaken atomic.Bool
				var won [3]bool
				inParallel([]int{0, 1, 2}, func(i int) { won[i] = isTaken.CompareAndSwap(false, true) })
				prove.Check((won[0] || won[1] || won[2]) && !(won[0] && won[1]) && !(won[1] && won[2]) && !(won[0] && won[2]))
			})
		},
		"once": func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var once sync.Once
				var got [3]int
				count, value := 0, 0
				inParallel([]int{0, 1, 2}, func(i int) {
					once.Do(func() { count, value = count+1, x })
					got[i] = value
				})
				prove.Check(count == 1 && got == [3]int{x, x, x})
			})
		},
		"a value worked out once": func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				load := sync.OnceValue(func() int { return x * 2 })
				var got [2]int
				inParallel([]int{0, 1}, func(i int) { got[i] = load() })
				prove.Check(got == [2]int{x * 2, x * 2})
			})
		},
		"a mock each": func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var all [2]mockPeople
				var errs [2]error
				for i := range all {
					all[i].On("Save", mock.Anything, mock.Anything).Return(nil)
				}
				inParallel([]int{0, 1}, func(i int) { errs[i] = all[i].Save(ctx, colleague{}) })
				prove.Check(errs[0] == nil && errs[1] == nil && len(all[0].Calls) == 1)
			})
		},
	}
	for name, property := range cases {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			property(r)
			assert.Empty(t, r.errors)
			if assert.Len(t, r.logs, 1) {
				assert.Contains(t, r.logs[0], "proved for all inputs")
			}
		})
	}
}

func TestGoroutinesThatTakeTurnsWrongly(t *testing.T) {
	t.Parallel()
	const (
		clash = "may be using at the same time"
		order = "the result depends on which goroutine goes first"
		twice = "a goroutine locks a mutex, or uses package atomic, more than once"
	)
	ctx := context.Background()
	hangs := prove.Recheck(false) // if one of these were ever proved, it could hang
	cases := []struct {
		name, reason string
		property     func(testing.TB)
	}{
		{"the order of a list", order, func(r testing.TB) {
			prove.ForAll(r, func(x, y int) {
				var all results
				inParallel([]int{x, y}, all.add)
				prove.Check(slices.Equal(all.found, []int{x, y}))
			})
		}},
		{"who is first", order, func(r testing.TB) {
			prove.ForAll(r, func(x, y int) {
				var once sync.Once
				first := 0
				inParallel([]int{x, y}, func(x int) { once.Do(func() { first = x }) })
				prove.Check(first == x)
			})
		}},
		{"the last ticket", order, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var next atomic.Int32
				var got [2]int32
				inParallel([]int{0, 1}, func(i int) { got[i] = next.Add(1) })
				prove.Check(got[1] == 2)
			})
		}},
		{"an error that depends on the order", order, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var total lockedSum
				var g errgroup.Group
				g.Go(func() error {
					if total.add(0) == 1 {
						return errors.New("too late")
					}
					return nil
				})
				g.Go(func() error { total.add(1); return nil })
				prove.Check(g.Wait() == nil)
			})
		}},
		{"unlocking between a read and a write", twice, func(r testing.TB) {
			prove.ForAll(r, func(x, y int) {
				var total lockedSum
				inParallel([]int{x, y}, func(x int) {
					was := total.add(0)
					total.mu.Lock()
					total.balance = was + x
					total.mu.Unlock()
				})
				prove.Check(total.balance == x+y)
			})
		}},
		{"sharing a mock", twice, func(r testing.TB) { // it unlocks its mutex halfway
			prove.ForAll(r, func(x int) {
				all := &mockPeople{}
				all.On("Save", mock.Anything, mock.Anything).Return(nil)
				inParallel([]int{0, 1}, func(int) { _ = all.Save(ctx, colleague{}) })
				prove.Check(len(all.Calls) == 2)
			})
		}},
		{"an atomic read and then a write", twice, func(r testing.TB) {
			prove.ForAll(r, func(x, y int32) {
				var total atomic.Int32
				inParallel([]int32{x, y}, func(x int32) { total.Store(total.Load() + x) })
				prove.Check(total.Load() == x+y)
			})
		}},
		{"reading without the mutex", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var total lockedSum
				var wg sync.WaitGroup
				got := 0
				wg.Go(func() { total.add(x) })
				wg.Go(func() { got = total.balance })
				wg.Wait()
				prove.Check(got == 0 || got == x)
			})
		}},
		{"different mutexes", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var mus [2]sync.Mutex
				n := 0
				inParallel([]int{0, 1}, func(i int) {
					mus[i].Lock()
					n += x
					mus[i].Unlock()
				})
				prove.Check(n == 2*x)
			})
		}},
		{"writing with RLock", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var mu sync.RWMutex
				n := 0
				inParallel([]int{0, 1}, func(int) {
					mu.RLock()
					n += x
					mu.RUnlock()
				})
				prove.Check(n == 2*x)
			})
		}},
		{"only one is atomic", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int64) {
				var wg sync.WaitGroup
				n := int64(0)
				wg.Go(func() { atomic.AddInt64(&n, x) })
				wg.Go(func() { n++ })
				wg.Wait()
				prove.Check(n == x+1)
			})
		}},
		{"a clash in one order only", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var mu sync.Mutex
				var wg sync.WaitGroup
				isOpen, n := false, 0
				wg.Go(func() {
					mu.Lock()
					saw := isOpen
					mu.Unlock()
					if saw {
						n = 1
					}
				})
				wg.Go(func() {
					mu.Lock()
					isOpen = true
					mu.Unlock()
					n = 2
				})
				wg.Wait()
				prove.Check(n > 0)
			})
		}},
		{"a panic in one order only", "a goroutine panics, which stops the whole program: index out of range", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var mu sync.Mutex
				var wg sync.WaitGroup
				i, xs := 0, []int{x}
				wg.Go(func() {
					mu.Lock()
					defer mu.Unlock()
					xs[i]++
				})
				wg.Go(func() {
					mu.Lock()
					defer mu.Unlock()
					i = 1
				})
				wg.Wait()
				prove.Check(true)
			}, hangs)
		}},
		{"waiting for one of two", "may still take turns with one that was waited for", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var total lockedSum
				var first, second sync.WaitGroup
				first.Go(func() { total.add(1) })
				second.Go(func() { total.add(2) })
				first.Wait()
				second.Go(func() {
					total.mu.Lock()
					total.balance *= 3
					total.mu.Unlock()
				})
				second.Wait()
				prove.Check(total.balance == 9 || total.balance == 5)
			})
		}},
		{"a goroutine that was over before the others", order, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var c atomic.Int32
				var first, second sync.WaitGroup
				n, got := 0, int32(0)
				first.Go(func() { n = x })
				second.Go(func() { got = c.Load() })
				first.Wait()
				first.Go(func() { c.Store(1) })
				first.Wait()
				second.Wait()
				prove.Check(got == 0 && n == x)
			})
		}},
		{"adding outside the goroutines", "add to a variable that is also added to outside them", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var c atomic.Int32
				var wg sync.WaitGroup
				got := int32(0)
				wg.Go(func() { c.Add(1) })
				c.Add(3)
				wg.Go(func() { got = c.Load() })
				wg.Wait()
				prove.Check(got == 3 || got == 4)
			})
		}},
		{"locking while they run", "this uses a mutex while goroutines that lock one may be running", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var total lockedSum
				var wg sync.WaitGroup
				wg.Go(func() { total.add(x) })
				got := total.add(0)
				wg.Wait()
				prove.Check(got == x)
			})
		}},
		{"waiting with what one only needs if it goes last", "this uses a mutex while goroutines that lock one may be running", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var total lockedSum
				var isReady atomic.Bool
				var wg sync.WaitGroup
				wg.Go(func() {
					if isReady.Load() {
						total.add(x)
					}
				})
				wg.Go(func() { isReady.Store(true) })
				total.mu.Lock()
				wg.Wait()
				total.mu.Unlock()
				prove.Check(true)
			}, hangs)
		}},
		{"Done in one order only", "how often a goroutine calls Done depends on which goroutine goes first", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var isLate atomic.Bool
				var wg sync.WaitGroup
				wg.Add(2)
				go func() {
					if !isLate.Load() {
						wg.Done()
					}
				}()
				go func() {
					defer wg.Done()
					isLate.Store(true)
				}()
				wg.Wait()
				prove.Check(true)
			}, hangs)
		}},
		{"a variable set once the first has started", order, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var mu sync.Mutex
				isSet, count, got, n := false, 0, 0, 0
				inTurn := func(f func()) func() {
					return func() {
						mu.Lock()
						defer mu.Unlock()
						f()
					}
				}
				var wg sync.WaitGroup
				wg.Go(inTurn(func() {
					got = count
					if isSet { // so n was too
						n = 7
					}
				}))
				n = 5
				wg.Go(inTurn(func() { isSet = true }))
				wg.Go(inTurn(func() { count = 1 }))
				wg.Wait()
				prove.Check(got == 0 || n != 5) // not if the last goes first, and then the first
			})
		}},
		{"room that append leaves in a list handed over", clash, func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var all results
				var wg sync.WaitGroup
				mine := 0
				wg.Go(func() {
					all.mu.RLock()
					found := all.found
					all.mu.RUnlock()
					if len(found) == 3 {
						_ = append(found, 8)
					}
				})
				wg.Go(func() {
					found := append([]int(nil), x, x, x)
					all.mu.Lock()
					all.found = found
					all.mu.Unlock()
					mine = append(found, 9)[3]
				})
				wg.Wait()
				prove.Check(mine == 9)
			})
		}},
		{"each locks what the other has", "locks a mutex with another one locked", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var a, b sync.Mutex
				both := func(first, second *sync.Mutex) {
					first.Lock()
					defer first.Unlock()
					second.Lock()
					defer second.Unlock()
				}
				var wg sync.WaitGroup
				wg.Go(func() { both(&a, &b) })
				wg.Go(func() { both(&b, &a) })
				wg.Wait()
				prove.Check(true)
			}, hangs)
		}},
		{"never unlocked", "a goroutine ends without unlocking a mutex", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var mu sync.Mutex
				var wg sync.WaitGroup
				wg.Go(func() { mu.Lock(); mu.Unlock() }) //nolint:staticcheck // it only takes a turn
				wg.Go(func() { mu.Lock() })
				wg.Wait()
				prove.Check(true)
			}, hangs)
		}},
		{"waiting with it locked", "a goroutine waits for others with a mutex locked", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var total lockedSum
				var a, b sync.WaitGroup
				a.Go(func() { total.add(x) })
				b.Go(func() {
					total.mu.Lock()
					a.Wait()
					total.mu.Unlock()
				})
				b.Wait()
				prove.Check(true)
			}, hangs)
		}},
		{"more than there is room for", "too many goroutines take turns", func(r testing.TB) {
			prove.ForAll(r, func(xs [6]int) {
				var total lockedSum
				inParallel(xs[:], func(x int) { total.add(x) })
				prove.Check(total.balance == sumOf(xs[:]))
			})
		}},
		{"started by another goroutine", "a goroutine that another goroutine started uses a mutex", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var total lockedSum
				var outer, inner sync.WaitGroup
				outer.Go(func() {
					inner.Go(func() { total.add(x) })
					inner.Wait()
				})
				outer.Wait()
				prove.Check(total.balance == x)
			})
		}},
		{"trying to lock", "sync.Mutex.TryLock", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var mu sync.Mutex
				prove.Check(mu.TryLock())
			})
		}},
		{"an atomic value of any type", "atomic.Value", func(r testing.TB) {
			prove.ForAll(r, func(x int) {
				var v atomic.Value
				v.Store(x)
				prove.Check(v.Load() == x)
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

func TestAtomicFunctions(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x, y, z int32) {
		n := x
		prove.Check(atomic.LoadInt32(&n) == x)
		atomic.StoreInt32(&n, y)
		prove.Check(n == y && atomic.SwapInt32(&n, z) == y && n == z)
		prove.Check(atomic.AddInt32(&n, x) == z+x && n == z+x)

		n = x
		isSame := atomic.CompareAndSwapInt32(&n, y, z)
		prove.Check(isSame == (x == y) && (isSame && n == z || !isSame && n == x))
	})
	prove.ForAll(r, func(x, y uint64) {
		var n atomic.Uint64
		n.Store(x)
		prove.Check(n.And(y) == x && n.Load() == x&y)
		n.Store(x)
		prove.Check(n.Or(y) == x && n.Load() == x|y)
		prove.Check(n.Add(^uint64(0)) == (x|y)-1)
	})
	prove.ForAll(r, func(x, y bool, p uintptr) {
		var b atomic.Bool
		b.Store(x)
		prove.Check(b.Swap(y) == x && b.Load() == y)
		prove.Check(atomic.AddUintptr(&p, 0) == atomic.LoadUintptr(&p))
	})
	assert.Equal(t, slices.Repeat([]string{"proved for all inputs"}, 3), r.logs)
	assert.Empty(t, r.errors)
}

// A mistake that any order shows is a failure, with the values that show it.
func TestMistakeWithAMutex(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(xs [3]int8) {
		var total lockedSum
		inParallel(xs[:], func(x int8) {
			if x > 0 { // so those below 0 are left out
				total.add(int(x))
			}
		})
		prove.Check(total.balance == int(xs[0])+int(xs[1])+int(xs[2]))
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "fails when xs = [")
	}
}
