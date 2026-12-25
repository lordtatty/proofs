package prove_test

import (
	"bytes"
	"context"
	"encoding/base64"
	"errors"
	"fmt"
	"go/ast"
	"io"
	"iter"
	"log"
	"maps"
	"math/big"
	"net/http"
	"net/netip"
	"reflect"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"unsafe"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/mock"
	"golang.org/x/sync/errgroup"

	"github.com/lordtatty/proofs/prove"
)

// service is like the structs that real code passes around.
type service struct {
	Retries int8
	Log     io.Writer
	OnDone  func(int) error
	Hidden  big.Int
	Client  *http.Client
	Zone    *time.Location
	Done    chan struct{}
	Mu      sync.Mutex
	Ratio   complex128
	Extra   any
	Jobs    map[any]int
	Started time.Time
}

func (s *service) retry() bool {
	if s.Log == nil || s.OnDone == nil {
		return false
	}
	s.Retries++
	return s.Retries > 0
}

type closing interface {
	io.Closer
	Sync() error
}

func nextOr(next http.Handler, or func() int) int {
	if next == nil {
		return 0
	}
	if or == nil {
		return 1
	}
	return 2
}

func TestInputsMayHoldWhatTheCodeNeverLooksAt(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"nil checks": func(t testing.TB) {
			prove.ForAll(t, func(next http.Handler, or func() int) bool {
				n := nextOr(next, or)
				return (n == 0) == (next == nil) && (n == 2) == (next != nil && or != nil)
			})
		},
		"fields beside them": func(t testing.TB) {
			prove.ForAll(t, func(s *service) bool {
				if s == nil {
					return true
				}
				was := s.Retries
				did := s.retry()
				return did == (s.Log != nil && s.OnDone != nil && was >= 0 && was < 127)
			})
		},
		"copies": func(t testing.TB) {
			prove.ForAll(t, func(b struct {
				N   int
				Buf bytes.Buffer
				C   chan int
			}) bool {
				other := b
				other.N++
				return other.N == b.N+1
			})
		},
		"set to something else first": func(t testing.TB) {
			prove.ForAll(t, func(b *strings.Builder, n *big.Int) bool {
				if b == nil || n == nil {
					return true
				}
				*b, *n = strings.Builder{}, *big.NewInt(5)
				b.WriteString("ab")
				return b.String() == "ab" && n.Sign() == 1
			})
		},
		"a channel set to something else first": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ C chan int }) bool {
				s.C = nil
				return s.C == nil
			})
		},
		"in lists and maps": func(t testing.TB) {
			prove.ForAll(t, func(fs []func(), by map[int8]io.Reader) bool {
				prove.Given(len(fs) <= 2 && len(by) <= 1)
				n := 0
				for _, f := range fs {
					if f == nil {
						n++
					}
				}
				r, ok := by[2]
				return n <= len(fs) && (ok || r == nil)
			})
		},
		"an interface passed on as another": func(t testing.TB) {
			prove.ForAll(t, func(f closing) bool {
				var c io.Closer = f
				return (c == nil) == (f == nil)
			})
		},
		"time zones": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool {
				if loc == nil {
					loc = time.UTC
				}
				return loc != nil
			})
		},
		"compared by Same": func(t testing.TB) {
			prove.Same(t, func(log io.Writer, onDone func(int) error, retries int8) bool {
				s := service{Log: log, OnDone: onDone, Retries: retries}
				return s.retry()
			}, func(log io.Writer, onDone func(int) error, retries int8) bool {
				if log != nil && onDone != nil {
					retries++
					return retries >= 1
				}
				return false
			})
		},
	})
}

func TestFailuresShowWhatTheProofCannotSee(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		"counterexample: x = some value": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return x == nil })
		},
		"counterexample: h = some http.Handler, f = some func": func(t testing.TB) {
			prove.ForAll(t, func(h http.Handler, f func()) bool { return h == nil || f == nil })
		},
		"counterexample: h = some http.HandlerFunc": func(t testing.TB) {
			prove.ForAll(t, func(h http.HandlerFunc) bool { return h == nil })
		},
		"counterexample: ctx = nil": func(t testing.TB) {
			prove.ForAll(t, func(ctx context.Context) bool { return ctx != nil })
		},
		"counterexample: s = {Retries:3}": func(t testing.TB) {
			prove.ForAll(t, func(s struct {
				Retries int8
				Log     io.Writer
				N       big.Int
			}) bool {
				return s.Retries != 3
			})
		},
		"counterexample: s = {Log:some io.Writer}": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ Log io.Writer }) bool { return s.Log == nil })
		},
		"counterexample: loc = time.UTC": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return loc != time.UTC })
		},
		"counterexample: loc = time.Local": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return loc != time.Local })
		},
		"counterexample: p = &b.neg, b = &{}": func(t testing.TB) {
			prove.ForAll(t, func(p *bool, b *big.Int) bool {
				if p == nil || b == nil {
					return true
				}
				*p, *b = true, big.Int{}
				return *p
			})
		},
		"counterexample: a = nil, b = nil": func(t testing.TB) {
			prove.ForAll(t, func(a, b *time.Location) bool { return a != b })
		},
		"panics with w = nil: nil pointer dereference": func(t testing.TB) {
			prove.ForAll(t, func(w io.Writer) bool { _, err := w.Write(nil); return err == nil || true })
		},
		"panics with f = nil: nil pointer dereference": func(t testing.TB) {
			prove.ForAll(t, func(f func()) bool { f(); return true })
		},
		"e may hold what a test can't make, as ast.Expr has the unexported method exprNode; ": func(t testing.TB) {
			prove.ForAll(t, func(e ast.Expr) bool { return e == nil })
		},
		"panics with x = some value: panic": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool {
				if x != nil {
					panic(fmt.Sprintf("bad: %v", x))
				}
				return true
			})
		},
		"counterexample: f = some func": func(t testing.TB) {
			prove.ForAll(t, func(f func()) bool { return f == nil || reflect.DeepEqual(f, nil) })
		},
		"counterexample: e = nil": func(t testing.TB) {
			prove.ForAll(t, func(e ast.Expr) bool { return e != nil })
		},
		"counterexample: s = &{Log:some io.Writer OnDone:some func Client:&{}}": func(t testing.TB) {
			prove.Same(t, func(s *service) bool { return s != nil && s.retry() }, func(*service) bool { return false }, prove.MaxLength(1))
		},
	})
}

type box struct {
	N   int
	Any any
}

// Each of these is false for some input, or panics for it.
func TestCodeThatLooksAtWhatTheProofCannotSeeCannotBeProved(t *testing.T) {
	t.Parallel()
	big1 := big.NewInt(1)
	for name, prop := range map[string]func(testing.TB){
		"a method of an interface": func(t testing.TB) {
			prove.ForAll(t, func(c io.Closer) bool { return c == nil || c.Close() == nil })
		},
		"a method value": func(t testing.TB) {
			prove.ForAll(t, func(c io.Closer) bool {
				if c == nil {
					return true
				}
				f := c.Close
				return f() == nil
			})
		},
		"a deferred method": func(t testing.TB) {
			prove.ForAll(t, func(c io.Closer) bool {
				if c != nil {
					defer func() { _ = c.Close() }()
				}
				return true
			})
		},
		"a function": func(t testing.TB) {
			prove.ForAll(t, func(f func() int) bool { return f == nil || f() == 0 })
		},
		"a function that may panic": func(t testing.TB) {
			prove.ForAll(t, func(f func()) bool {
				if f != nil {
					f()
				}
				return true
			})
		},
		"a deferred function": func(t testing.TB) {
			prove.ForAll(t, func(f func()) bool {
				if f != nil {
					defer f()
				}
				return true
			})
		},
		"a function that could change what it is given": func(t testing.TB) {
			prove.ForAll(t, func(f func(*int)) bool {
				n := 1
				if f != nil {
					f(&n)
				}
				return n == 1
			})
		},
		"a function in a goroutine": func(t testing.TB) {
			prove.ForAll(t, func(f func()) bool {
				var wg sync.WaitGroup
				if f != nil {
					wg.Go(f)
				}
				wg.Wait()
				return true
			})
		},
		"a function in a map": func(t testing.TB) {
			prove.ForAll(t, func(m map[int]func() int) bool { return m[1] == nil || m[1]() == 0 }, prove.MaxLength(1))
		},
		"a function passed to the library": func(t testing.TB) {
			prove.ForAll(t, func(less func(i, j int) bool) bool {
				s := []int{2, 1}
				if less != nil {
					sort.Slice(s, less)
				}
				return s[0] == 2
			})
		},
		"strings.Map": func(t testing.TB) {
			prove.ForAll(t, func(f func(rune) rune) bool { return f == nil || strings.Map(f, "a") == "a" })
		},
		"a type assertion": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { _, ok := x.(int); return !ok })
		},
		"a type switch": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool {
				switch x.(type) {
				case string, error:
					return false
				}
				return true
			})
		},
		"an assertion to an interface": func(t testing.TB) {
			prove.ForAll(t, func(r io.Reader) bool { _, ok := r.(io.Closer); return !ok })
		},
		"== a constant": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return x != any(5) })
		},
		"== another input": func(t testing.TB) {
			prove.ForAll(t, func(x, y any) bool { return x == nil || x != y })
		},
		"== itself, which may panic": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return x == x })
		},
		"== in a struct": func(t testing.TB) {
			prove.ForAll(t, func(x box) bool { return x != box{Any: 5} })
		},
		"== a package variable": func(t testing.TB) {
			prove.ForAll(t, func(w io.Writer) bool { return w != io.Discard })
		},
		"== of hidden fields": func(t testing.TB) {
			prove.ForAll(t, func(a, b struct {
				N int
				W netip.Addr
			}) bool {
				return a.N != b.N || a == b
			})
		},
		"== of channels": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ C chan int }) bool { return s.C == nil })
		},
		"a complex number": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ C complex64 }) bool { return s.C == 0 })
		},
		"DeepEqual": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return !reflect.DeepEqual(x, 5) })
		},
		"DeepEqual of itself": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return reflect.DeepEqual(x, x) }) // not if it is a NaN
		},
		"DeepEqual of structs": func(t testing.TB) {
			prove.ForAll(t, func(a, b box) bool { return a.N != b.N || a.Any == nil || !reflect.DeepEqual(a, b) })
		},
		"DeepEqual of hidden fields": func(t testing.TB) {
			prove.ForAll(t, func(a big.Int) bool { return reflect.DeepEqual(a, big.Int{}) })
		},
		"assert.ObjectsAreEqual": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return !assert.ObjectsAreEqual(x, 5) })
		},
		"errors.Is": func(t testing.TB) {
			prove.ForAll(t, func(err interface {
				error
				Timeout() bool
			}) bool {
				return !errors.Is(err, io.EOF)
			})
		},
		"errors.As": func(t testing.TB) {
			prove.ForAll(t, func(err interface {
				error
				Timeout() bool
			}) bool {
				var target codeError
				return !errors.As(err, &target)
			})
		},
		"printing": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return fmt.Sprintf("%v", x) != "5" })
		},
		"printing with Sprint": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return fmt.Sprint(x) != "5" })
		},
		"printing the type": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return fmt.Sprintf("%T", x) != "int" })
		},
		"printing one too many": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool {
				format := fmt.Sprintf
				return format("a", x) != "a%!(EXTRA int=5)" //nolint:staticcheck // on purpose
			})
		},
		"a field another package hides": func(t testing.TB) {
			prove.ForAll(t, func(x big.Int) bool { return x.Sign() == 0 })
		},
		"a pointer to a field that another package hides": func(t testing.TB) {
			prove.ForAll(t, func(x *big.Int) bool { return x == nil || x.Cmp(big1) != 0 })
		},
		"a buffer": func(t testing.TB) {
			prove.ForAll(t, func(b *bytes.Buffer) bool { return b == nil || b.Len() == 0 })
		},
		"a strings.Builder": func(t testing.TB) {
			prove.ForAll(t, func(b *strings.Builder) bool { return b == nil || b.Len() == 0 })
		},
		"writing to a strings.Builder": func(t testing.TB) {
			prove.ForAll(t, func(b *strings.Builder) bool {
				if b == nil {
					return true
				}
				b.WriteByte('a')
				return b.String() == "a"
			})
		},
		"a mutex": func(t testing.TB) {
			prove.ForAll(t, func(s *struct{ mu sync.Mutex }) bool {
				if s == nil {
					return true
				}
				s.mu.Lock() // for ever, if it is locked
				defer s.mu.Unlock()
				return true
			})
		},
		"an RWMutex": func(t testing.TB) {
			prove.ForAll(t, func(s *sync.RWMutex) bool {
				if s == nil {
					return true
				}
				s.RLock()
				defer s.RUnlock()
				return true
			})
		},
		"a sync.Once": func(t testing.TB) {
			prove.ForAll(t, func(o *sync.Once) bool {
				n := 0
				if o != nil {
					o.Do(func() { n++ })
				}
				return o == nil || n == 1
			})
		},
		"a WaitGroup": func(t testing.TB) {
			prove.ForAll(t, func(wg *sync.WaitGroup) bool {
				if wg != nil {
					wg.Done()
				}
				return true
			})
		},
		"an atomic": func(t testing.TB) {
			prove.ForAll(t, func(n *atomic.Int32) bool { return n == nil || n.Load() == 0 })
		},
		"adding to an atomic": func(t testing.TB) {
			prove.ForAll(t, func(n *atomic.Int32) bool { return n == nil || n.Add(1) == 1 })
		},
		"sending": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ C chan int }) bool { s.C <- 1; return true })
		},
		"the length of a channel": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ C chan int }) bool { return len(s.C) == 0 })
		},
		"a map whose keys may be anything": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ M map[any]int }) bool { return len(s.M) == 0 })
		},
		"a big array": func(t testing.TB) {
			prove.ForAll(t, func(s *[5000]int8) bool { return s == nil || s[3] == 0 })
		},
		"a variable set to it": func(t testing.TB) {
			prove.ForAll(t, func(pick bool, x big.Int) bool {
				y := *big.NewInt(1)
				if pick {
					y = x
				}
				return y.Sign() == 1
			})
		},
		"an element of a list that it is in": func(t testing.TB) {
			prove.ForAll(t, func(i uint8, x big.Int) bool {
				all := []big.Int{*big.NewInt(1), x}
				return i > 1 || all[i].Sign() == 1
			})
		},
		"a list joined with others": func(t testing.TB) {
			prove.ForAll(t, func(xs []any) bool {
				for _, x := range append([]any{1}, xs...) {
					if x == any(5) {
						return false
					}
				}
				return true
			}, prove.MaxLength(1))
		},
		"the key of a map": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return map[any]int{5: 1}[x] == 0 })
		},
		"panicking with it": func(t testing.TB) {
			prove.ForAll(t, func(x any) (ok bool) {
				defer func() { ok = recover() != any(5) }()
				if x != nil {
					panic(x)
				}
				return true
			})
		},
		"a time in a zone": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return loc == nil || time.Unix(0, 0).In(loc).Hour() == 0 })
		},
		"the name of a zone": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return loc.String() != "home" })
		},
		"a context": func(t testing.TB) {
			prove.ForAll(t, func(ctx context.Context) bool { return ctx == nil || ctx.Err() == nil })
		},
		"a context's value": func(t testing.TB) {
			prove.ForAll(t, func(ctx context.Context) bool {
				return ctx == nil || context.WithValue(ctx, codeError(1), 2).Value(codeError(2)) == nil
			})
		},
		"a wrapped error": func(t testing.TB) {
			prove.ForAll(t, func(err interface {
				error
				Timeout() bool
			}) bool {
				return err == nil || fmt.Errorf("a: %w", err).Error() != "a: b"
			})
		},
		"a promoted method": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ io.Closer }) bool { return s.Closer == nil || s.Close() == nil })
		},
		"a generic function": func(t testing.TB) {
			prove.ForAll(t, func(x, y any) bool { return x == nil || y == nil || !same(x, y) })
		},
		"a method expression": func(t testing.TB) {
			prove.ForAll(t, func(c io.Closer) bool { return c == nil || io.Closer.Close(c) == nil })
		},
		"a method of a hidden pointer": func(t testing.TB) {
			prove.ForAll(t, func(e emb) bool { return e.Int == nil || e.Sign() == 0 })
		},
		"a loop over a function": func(t testing.TB) {
			prove.ForAll(t, func(s iter.Seq[int]) bool {
				if s == nil {
					return true
				}
				for range s {
					return false
				}
				return true
			})
		},
		"a loop over a map of functions": func(t testing.TB) {
			prove.ForAll(t, func(x map[int]func() int) bool {
				for v := range maps.Values(x) {
					if v != nil && v() == 1 {
						return false
					}
				}
				return true
			}, prove.MaxLength(1))
		},
		"a goroutine's method": func(t testing.TB) {
			prove.ForAll(t, func(f io.Closer) bool {
				if f != nil {
					go func() { _ = f.Close() }()
				}
				return true
			})
		},
		"a function in an errgroup": func(t testing.TB) {
			prove.ForAll(t, func(f func() error) bool {
				if f == nil {
					return true
				}
				var g errgroup.Group
				g.Go(f)
				return g.Wait() == nil
			})
		},
		"an errgroup": func(t testing.TB) {
			prove.ForAll(t, func(g *errgroup.Group) bool {
				if g == nil {
					return true
				}
				g.Go(func() error { return nil })
				return g.Wait() == nil
			})
		},
		"waiting for a WaitGroup": func(t testing.TB) {
			prove.ForAll(t, func(g *struct{ wg sync.WaitGroup }) bool {
				if g == nil {
					return true
				}
				g.wg.Wait()
				return true
			})
		},
		"receiving": func(t testing.TB) {
			prove.ForAll(t, func(s struct{ C chan int }) bool {
				for range s.C {
					return false
				}
				return true
			})
		},
		"an atomic.Pointer": func(t testing.TB) {
			prove.ForAll(t, func(a *atomic.Pointer[int]) bool { return a == nil || a.Load() == nil })
		},
		"setting an atomic": func(t testing.TB) {
			prove.ForAll(t, func(a *atomic.Int64) bool {
				if a == nil {
					return true
				}
				a.Store(3)
				return a.Load() == 4
			})
		},
		"printing it in an error": func(t testing.TB) {
			prove.ForAll(t, func(x fmt.Stringer) bool { return fmt.Errorf("a %v", x) != nil }) // String may panic, or change anything
		},
		"DeepEqual of a time zone": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool {
				return loc == nil || !reflect.DeepEqual(time.FixedZone("loc", 0), loc)
			})
		},
		"an array in what may be set to it": func(t testing.TB) {
			prove.ForAll(t, func(pick bool, x base64.Encoding) bool {
				var y base64.Encoding
				if pick {
					y = x
				}
				var out [4]byte
				y.Encode(out[:], []byte{0, 0, 0})
				return out[0] == 0
			})
		},
		"printing a struct it is in": func(t testing.TB) {
			prove.ForAll(t, func(x http.Client) bool {
				log.Println(x)
				return true
			})
		},
		"sort.Sort": func(t testing.TB) {
			prove.ForAll(t, func(x sort.Interface) bool {
				if x == nil {
					return true
				}
				sort.Sort(x)
				return true
			})
		},
		"slices.SortFunc": func(t testing.TB) {
			prove.ForAll(t, func(x func(a, b int) int) bool {
				if x == nil {
					return true
				}
				s := []int{1, 2}
				slices.SortFunc(s, x)
				return s[0] == 1
			})
		},
		"a value of a map": func(t testing.TB) {
			prove.ForAll(t, func(x map[int]big.Int) bool { v := x[1]; return v.Sign() == 0 }, prove.MaxLength(1))
		},
		"a channel in a map": func(t testing.TB) {
			prove.ForAll(t, func(x map[int]chan int) bool { return x[1] == nil }, prove.MaxLength(1))
		},
		"a loop over a map of channels": func(t testing.TB) {
			prove.ForAll(t, func(x map[int]chan int) bool {
				for _, c := range x {
					if c != nil {
						return false
					}
				}
				return true
			}, prove.MaxLength(1))
		},
		"a loop over channels": func(t testing.TB) {
			prove.ForAll(t, func(x []chan int) bool {
				for _, c := range x {
					if c != nil {
						return false
					}
				}
				return true
			}, prove.MaxLength(1))
		},
		"an array of channels": func(t testing.TB) {
			prove.ForAll(t, func(x [2]chan int, i uint8) bool { return i > 1 || x[i] == nil })
		},
		"a copy of channels": func(t testing.TB) {
			prove.ForAll(t, func(x []chan int) bool { y := make([]chan int, 1); copy(y, x); return y[0] == nil }, prove.MaxLength(1))
		},
		"slices.Contains": func(t testing.TB) {
			prove.ForAll(t, func(x []any) bool { return !slices.Contains(x, any(1)) }, prove.MaxLength(1))
		},
		"slices.Equal": func(t testing.TB) {
			prove.ForAll(t, func(x, y []netip.Addr) bool { return len(x) != 1 || len(y) != 1 || slices.Equal(x, y) }, prove.MaxLength(1))
		},
		"a mock's argument": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool {
				m := &mockStore{}
				m.On("A", 1).Return(2)
				return x == nil || m.MethodCalled("A", x).Int(0) == 2
			})
		},
		"a mock that is an input": func(t testing.TB) {
			prove.ForAll(t, func(m *mockStore) bool {
				if m == nil {
					return true
				}
				m.On("A", 1).Return(2)
				return m.MethodCalled("A", 1).Int(0) == 2
			}, prove.MaxLength(1))
		},
		"mock.MatchedBy": func(t testing.TB) {
			prove.ForAll(t, func(f func(int) bool) bool {
				m := &mockStore{}
				m.On("A", mock.MatchedBy(f)).Return(2)
				return m.MethodCalled("A", 1).Int(0) == 2
			})
		},
		"another interface and an error": func(t testing.TB) {
			prove.ForAll(t, func(x any, e error) bool { return e == nil || e != x })
		},
		"an unsafe.Pointer": func(t testing.TB) {
			prove.ForAll(t, func(x struct{ P unsafe.Pointer }) bool { return x.P == nil })
		},
		"a struct converted to another": func(t testing.TB) {
			prove.ForAll(t, func(x bytes.Buffer) bool { type b2 bytes.Buffer; y := b2(x); z := bytes.Buffer(y); return z.Len() == 0 })
		},
		"a slice converted to an array": func(t testing.TB) {
			prove.ForAll(t, func(x []big.Int) bool {
				if len(x) != 1 {
					return true
				}
				y := [1]big.Int(x)
				return y[0].Sign() == 0
			}, prove.MaxLength(1))
		},
		"a function that a function returns": func(t testing.TB) {
			prove.ForAll(t, func(x func() func() int) bool { return x == nil || x() == nil || x()() == 0 })
		},
		"prove.Given": func(t testing.TB) {
			prove.ForAll(t, func(f func() bool, n int) bool { prove.Given(f != nil && f()); return n == 1 })
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			prop(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], "cannot prove: ")
			}
		})
	}
}

func same[T comparable](x, y T) bool { return x == y }

type emb struct {
	*big.Int
	N int
}

type mockStore struct{ mock.Mock }

// Each needs its own, as code that is given one could change it.
var homeZone, away, abroad, there, here = time.FixedZone("home", 3600), time.FixedZone("away", 1), time.FixedZone("abroad", 2), time.FixedZone("there", 3), time.FixedZone("here", 4)

func TestATimeZoneMayBeOneMadeOutsideTheProperty(t *testing.T) {
	t.Parallel()
	const reason = "the code asks whether a time zone is one made outside the property"
	captured := time.FixedZone("captured", 5)
	for name, prop := range map[string]func(testing.TB){
		"a package-level variable": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return loc != homeZone })
		},
		"the other way round": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return away != loc })
		},
		"the zone of a time": func(t testing.TB) {
			prove.ForAll(t, func(at time.Time) bool { return at.Location() != abroad })
		},
		"in an interface": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return any(loc) != any(there) })
		},
		"the key of a map": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return map[*time.Location]int{here: 1}[loc] == 0 })
		},
		"a variable of the test": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return loc != captured })
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			finds(t, reason, prop)
		})
	}
	provesAll(t, map[string]func(testing.TB){
		"one made in the property is new": func(t testing.TB) {
			prove.ForAll(t, func(loc *time.Location) bool { return loc != time.FixedZone("new", 1) })
		},
	})
}
