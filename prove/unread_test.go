package prove_test

import (
	"errors"
	"fmt"
	"maps"
	"net/http"
	"reflect"
	"slices"
	"sort"
	"sync"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

// parcel has fields that lead to other variables, which a proof only makes if the
// code reads them.
type parcel struct {
	ID     int8
	To     string
	Weigh  *int8
	Within *parcel
	Notes  []string
	Sizes  map[string]int8
}

type crate parcel // of the same fields

// routing can be compared.
type routing struct {
	To   string
	Next *routing
}

type wrapped[T any] struct {
	Val  *T
	Name string
}

func (w wrapped[T]) name() string { return w.Name }

type routedOn struct {
	routing
	At int8
}

func readsName(l routing) string { return l.To }

func TestFieldsThatNothingReadsCostNothing(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"a request, which leads to tens of thousands of variables": func(t testing.TB) {
			prove.ForAll(t, func(r *http.Request) bool { return r == nil || r.ContentLength|1 != 0 })
		},
		"many swaps": func(t testing.TB) {
			prove.ForAll(t, func(a, b parcel, choices uint64) bool {
				for range 40 {
					if choices&1 == 1 {
						a, b = b, a
					}
					choices >>= 1
				}
				a.ID, b.ID = 0, 0
				return a.ID == b.ID
			}, prove.MaxIterations(40))
		},
		"copying it": func(t testing.TB) {
			prove.ForAll(t, func(p parcel) bool {
				all := []parcel{p, {ID: 1}}
				all[1] = all[0]
				moved := crate(all[1])
				return moved.ID == p.ID
			})
		},
		"setting it": func(t testing.TB) {
			prove.ForAll(t, func(p *parcel) bool {
				if p == nil {
					return true
				}
				p.ID, p.To, p.Notes = 1, "x", nil
				return p.ID == 1
			})
		},
		"two functions": func(t testing.TB) {
			prove.Same(t, func(p parcel) int8 { return p.ID }, func(p parcel) int8 { return crate(p).ID })
		},
	})
}

// Each of these reads a field in a way that is easy to miss.
func TestFieldsReadInOtherWaysAreCovered(t *testing.T) {
	t.Parallel()
	for name, proof := range map[string]func(testing.TB){
		"==":              func(t testing.TB) { prove.ForAll(t, func(a, b routing) bool { return a != b || a.To != "x" }) },
		"== of arrays":    func(t testing.TB) { prove.ForAll(t, func(a, b [2]routing) bool { return a != b || a[1].To != "x" }) },
		"== with nothing": func(t testing.TB) { prove.ForAll(t, func(a routing) bool { return a == routing{} }) },
		"== of what interfaces hold": func(t testing.TB) {
			prove.ForAll(t, func(a, b routing) bool { return any(a) == any(b) })
		},
		"== after a change by way of a pointer into it": func(t testing.TB) {
			prove.ForAll(t, func(a *routing, p **routing) bool {
				if a == nil || p == nil || a.To != "" {
					return true
				}
				was := *a
				*p = nil
				return was == *a
			})
		},
		"a pointer to a string in it": func(t testing.TB) {
			prove.ForAll(t, func(a *routing, p *string) bool {
				if a == nil || p == nil {
					return true
				}
				was := *a
				*p = "changed"
				return was == *a
			})
		},
		"only if one input points into another": func(t testing.TB) {
			prove.ForAll(t, func(a *routing, p *string) bool {
				return a == nil || p == nil || p != &a.To || *a == routing{}
			}, prove.MaxLength(2))
		},
		"through a pointer to a field": func(t testing.TB) {
			prove.ForAll(t, func(a parcel) bool {
				to := &a.To
				return *to != "x"
			})
		},
		"whichever of two fields": func(t testing.TB) {
			prove.ForAll(t, func(a, b parcel, first bool) bool {
				at := &a.Notes
				if first {
					at = &b.Notes
				}
				return len(*at) == 0
			})
		},
		"a type of the same fields": func(t testing.TB) {
			prove.ForAll(t, func(a parcel) bool { return crate(a).Weigh == nil })
		},
		"a pointer to a type of the same fields": func(t testing.TB) {
			prove.ForAll(t, func(a *parcel) bool { return a == nil || len((*crate)(a).Sizes) == 0 })
		},
		"a generic type": func(t testing.TB) {
			prove.ForAll(t, func(a wrapped[int8], b wrapped[string]) bool { return a.Val == nil || b.Val == nil })
		},
		"a method value of a generic type": func(t testing.TB) {
			prove.ForAll(t, func(a wrapped[int8]) bool { name := a.name; return name() == "" })
		},
		"an embedded struct": func(t testing.TB) {
			prove.ForAll(t, func(a routedOn) bool { return a.To == "" })
		},
		"a function in a variable": func(t testing.TB) {
			prove.ForAll(t, func(a routing, first bool) bool {
				read := func(routing) string { return "" }
				if first {
					read = readsName
				}
				return read(a) == ""
			})
		},
		"what an interface holds": func(t testing.TB) {
			prove.ForAll(t, func(a routing) bool {
				var held any = a
				l, ok := held.(routing)
				return ok && l.Next == nil
			})
		},
		"a map's values": func(t testing.TB) {
			prove.ForAll(t, func(m map[int8]routing) bool { return m[1] == m[2] }, prove.MaxLength(2))
		},
		"a map's keys": func(t testing.TB) {
			prove.ForAll(t, func(a wrapped[int8]) bool { return map[string]int{"x": 1}[a.Name] == 0 })
		},
		"the keys of a map that is an input": func(t testing.TB) {
			type key struct{ Name string }
			prove.ForAll(t, func(m map[key]int8) bool { return len(m) < 2 }, prove.MaxLength(2))
		},
		"a struct as a key": func(t testing.TB) {
			prove.ForAll(t, func(a routing) bool { return map[routing]int{{To: "x"}: 1}[a] == 0 })
		},
		"DeepEqual": func(t testing.TB) {
			prove.ForAll(t, func(a, b parcel) bool { return a.ID != b.ID || reflect.DeepEqual(a, b) }, prove.MaxLength(1))
		},
		"printing": func(t testing.TB) {
			prove.ForAll(t, func(a wrapped[int8]) bool { return fmt.Sprint(a.Name) == "" }, prove.MaxLength(2))
		},
		"an error made of it": func(t testing.TB) {
			prove.ForAll(t, func(a routing) bool { return errors.New(a.To).Error() == "" })
		},
		"copies in a slice": func(t testing.TB) {
			prove.ForAll(t, func(as []routing) bool { bs := slices.Clone(as); return len(bs) == 0 || bs[0].To == "" }, prove.MaxLength(2))
		},
		"slices.Equal": func(t testing.TB) {
			prove.ForAll(t, func(as, bs []routing) bool { return len(as) != len(bs) || slices.Equal(as, bs) }, prove.MaxLength(2))
		},
		"maps.Equal": func(t testing.TB) {
			prove.ForAll(t, func(a, b map[int8]routing) bool {
				return len(a) != 1 || len(b) != 1 || a[0] != a[1] || maps.Equal(a, b)
			}, prove.MaxLength(1))
		},
		"sorting": func(t testing.TB) {
			prove.ForAll(t, func(as []routing) bool {
				if len(as) != 2 {
					return true
				}
				first := as[0]
				sort.SliceStable(as, func(i, j int) bool { return as[i].To < as[j].To })
				return as[0] == first
			}, prove.MaxLength(2))
		},
		"a goroutine": func(t testing.TB) {
			prove.ForAll(t, func(a routing) bool {
				var wg sync.WaitGroup
				length := 0
				wg.Go(func() { length = len(a.To) })
				wg.Wait()
				return length == 0
			})
		},
		"a deferred call": func(t testing.TB) {
			prove.ForAll(t, func(a routing) bool {
				length := 0
				func() {
					defer func() { length = len(a.To) }()
				}()
				return length == 0
			})
		},
		"a panic with it": func(t testing.TB) {
			prove.ForAll(t, func(a routing) (ok bool) {
				defer func() { ok = recover() == any("") }()
				panic(a.To)
			})
		},
		"a loop's variable": func(t testing.TB) {
			prove.ForAll(t, func(as [2]routing) bool {
				for _, a := range as {
					if a.Next != nil {
						return false
					}
				}
				return true
			})
		},
		"further on only": func(t testing.TB) {
			prove.ForAll(t, func(a routing) bool {
				for at := &a; at != nil; at = at.Next {
					if at.To == "x" {
						return false
					}
				}
				return true
			}, prove.MaxLength(2))
		},
		"only one of two functions": func(t testing.TB) {
			prove.Same(t, func(a routing) bool { return true }, func(a routing) bool { return a.Next == nil })
		},
		"what two functions return": func(t testing.TB) {
			type note struct{ Text string }
			prove.Same(t, func(n note) note { return n }, func(n note) note { n.Text = ""; return n })
		},
		"either of two fields": func(t testing.TB) {
			type names struct{ First, Last string }
			prove.ForAll(t, func(n names, first bool) bool {
				at := &n.First
				if !first {
					at = &n.Last
				}
				return first || *at == ""
			})
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := newRecorder(t)
			proof(r)
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], "counterexample: ")
			}
		})
	}
}
