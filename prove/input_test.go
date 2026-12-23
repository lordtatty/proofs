package prove_test

import (
	"errors"
	"fmt"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type purse struct{ Coins uint8 }

func give(from, to *purse, coins uint8) {
	left, total := from.Coins-coins, to.Coins+coins
	from.Coins, to.Coins = left, total
}

type tree struct {
	Size  int
	Below []tree
}

type folder struct {
	Up     *folder
	Inside map[string]*folder
}

type (
	coinCount   *uint8
	sealedPurse purse
)

func TestPointersCanBeInputs(t *testing.T) {
	provesAll(t, map[string]func(testing.TB){
		"what it points at": func(t testing.TB) {
			prove.ForAll(t, func(p *purse) bool {
				if p == nil {
					return true
				}
				was := p.Coins
				p.Coins++
				return p.Coins == was+1
			})
		},
		"what a nil one would point at doesn't matter": func(t testing.TB) {
			prove.ForAll(t, func(p *string) bool {
				prove.Given(p == nil || len(*p) <= 2)
				return p == nil || len(*p) < 3
			})
		},
		"different pointers": func(t testing.TB) {
			prove.ForAll(t, func(a, b *purse) bool {
				prove.Given(a != nil && b != nil && a != b && a.Coins == 5 && b.Coins == 3)
				give(a, b, 2)
				return a.Coins == 3 && b.Coins == 5
			})
		},
		"equal pointers": func(t testing.TB) {
			prove.ForAll(t, func(a, b, c *purse) bool { return a != b || b != c || a == c })
		},
		"equal means the same value": func(t testing.TB) {
			prove.ForAll(t, func(a, b *int8) bool { return a == nil || a != b || *a == *b })
		},
	})
	findsAll(t, map[string]func(testing.TB){
		"panics with p = nil: nil pointer dereference": func(t testing.TB) {
			prove.ForAll(t, func(p *purse) bool { return p.Coins == p.Coins+0 })
		},
		"counterexample: p = &{Coins:3}": func(t testing.TB) {
			prove.ForAll(t, func(p *purse) bool { return p == nil || p.Coins != 3 })
		},
		"counterexample: from = &{Coins:0}, to = from": func(t testing.TB) {
			prove.ForAll(t, func(from, to *purse) bool {
				prove.Given(from != nil && to != nil && from.Coins < 100 && to.Coins < 100)
				total := int(from.Coins) + int(to.Coins)
				give(from, to, 1)
				return from.Coins > 100 && from != to || int(from.Coins)+int(to.Coins) == total
			})
		},
		"counterexample: c = &0, p = c": func(t testing.TB) {
			prove.ForAll(t, func(c coinCount, p *uint8) bool {
				if c == nil || p == nil {
					return true
				}
				*c, *p = 1, 2
				return *c == 1
			})
		},
		"counterexample: a = &{Coins:0}, b = a": func(t testing.TB) {
			prove.ForAll(t, func(a *purse, b *sealedPurse) bool {
				if a == nil || b == nil {
					return true
				}
				a.Coins, b.Coins = 1, 2
				return a.Coins == 1
			})
		},
		"counterexample: ps = [&{Coins:0} ps[0]]": func(t testing.TB) {
			prove.ForAll(t, func(ps [2]*purse) bool { return ps[0] == nil || ps[0] != ps[1] })
		},
		"counterexample: n = &1, more = [n]": func(t testing.TB) {
			prove.ForAll(t, func(n *int, more []*int) bool {
				return n == nil || *n != 1 || len(more) != 1 || more[0] != n
			})
		},
		"whose keys are *int": func(t testing.TB) {
			prove.ForAll(t, func(m map[*int]int) bool { return len(m) >= 0 })
		},
	})
}

func TestTypesThatContainThemselvesInASliceOrMapAreRefused(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(root tree) bool { return root.Size == root.Size+0 })
	prove.ForAll(r, func(d *folder) bool { return d == nil })
	if assert.Len(t, r.errors, 2) {
		assert.Contains(t, r.errors[0], "leads back to itself by way of a slice or map; ")
		assert.Contains(t, r.errors[1], "leads back to itself by way of a slice or map; ")
	}
}

func TestSameGivesEachFunctionItsOwnPointers(t *testing.T) {
	r := newRecorder(t)
	add := func(a, b *purse) uint8 {
		if a == nil || b == nil {
			return 0
		}
		a.Coins++
		return a.Coins + b.Coins
	}
	prove.Same(r, add, add)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	prove.Same(r, add, func(a, b *purse) uint8 {
		if a == nil || b == nil {
			return 0
		}
		return a.Coins + 1 + b.Coins // wrong if a and b are the same
	})
	prove.Same(r, func(a, b *purse) bool { return false }, func(a, b *purse) bool { return a != nil && a == b })
	prove.Same(r, func(a *purse) uint8 {
		if a != nil {
			a.Coins = 0
		}
		return 0
	}, func(a *purse) uint8 {
		if a == nil {
			return 0
		}
		return a.Coins
	})
	prove.Same(r, func(a *purse, b *sealedPurse) bool { return false }, func(a *purse, b *sealedPurse) bool {
		return a != nil && b != nil && a == (*purse)(b)
	})
	assert.Equal(t, []string{
		"counterexample: a = &{Coins:0}, b = a",
		"counterexample: a = &{Coins:0}, b = a",
		"counterexample: a = &{Coins:1}",
		"counterexample: a = &{Coins:0}, b = a",
	}, r.errors)
}

type lock struct{ code int8 }

type vault struct {
	code  int8
	marks map[string]int8
	inner struct{ owner *purse }
}

func TestStructsWithUnexportedFieldsCanBeInputs(t *testing.T) {
	provesAll(t, map[string]func(testing.TB){
		"every value of the fields": func(t testing.TB) {
			prove.ForAll(t, func(l lock) bool {
				prove.Given(l.code >= 0)
				return l.code/2 <= l.code
			})
		},
		"compared by Same": func(t testing.TB) {
			next := func(l *lock) int8 {
				if l == nil {
					return 0
				}
				l.code++
				return l.code
			}
			prove.Same(t, next, next)
		},
	})
	findsAll(t, map[string]func(testing.TB){
		"counterexample: v = {code:-1 marks:map[] inner:{owner:&{Coins:0}}}": func(t testing.TB) {
			prove.ForAll(t, func(v vault) bool { return v.code >= 0 })
		},
		`counterexample: v = {code:0 marks:map["":-1] inner:{owner:&{Coins:0}}}`: func(t testing.TB) {
			prove.ForAll(t, func(v vault) bool { return v.marks[""] == 0 }, prove.MaxLength(1))
		},
		"counterexample: v = {code:0 marks:map[] inner:{owner:&{Coins:0}}}": func(t testing.TB) {
			prove.Same(t, func(v vault) bool { return v.inner.owner == nil }, func(vault) bool { return true })
		},
	})
}

func TestStructsWithUnexportedFieldsOfAnotherPackageAreRefused(t *testing.T) {
	want := "parameter 1 is time.Location, whose field name is unexported in another package; " +
		"take simpler parameters and build it in the property"
	r := newRecorder(t)
	prove.ForAll(r, func(zone time.Location) bool { return true })
	prove.Same(r, func(time.Location) bool { return true }, func(time.Location) bool { return true })
	assert.Equal(t, []string{"prove.ForAll: property " + want, "prove.Same: " + want}, r.errors)
}

type codeError int

func (codeError) Error() string { return "code" }

type order struct {
	Total uint8
	Err   error
}

var errMissing = errors.New("missing")

func status(err error) int {
	if err == nil {
		return 200
	}
	return 500
}

func TestErrorsCanBeInputs(t *testing.T) {
	provesAll(t, map[string]func(testing.TB){
		"nil or not": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return (status(err) == 200) == (err == nil) })
		},
		"wrapped": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return fmt.Errorf("reading: %w", err) != nil })
		},
		"with a short text": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool {
				prove.Given(err == nil || len(err.Error()) <= 2)
				return err == nil || len(err.Error()) < 3
			})
		},
		"inside a struct": func(t testing.TB) {
			prove.ForAll(t, func(o order) bool { return o.Err != nil || status(o.Err) == 200 })
		},
		"never a type that isn't an error": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { _, ok := any(err).(int); return !ok })
		},
		"never equal to what isn't an error": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return any(err) != any(5) })
		},
	})
	findsAll(t, map[string]func(testing.TB){
		"panics with err = nil: nil pointer dereference": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return err.Error() != "x" || true }, prove.MaxLength(2))
		},
		`counterexample: err = errors.New("no")`: func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return err == nil || err.Error() != "no" }, prove.MaxLength(2))
		},
		`counterexample: o = {Total:0 Err:errors.New("")}`: func(t testing.TB) {
			prove.ForAll(t, func(o order) bool { return o.Err == nil })
		},
		`counterexample: errs = [nil errors.New("")]`: func(t testing.TB) {
			prove.ForAll(t, func(errs [2]error) bool { return errs[0] != nil || errs[1] == nil })
		},
		"string err.Error() may have more than 8 bytes": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return err == nil || len(err.Error()) >= 0 })
		},
		"string err.Error() may have more than 8 bytes; say": func(t testing.TB) {
			prove.Same(t, func(err error) bool { return false }, func(err error) bool { return err != nil && len(err.Error()) > 20 })
		},
		"parameter 1 is interface {}; ": func(t testing.TB) {
			prove.ForAll(t, func(x any) bool { return x == nil })
		},
		"whose keys are error; keys can't hold pointers or errors": func(t testing.TB) {
			prove.ForAll(t, func(m map[error]int) bool { return len(m) >= 0 })
		},
		"can't compare results of type prove_test.order": func(t testing.TB) {
			same := func(o order) order { return o }
			prove.Same(t, same, same)
		},
	})
}

// Each of these is false for some error, though not for one with only a text.
func TestWhatKindOfErrorAnInputIsCannotBeProved(t *testing.T) {
	const kind = "depends on what kind of error an input is"
	for name, prop := range map[string]func(testing.TB){
		"errors.Is": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return !errors.Is(err, errMissing) })
		},
		"errors.Is, wrapped": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return !errors.Is(fmt.Errorf("a: %w", err), errMissing) })
		},
		"errors.Is, as the target": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return !errors.Is(errMissing, err) })
		},
		"errors.As": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { var c codeError; return !errors.As(err, &c) })
		},
		"==": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return err != errMissing })
		},
		"== the other way round": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return errMissing != err })
		},
		"== another input": func(t testing.TB) {
			prove.ForAll(t, func(a, b error) bool { return a == nil || a != b })
		},
		"type assertion": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { _, ok := err.(codeError); return !ok })
		},
		"interface assertion": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { _, ok := err.(interface{ Timeout() bool }); return !ok })
		},
		"type switch": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool {
				switch err.(type) {
				case codeError:
					return false
				}
				return true
			})
		},
		"errors.Unwrap": func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return errors.Unwrap(err) == nil })
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			prop(r)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], "cannot prove: ")
				assert.Contains(t, r.errors[0], kind)
			}
		})
	}
}

func TestAPointerMayPointAtNil(t *testing.T) {
	findsAll(t, map[string]func(testing.TB){
		"counterexample: p = &nil": func(t testing.TB) {
			prove.ForAll(t, func(p **int8) bool { return p == nil || *p != nil })
		},
		"counterexample: s = &nil": func(t testing.TB) {
			prove.ForAll(t, func(s *[]int8) bool { return s == nil || *s != nil }, prove.MaxLength(1))
		},
		"counterexample: m = &nil": func(t testing.TB) {
			prove.ForAll(t, func(m *map[int8]int8) bool { return m == nil || *m != nil }, prove.MaxLength(1))
		},
		"counterexample: err = &nil": func(t testing.TB) {
			prove.ForAll(t, func(err *error) bool { return err == nil || *err != nil })
		},
		"counterexample: p = nil, q = nil": func(t testing.TB) {
			prove.ForAll(t, func(p, q *int8) bool { return p != nil || q != nil })
		},
		"counterexample: p = &&3, q = *p": func(t testing.TB) {
			prove.ForAll(t, func(p **int8, q *int8) bool { return p == nil || *p == nil || **p != 3 || *p != q })
		},
	})
}

func TestPointerParameterCalledNilIsNotTakenForNil(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(nil, p *int) bool { //nolint:predeclared // Go allows it
		var none *int
		return p != none
	})
	assert.Equal(t, []string{"counterexample: nil = &0, p = nil"}, r.errors)
}
