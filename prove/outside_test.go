package prove_test

import (
	"context"
	"errors"
	"reflect"
	"slices"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type settings struct {
	limit int
	names []string
	tags  map[string]int
	next  *settings
}

func defaults() settings { return settings{limit: 10, names: []string{"a", "b"}} }

// lookup stands for code that takes a context, but does nothing slow.
func lookup(ctx context.Context, x int) (got int, ok bool) {
	if ctx.Err() != nil {
		return 0, false
	}
	if name, ok := ctx.Value(nameKey{}).(string); ok {
		return len(name), true
	}
	return x, true
}

type nameKey struct{}

func TestPropertyMayUseAContextFromOutsideIt(t *testing.T) {
	r := newRecorder(t)
	ctx := context.Background()
	todo := context.TODO()
	prove.ForAll(r, func(x int) {
		got, ok := lookup(ctx, x)
		prove.Check(ok)
		prove.Check(got == x)
		prove.Check(ctx != todo)
	})
	prove.ForAll(r, func(x int) {
		_, ok := lookup(ctx, x)
		prove.Check(!ok)
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "fails when x = 0")
}

func TestPropertyMayUseValuesWorkedOutFromConstantsOutsideIt(t *testing.T) {
	r := newRecorder(t)
	names := []string{"a", "b"}
	grid := [2][2]int{{1, 2}, {3, 4}}
	ages := map[string]int{"ann": 40, "bob": 50}
	own := settings{limit: 3, names: names, next: &settings{limit: 4}}
	made := defaults()
	errTooBig := errors.New("too big")
	limit := &own.limit
	var unset settings
	size := len(names) * 5
	t.Run("in a subtest", func(t *testing.T) {
		prove.ForAll(r, func(x int, s string) {
			prove.Check(len(names) == 2 && names[1] == "b")
			prove.Check(!slices.Contains(names, s) || s == "a" || s == "b")
			prove.Check(grid[1][0] == 3)
			prove.Check(ages["bob"] == 50 && ages["cat"] == 0)
			prove.Check(own.limit == 3 && own.next.limit == 4 && own.tags == nil)
			prove.Check(limit == &own.limit && &own.names[0] == &names[0])
			prove.Check(made.limit == size && len(made.names) == 2)
			prove.Check(unset.limit == 0 && unset.next == nil)
			prove.Check(errTooBig != nil && errTooBig.Error() == "too big")
		}, prove.MaxLength(2))
	})
	prove.ForAll(r, func(s string) { prove.Check(slices.Contains(names, s)) }, prove.MaxLength(1))
	prove.ForAll(r, func(x int) { prove.Check(reflect.DeepEqual(defaults().names, names)) })
	assert.Equal(t, []string{"proved for all inputs up to length 2", "proved for all inputs"}, r.logs)
	assert.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "fails when")
}

func emptied(list []string) { clear(list) }

func TestValuesFromOutsideThatMayChangeAreNotProved(t *testing.T) {
	r := newRecorder(t)
	changedLater := []string{"a"}
	prove.ForAll(r, func(x int) { prove.Check(changedLater[0] == "a") })
	changedLater[0] = "b"

	byCall := []string{"a"}
	emptied(byCall)
	prove.ForAll(r, func(x int) { prove.Check(byCall[0] == "a") })

	byAlias := []string{"a"}
	alias := byAlias[:1]
	alias[0] = "b"
	readFirst := byAlias[0] + "!"
	alias[0] = "c"
	prove.ForAll(r, func(x int) { prove.Check(byAlias[0] == "a") })
	prove.ForAll(r, func(x int) { prove.Check(readFirst == "c!") })

	readBetween := [1]string{"a"}
	between := readBetween[0] + "!"
	readBetween[0] = "c"
	prove.ForAll(r, func(x int) { prove.Check(readBetween[0] == "c" && between == "c!") })

	byProperty := []string{"a"}
	prove.ForAll(r, func(x int) { byProperty[0] += "b"; prove.Check(byProperty[0] == "ab") })

	inClosure := settings{limit: 1}
	func() { inClosure.limit = 2 }()
	prove.ForAll(r, func(x int) { prove.Check(inClosure.limit == 1) })

	throughPointer := settings{limit: 1}
	p := &throughPointer
	if t.Name() != "" {
		p.limit = 2
	}
	prove.ForAll(r, func(x int) { prove.Check(throughPointer.limit == 1) })
	prove.ForAll(r, func(x int) { prove.Check(p.limit == 1) })

	inMap := map[string]int{"a": 1}
	delete(inMap, "a")
	prove.ForAll(r, func(x int) { prove.Check(inMap["a"] == 1) })

	calls := 0
	count := func() int { calls++; return calls }
	count()
	second := count()
	prove.ForAll(r, func(x int) { prove.Check(second == 1) })

	ctx := context.Background()
	if t.Name() != "" {
		ctx = context.WithValue(ctx, nameKey{}, "long")
	}
	prove.ForAll(r, func(x int) { prove.Check(ctx.Value(nameKey{}) == nil) })

	var last []string
	for _, next := range [][]string{{"a"}, {"b"}} {
		prove.ForAll(r, func(x int) { prove.Check(last == nil) })
		last = next
	}

	grown := append([]string{"a"}, "b")
	spare := append(grown, "c")
	spare[0] = "z"
	prove.ForAll(r, func(x int) { prove.Check(grown[0] == "a") })

	unknown := []string{t.Name()}
	prove.ForAll(r, func(x int) { prove.Check(unknown[0] == "") })

	assert.Empty(t, r.logs)
	for i, e := range r.errors {
		assert.Contains(t, e, "from outside it", i)
	}
	assert.Len(t, r.errors, 16)
}

func TestValueFromOutsideIsTheOneItHasWhenThePropertyRuns(t *testing.T) {
	r := newRecorder(t)
	own := settings{limit: 1}
	own.limit = 2
	names := [2]string{"a", "b"}
	names[0] = "c"
	prove.ForAll(r, func(x int) { prove.Check(own.limit == 2 && names[0] == "c") })
	prove.ForAll(r, func(x int) { prove.Check(own.limit == 1) })
	prove.ForAll(r, func(x int) { prove.Check(names[0] == "a") })
	assert.Len(t, r.logs, 1)
	assert.Len(t, r.errors, 2)
	for _, e := range r.errors {
		assert.Contains(t, e, "fails when")
	}
}

func TestWhatAValueFromOutsideNeedsIsNamedIfItIsNotSupported(t *testing.T) {
	r := newRecorder(t)
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	prove.ForAll(r, func(x int) { prove.Check(ctx != nil) })
	assert.Empty(t, r.logs)
	assert.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "a property that uses ctx from outside it, as working that out needs ")
}
