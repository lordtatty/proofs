package verdict_test

import (
	"fmt"
	"math"
	"reflect"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
	"github.com/lordtatty/proofs/internal/verdict"
	"github.com/lordtatty/proofs/prove"
)

type leaf struct {
	Size int
	Next *leaf
}

type branch struct {
	Size  int
	Below []branch
}

// hidden stands for what another package keeps to itself.
type hidden struct {
	Number int8
	Text   string
	Real   float32
	Is     bool
	List   []uint16
	At     *hidden
	Two    [2]complex64
	Made   time.Time
	Do     func()
	Any    any
}

type sealed interface{ secret() }

// describer describes inputs as symex does, with room for two of everything and
// for two values in a row in a type that contains itself.
type describer struct {
	tr       *symex.Translation
	pointers map[reflect.Type][]string
}

// wronglyProved returns a translation that says prop is true for every input.
func wronglyProved(prop any) *symex.Translation {
	tr := translated(term.True())
	tr.Params, tr.Vars = nil, nil
	d := describer{tr, map[reflect.Type][]string{}}
	for i := range reflect.TypeOf(prop).NumIn() {
		tr.Params = append(tr.Params, d.input(string(rune('a'+i)), reflect.TypeOf(prop).In(i), 2))
	}
	return tr
}

func (d describer) variable(name string, width int) *term.Term {
	sort := term.Bool
	if width > 0 {
		sort = term.BV(width)
	}
	v := term.Var(name, sort)
	d.tr.Vars = append(d.tr.Vars, v)
	return v
}

func (d describer) input(name string, typ reflect.Type, deep int) symex.Input {
	in := symex.Input{Name: name}
	if typ == reflect.TypeFor[hidden]() || typ.Kind() == reflect.Func || typ.Kind() == reflect.Interface && typ != reflect.TypeFor[error]() {
		in.Unseen = true
		if typ.Kind() != reflect.Struct {
			in.IsNil = d.variable(name+" is nil", 0)
		}
		return in
	}
	part := func(name string, typ reflect.Type, deep int) { in.Parts = append(in.Parts, d.input(name, typ, deep)) }
	switch typ.Kind() {
	case reflect.Struct:
		for field := range typ.Fields() {
			part(name+"."+field.Name, field.Type, deep)
		}
	case reflect.Interface:
		in.IsNil = d.variable(name+" is nil", 0)
		part(name+".Error()", reflect.TypeFor[string](), deep)
	case reflect.Pointer:
		in.IsNil = d.variable(name+" is nil", 0)
		for _, other := range d.pointers[typ] {
			in.SameAs = append(in.SameAs, symex.SameAs{Name: other, When: d.variable(name+"=="+other, 0)})
		}
		d.pointers[typ] = append(d.pointers[typ], name)
		if deep > 0 {
			part("*"+name, typ.Elem(), deep-1)
		}
	case reflect.Slice, reflect.Map, reflect.String:
		in.Len = d.variable("len("+name+")", 64)
		elem := reflect.TypeFor[byte]()
		if typ.Kind() != reflect.String {
			in.IsNil, elem = d.variable(name+" is nil", 0), typ.Elem()
		}
		for i := range 2 {
			if deep == 0 && elem.Kind() == reflect.Struct {
				break
			}
			if typ.Kind() == reflect.Map {
				in.Keys = append(in.Keys, d.input(fmt.Sprintf("key %d of %s", i, name), typ.Key(), deep))
			}
			part(fmt.Sprintf("%s[%d]", name, i), elem, deep-1)
		}
	case reflect.Bool:
		in.Var = d.variable(name, 0)
	default:
		in.Var = d.variable(name, typ.Bits())
	}
	return in
}

// onSmall is the verdict on prop, which a proof says is true, after running it on
// small inputs. reached are some that Given allows.
func onSmall(prop any, tr *symex.Translation, deadline time.Time, reached ...term.Env) verdict.Verdict {
	v, _, _ := verdict.Rechecked(reflect.ValueOf(prop), tr, deadline, verdict.Verdict{Outcome: verdict.Proved, Reached: reached})
	return v
}

func TestWrongProofsAreCaughtByRunningThemOnSmallInputs(t *testing.T) {
	t.Parallel()
	for want, prop := range map[string]any{
		"a = 2":                    func(x int) bool { return x != 2 },
		"a = -9223372036854775808": func(x int) bool { return x >= 0 || -x > 0 },
		"a = 1, b = 1":             func(x, y int64) bool { return x != y || x != 1 },
		"a = 4294967295":           func(x uint32) bool { return x != math.MaxUint32 },
		"a = NaN":                  func(f float64) bool { return f == f },
		"a = -0":                   func(f float32) bool { return f != 0 || !math.Signbit(float64(f)) },
		`a = "ab"`:                 func(s string) bool { return s != "ab" },
		"a = [1 1]":                func(xs []int) bool { return len(xs) != 2 || xs[0] != 1 || xs[1] != 1 },
		"a = nil":                  func(xs []int) bool { return xs != nil },
		"a = map[]":                func(m map[bool]bool) bool { return m == nil || len(m) > 0 },
		"a = map[false:true]":      func(m map[bool]bool) bool { return len(m) != 1 || !m[false] },
		"a = &1, b = a":            func(p, q *int) bool { return p == nil || p != q || *p != 1 },
		"a = &0, b = &0":           func(p, q *int) bool { return p == nil || q == nil || p == q || *p != 0 || *q != 0 },
		"a = &{Next:a}":            func(l *leaf) bool { return l == nil || l.Next != l || l.Size != 0 },
		"a = &{Next:&{Next:a}}": func(l *leaf) bool {
			return l == nil || l.Next == nil || l.Next == l || l.Next.Next != l || l.Size != 0 || l.Next.Size != 0
		},
		`a = errors.New("")`: func(err error) bool { return err == nil || err.Error() != "" },
	} {
		got := onSmall(prop, wronglyProved(prop), time.Time{})
		assert.Equal(t, verdict.Verdict{Outcome: verdict.InternalError, Inputs: want, Reason: "returns false"}, got)
	}
}

func TestInputsTooManyToTryAreMixed(t *testing.T) {
	t.Parallel()
	for name, prop := range map[string]any{
		"a tree with two levels below the top": func(b branch) bool { return len(b.Below) == 0 || len(b.Below[0].Below) == 0 },
		"a time after another in its zone":     func(a, b time.Time) bool { return !a.After(b) || a.Location() != b.Location() },
		"five numbers, two of them the same":   func(a, b, c, d, e int) bool { return a != e || b == c || c == d },
	} {
		tr := wronglyProved(prop)
		if name == "a time after another in its zone" {
			tr = timesTranslated()
		}
		assert.Equal(t, verdict.InternalError, onSmall(prop, tr, time.Time{}).Outcome, name)
	}
}

// timesTranslated is wronglyProved for two times.
func timesTranslated() *symex.Translation {
	tr := translated(term.True())
	tr.Params, tr.Vars = nil, nil
	d := describer{tr: tr}
	for _, name := range []string{"a", "b"} {
		loc := symex.Input{Name: name + ".loc", IsNil: d.variable(name+".loc is nil", 0)}
		for _, zone := range []string{symex.UTCZone, symex.LocalZone} {
			loc.SameAs = append(loc.SameAs, symex.SameAs{Name: zone, When: d.variable(name+".loc=="+zone, 0)})
		}
		tr.Params = append(tr.Params, symex.Input{Name: name, Parts: []symex.Input{
			{Name: name + ".wall", Var: d.variable(name+".wall", 64)}, {Name: name + ".ext", Var: d.variable(name+".ext", 64)}, loc,
		}})
	}
	return tr
}

func TestNumbersThatTheCodeUsesAreTried(t *testing.T) {
	t.Parallel()
	prop := func(a, b, c, d int) bool { return a != 86401 }
	tr := wronglyProved(prop)
	assert.Equal(t, verdict.Proved, onSmall(prop, tr, time.Time{}).Outcome)

	// when the formulas have the number next to it
	tr.Result = term.Not(term.Eq(tr.Params[0].Var, term.Int(64, 86400)))

	assert.Equal(t, verdict.InternalError, onSmall(prop, tr, time.Time{}).Outcome)
}

func TestInputsLikeOneThatGivenAllowsAreTried(t *testing.T) {
	t.Parallel()
	// given inputs that no mix is likely to have three of
	prop := func(a, b, c, d int) bool {
		prove.Given(a == 1234 && b == 5678 && c == 9012)
		return d != 3
	}
	tr := wronglyProved(prop)
	require.Equal(t, verdict.Proved, onSmall(prop, tr, time.Time{}).Outcome)

	got := onSmall(prop, tr, time.Time{}, term.Env{"a": 1234, "b": 5678, "c": 9012, "d": 0})

	assert.Equal(t, "a = 1234, b = 5678, c = 9012, d = 3", got.Inputs)
}

func TestInputsThatMayNeverFinishAreNotRun(t *testing.T) {
	t.Parallel()
	// given a property that loops for ever before Given leaves the input out
	prop := func(a int) bool {
		for a < 0 {
			continue
		}
		prove.Given(a >= 0)
		return a != 2
	}
	tr := wronglyProved(prop)
	tr.Limits = []symex.Site{{When: term.Slt(tr.Params[0].Var, term.Int(64, 0))}}

	assert.Equal(t, "a = 2", onSmall(prop, tr, time.Time{}).Inputs)
}

func TestInputsThatMayNeverFinishForSomeRowOrChoiceAreNotRun(t *testing.T) {
	t.Parallel()
	ran := false
	prop := func(int) bool { ran = true; return true }
	tr := wronglyProved(prop)
	row, choice := term.Var("row", term.BV(64)), term.Var("spare", term.Bool)
	tr.Vars, tr.Choices, tr.Rows = append(tr.Vars, row, choice), []*term.Term{choice}, []symex.Row{{Index: row, Of: []int{0, 4}}}
	tr.Limits = []symex.Site{{When: term.And(choice, term.Eq(row, term.Int(64, 4)))}}

	assert.Equal(t, verdict.Proved, onSmall(prop, tr, time.Time{}).Outcome)

	assert.False(t, ran)
}

func TestARecheckOnSmallInputsStopsAtTheDeadline(t *testing.T) {
	t.Parallel()
	calls := 0
	prop := func(int, int) bool { calls++; time.Sleep(20 * time.Millisecond); return true }

	got := onSmall(prop, wronglyProved(prop), time.Now().Add(100*time.Millisecond))

	assert.Equal(t, verdict.Proved, got.Outcome)
	assert.Less(t, calls, 10)
}

func TestPointersInsideOtherInputsAreTried(t *testing.T) {
	t.Parallel()
	type pair struct{ A, B int }
	insideOf := func(tr *symex.Translation, at int, parts ...symex.Inside) *symex.Translation {
		spot := term.Var("spot", term.BV(16))
		tr.Vars = append(tr.Vars, spot)
		tr.Params[at].Inside = &symex.Insides{Spot: spot, Parts: parts}
		return tr
	}
	ofSlice := func(xs []int, x *int) bool { return len(xs) < 2 || x != &xs[1] }
	ofLater := func(x *int, p *pair) bool { return p == nil || x != &p.B }

	inSlice := onSmall(ofSlice, insideOf(wronglyProved(ofSlice), 1,
		symex.Inside{Text: "&Default"}, symex.Inside{Text: "&a[1]", Of: "a", Path: []int{1}}), time.Time{})
	inLater := onSmall(ofLater, insideOf(wronglyProved(ofLater), 0,
		symex.Inside{Text: "&b.B", Of: "b", Path: []int{1}}), time.Time{})

	assert.Regexp(t, `^a = \[.+ .+\], b = &a\[1\]$`, inSlice.Inputs)
	assert.Regexp(t, `^a = &b\.B, b = &{`, inLater.Inputs)
}

// A proof that is wrong to think that the code never looks at these.
func TestProofsAreRunWithJunkInWhatTheyCannotSee(t *testing.T) {
	for name, prop := range map[string]any{
		"a number":            func(h hidden) bool { return h.Number == 0 },
		"text":                func(h hidden) bool { return h.Text == "" },
		"a float":             func(h hidden) bool { return h.Real == 0 },
		"a bool":              func(h hidden) bool { return !h.Is },
		"a list":              func(h hidden) bool { return h.List == nil },
		"in a list":           func(h hidden) bool { return len(h.List) == 0 || h.List[0] == 0 },
		"what a pointer has":  func(h hidden) bool { return h.At == nil || h.At.Number == 0 },
		"a complex number":    func(h hidden) bool { return h.Two[1] == 0 },
		"a time":              func(h hidden) bool { return h.Made.IsZero() },
		"beside other inputs": func(x int, h *struct{ In []hidden }) bool { return h == nil || len(h.In) < 2 || !h.In[1].Is || x != 3 },
	} {
		t.Run(name, func(t *testing.T) {
			v := onSmall(prop, wronglyProved(prop), time.Time{})
			assert.Equal(t, verdict.InternalError, v.Outcome)
			assert.Equal(t, "returns false", v.Reason)
		})
	}
}

func TestInterfacesAndFunctionsThatAProofCannotSeePanicWhenCalled(t *testing.T) {
	for name, tt := range map[string]struct {
		prop           any
		inputs, reason string
	}{
		"a function": {
			func(f func(int) int) bool { return f == nil || f(1) == 1 },
			"a = some func", "panics: a function that is an input was called",
		},
		"an interface": {
			func(s fmt.Stringer) bool { return s == nil || s.String() == "" },
			"a = some fmt.Stringer", "panics: reflect: StructOf does not support methods of embedded interfaces",
		},
		"not nil": {func(x any) bool { return x == nil }, "a = some value", "returns false"},
	} {
		t.Run(name, func(t *testing.T) {
			v := onSmall(tt.prop, wronglyProved(tt.prop), time.Time{})
			assert.Equal(t, tt.inputs, v.Inputs)
			assert.Equal(t, tt.reason, v.Reason)
		})
	}
}

func TestAnInterfaceThatOnlyItsOwnPackageCanFillIsNilInARecheck(t *testing.T) {
	prop := func(s sealed) bool { return s == nil }
	assert.Equal(t, verdict.Proved, onSmall(prop, wronglyProved(prop), time.Time{}).Outcome)
	prop = func(s sealed) bool { return s != nil }
	assert.Equal(t, "a = nil", onSmall(prop, wronglyProved(prop), time.Time{}).Inputs)
}

func TestTimeZonesAreTried(t *testing.T) {
	for want, prop := range map[string]any{
		"a = nil":                    func(loc *time.Location) bool { return loc != nil },
		"a = time.UTC":               func(loc *time.Location) bool { return loc != time.UTC },
		"a = time.Local":             func(loc *time.Location) bool { return loc != time.Local },
		`a = time.FixedZone("a", 0)`: func(loc *time.Location) bool { return loc == nil || loc == time.UTC || loc == time.Local },
	} {
		tr := wronglyProved(prop)
		tr.Params[0].Parts = nil
		tr.Params[0].SameAs = nil
		for _, name := range []string{symex.UTCZone, symex.LocalZone} {
			when := term.Var("a is "+name, term.Bool)
			tr.Vars = append(tr.Vars, when)
			tr.Params[0].SameAs = append(tr.Params[0].SameAs, symex.SameAs{Name: name, When: when})
		}
		assert.Equal(t, want, onSmall(prop, tr, time.Time{}).Inputs)
	}
}
