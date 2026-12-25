package symex

import (
	"cmp"
	"fmt"
	"maps"
	"slices"

	"github.com/lordtatty/proofs/internal/term"
)

// Goroutines that each add to a total leave the same total in any order, but as
// terms, x+a+b and x+b+a are different. alike sees that they are the same, so
// that the solver needn't.

// alike gives terms that are sure to be equal the same number, where it can tell.
type alike struct {
	ids   map[string]int
	known map[*term.Term]int
	parts map[int]joined // what a sum or the like puts together, by its number
	zero  map[int]bool   // which are the number 0

	choices map[int]choice // each "if", by its number
	givens  map[given][]int
	holds   map[int]bool // what is known to hold, or not

	giveUpIfLate func() // as it can take very long
	picks        int
}

// joined is terms put together with kind, in order of their numbers.
type joined struct {
	kind  term.Kind
	parts []int
}

// newAlike returns an alike for code that is only reached where reach holds. It calls
// giveUpIfLate now and then.
func newAlike(reach *term.Term, giveUpIfLate func()) *alike {
	al := &alike{
		giveUpIfLate: giveUpIfLate,
		ids:          map[string]int{}, known: map[*term.Term]int{}, parts: map[int]joined{}, zero: map[int]bool{},
		choices: map[int]choice{}, givens: map[given][]int{},
	}
	al.holds = al.follows(reach, true)
	return al
}

// follows returns some of what holds or doesn't, by its number, where t is is.
func (al *alike) follows(t *term.Term, is bool) map[int]bool {
	kind := t.Kind()
	if kind == term.KindNot {
		return al.follows(t.Args()[0], !is)
	}
	if kind != term.KindAnd && kind != term.KindOr {
		return map[int]bool{al.of(t): is}
	}
	a, b := al.follows(t.Args()[0], is), al.follows(t.Args()[1], is)
	if (kind == term.KindAnd) == is { // both are so
		maps.Copy(a, b)
		return a
	}
	maps.DeleteFunc(a, func(id int, is bool) bool { // only one may be
		other, ok := b[id]
		return !ok || other != is
	})
	return a
}

// sameTerm returns when a and b are equal. It is true if they are sure to be.
func (al *alike) sameTerm(a, b *term.Term) *term.Term {
	if al.of(a) == al.of(b) {
		return term.True()
	}
	return term.Eq(a, b)
}

func (al *alike) id(kind term.Kind, sort term.Sort, rest string) int {
	key := fmt.Sprint(kind, " ", sort, " ", rest)
	id, ok := al.ids[key]
	if !ok {
		id = len(al.ids)
		al.ids[key] = id
	}
	return id
}

// of returns the number of t.
func (al *alike) of(t *term.Term) int {
	if id, ok := al.known[t]; ok {
		return id
	}
	var id int
	switch t.Kind() {
	case term.KindVar:
		id = al.id(t.Kind(), t.Sort(), t.Name())
	case term.KindConst:
		id = al.id(t.Kind(), t.Sort(), fmt.Sprint(t.Value()))
		al.zero[id] = t.Value() == 0 && !t.Sort().IsBool()
	case term.KindAdd, term.KindMul, term.KindBvAnd, term.KindBvOr, term.KindBvXor, term.KindAnd, term.KindOr:
		id = al.join(t.Kind(), t.Sort(), slices.Concat(al.partsOf(t.Kind(), t.Args()[0]), al.partsOf(t.Kind(), t.Args()[1])))
	case term.KindNot:
		if arg := t.Args()[0]; arg.Kind() == term.KindNot {
			id = al.of(arg.Args()[0])
		} else {
			id = al.id(t.Kind(), t.Sort(), fmt.Sprint(al.of(arg)))
		}
	case term.KindSub:
		minus := al.id(term.KindNeg, t.Sort(), fmt.Sprint(al.of(t.Args()[1])))
		id = al.join(term.KindAdd, t.Sort(), append(slices.Clone(al.partsOf(term.KindAdd, t.Args()[0])), minus))
	case term.KindIte:
		id = al.join(term.KindAdd, t.Sort(), al.choose(t.Args()[0], t.Sort(), al.partsOf(term.KindAdd, t.Args()[1]), al.partsOf(term.KindAdd, t.Args()[2])))
	default:
		var args []int
		for _, arg := range t.Args() {
			args = append(args, al.of(arg))
		}
		id = al.id(t.Kind(), t.Sort(), fmt.Sprint(args))
	}
	al.known[t] = id
	return id
}

// partsOf returns the numbers of the terms that t puts together with kind, such as
// those that it adds up, in order.
func (al *alike) partsOf(kind term.Kind, t *term.Term) []int {
	id := al.of(t)
	if j, ok := al.parts[id]; ok && j.kind == kind { // though t may look like something else
		return j.parts
	}
	if kind == term.KindAdd && al.zero[id] {
		return nil
	}
	return []int{id}
}

// join returns the number of parts put together with kind, in any order.
func (al *alike) join(kind term.Kind, sort term.Sort, parts []int) int {
	if len(parts) == 1 {
		return parts[0]
	}
	if len(parts) == 0 {
		return al.of(term.Const(sort, 0))
	}
	slices.SortFunc(parts, cmp.Compare)
	id := al.id(kind, sort, fmt.Sprint(parts))
	al.parts[id] = joined{kind, parts}
	return id
}

// choice is "if cond then a else b", with each of a and b the parts of a sum.
type choice struct {
	cond int
	sort term.Sort
	a, b []int
}

// choose returns the parts of "if cond then a else b", which is of sort.
func (al *alike) choose(cond *term.Term, sort term.Sort, a, b []int) []int {
	args := cond.Args()
	switch cond.Kind() {
	case term.KindNot:
		return al.choose(args[0], sort, b, a)
	case term.KindAnd:
		return al.choose(args[0], sort, al.choose(args[1], sort, a, b), b)
	case term.KindOr:
		return al.choose(args[0], sort, a, al.choose(args[1], sort, a, b))
	}
	return al.pick(choice{al.of(cond), sort, a, b})
}

// pick returns the parts of c. They are what its a and b both add, and then "if
// cond then the rest of a else the rest of b".
func (al *alike) pick(c choice) []int {
	if al.picks++; al.picks%1000 == 0 {
		al.giveUpIfLate()
	}
	if is, ok := al.holds[c.cond]; ok && is {
		return al.given(c.a, c.cond, true)
	} else if ok {
		return al.given(c.b, c.cond, false)
	}
	var both []int
	rest := choice{cond: c.cond, sort: c.sort, b: al.given(c.b, c.cond, false)}
	for _, part := range al.given(c.a, c.cond, true) {
		if i := slices.Index(rest.b, part); i >= 0 {
			both, rest.b = append(both, part), slices.Delete(rest.b, i, i+1)
		} else {
			rest.a = append(rest.a, part)
		}
	}
	if len(rest.a)+len(rest.b) == 0 {
		return both
	}
	id := al.id(term.KindIte, c.sort, fmt.Sprint(c.cond, al.join(term.KindAdd, c.sort, rest.a), al.join(term.KindAdd, c.sort, rest.b)))
	al.choices[id] = rest
	return append(both, id)
}

// given returns what parts come to where cond is known to be is.
func (al *alike) given(parts []int, cond int, is bool) []int {
	var out []int
	for _, part := range parts {
		c, ok := al.choices[part]
		switch {
		case !ok:
			out = append(out, part)
		case c.cond == cond && is:
			out = append(out, c.a...)
		case c.cond == cond:
			out = append(out, c.b...)
		default:
			q := given{part, cond, is}
			if _, done := al.givens[q]; !done {
				al.givens[q] = al.pick(choice{c.cond, c.sort, al.given(c.a, cond, is), al.given(c.b, cond, is)})
			}
			out = append(out, al.givens[q]...)
		}
	}
	return out
}

// given is a question for alike.given.
type given struct {
	part, cond int
	is         bool
}

// sameValue reports whether a and b, which are of the same type, are sure to be
// the same.
func (al *alike) sameValue(a, b value) bool {
	if a == b {
		return true
	}
	if eitherUnseen(a, b) {
		return false
	}
	switch a := a.(type) {
	case *term.Term:
		return al.of(a) == al.of(b.(*term.Term))
	case *compositeVal:
		return slices.EqualFunc(a.parts, b.(*compositeVal).parts, al.sameValue)
	case *pointerVal:
		b := b.(*pointerVal)
		return a.table == nil && b.table == nil && al.of(a.isNil) == al.of(b.isNil) &&
			slices.EqualFunc(a.targets, b.targets, func(x, y target) bool { return x.sameVariable(y) && al.of(x.when) == al.of(y.when) })
	case *sliceVal:
		b := b.(*sliceVal)
		return al.sameValue(a.array, b.array) && al.of(a.off) == al.of(b.off) && al.of(a.len) == al.of(b.len) &&
			al.of(a.cap) == al.of(b.cap) && al.of(a.capIsMin) == al.of(b.capIsMin)
	}
	return false
}
