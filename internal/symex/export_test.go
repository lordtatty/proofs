package symex

import (
	"fmt"
	"go/token"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// Unrolled is a readable view of a function's unrolled loops.
type Unrolled struct {
	// Steps names each copy of a block, in order: the block, then the round
	// of each loop around it, outermost first, as in "for.body 0 2".
	Steps []string
	// Before lists, for each step, the steps that can lead straight to it.
	Before map[string][]string
	// GivenUp lists the steps after which a loop would go round too often.
	GivenUp []string
}

// Unroll unrolls fn's loops up to max rounds each.
func Unroll(fn *ssa.Function, limit int) Unrolled {
	u := unfold(fn, limit, func() {})
	view := Unrolled{Before: map[string][]string{}}
	for _, n := range u.order {
		view.Steps = append(view.Steps, n.name())
		for _, e := range n.in {
			view.Before[n.name()] = append(view.Before[n.name()], e.from.name())
		}
	}
	for _, e := range u.exits {
		view.GivenUp = append(view.GivenUp, e.from.name())
	}
	return view
}

func (n *node) name() string {
	name := n.block.Comment
	headers := slices.SortedFunc(maps.Keys(n.iters), func(a, b *ssa.BasicBlock) int { return a.Index - b.Index })
	for _, h := range headers {
		name += fmt.Sprint(" ", n.iters[h])
	}
	return name
}

// The memory model, for tests to use directly. Every variable in it is an
// array of 8-bit integers.
type (
	Memory  = memory
	Object  = object
	Pointer = pointerVal
)

// Put makes obj hold vals.
func (m memory) Put(obj *object, vals ...*term.Term) { m[obj] = array(vals) }

// Element returns a pointer to element i of obj, which has n elements.
func Element(obj *object, i *term.Term, n int) *Pointer { return pointerTo(obj).element(i, n) }

// Either returns a where cond holds, and otherwise b.
func Either(cond *term.Term, a, b *Pointer) *Pointer { return itePointer(cond, a, b) }

// Store makes the element p points at hold v.
func (m memory) Store(p *Pointer, v *term.Term) { m.store(p, v) }

// Load returns what the element p points at holds.
func (m memory) Load(p *Pointer) *term.Term { return m.load(p).(*term.Term) }

// Slot returns a pointer to element i of obj[off:].
func (m memory) Slot(obj *object, off, i *term.Term) *Pointer {
	return m.slot(&sliceVal{array: pointerTo(obj), off: off}, i)
}

// Contents returns what every element of obj holds.
func (m memory) Contents(obj *object) []*term.Term {
	var vals []*term.Term
	for _, v := range m[obj].(*compositeVal).parts {
		vals = append(vals, v.(*term.Term))
	}
	return vals
}

// MakeRoom adds an element holding v to obj, if its length isn't known.
func (m memory) MakeRoom(obj *object, v *term.Term) {
	m.makeRoom(pointerTo(obj), array([]*term.Term{v}))
}

// Merged combines a, where cond holds, with b, where it doesn't.
func Merged(cond *term.Term, a, b Memory) Memory {
	return mergedMemory([]*term.Term{cond, term.Not(cond)}, []memory{a, b})
}

// Growing returns a variable whose real length isn't known.
func Growing() *Object { return &object{grows: true} }

func array(vals []*term.Term) *compositeVal {
	v := &compositeVal{}
	for _, val := range vals {
		v.parts = append(v.parts, val)
	}
	return v
}

// LiveAfterCall returns which of fn's parameters may still be used after it
// calls the function called name.
func LiveAfterCall(fn *ssa.Function, name string) []string {
	var live []string
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			call, ok := instr.(*ssa.Call)
			if !ok || call.Call.StaticCallee().Name() != name {
				continue
			}
			after := liveAfter(call)
			for _, p := range fn.Params {
				if after[p] {
					live = append(live, p.Name())
				}
			}
		}
	}
	return live
}

// WrappedArgs is wrappedArgs, for tests.
var WrappedArgs = wrappedArgs

// Known is what symex works out about a term from the span of its inputs.
type Known struct {
	Low, High             int64 // for a number
	CanBeTrue, CanBeFalse bool  // for a condition
}

// KnownOf returns what is known about each of terms, given the lowest and
// highest value of some inputs.
func KnownOf(inputs map[*term.Term][2]int64, terms ...*term.Term) []Known {
	s := newSpans()
	for v, ends := range inputs {
		s.numbers[v] = span{low: ends[0], high: ends[1]}
	}
	var known []Known
	for _, t := range terms {
		if t.Sort().IsBool() {
			is := s.truthOf(t)
			known = append(known, Known{CanBeTrue: is.canBeTrue, CanBeFalse: is.canBeFalse})
		} else {
			is := s.of(t)
			known = append(known, Known{Low: is.low, High: is.high})
		}
	}
	return known
}

// SpelledBy is spelledBy, for digits worth 1, 10, 100 and so on, enough for
// any magnitude of its width.
func SpelledBy(magnitude *term.Term, digits []*term.Term) *term.Term {
	return spelledBy(magnitude, digits, ^uint64(0)>>(64-magnitude.Sort().Width()))
}

// AlikeIfSame is alikeIfSame, for two numbers and their digits.
func AlikeIfSame(a *term.Term, digitsA []*term.Term, b *term.Term, digitsB []*term.Term) *term.Term {
	return alikeIfSame(spelled{number: a, digits: digitsA}, spelled{number: b, digits: digitsB})
}

// FitsAfter is fitsAfter, for the largest number of read's width.
func FitsAfter(read, d *term.Term) *term.Term {
	return fitsAfter(read, d, ^uint64(0)>>(64-read.Sort().Width()))
}

// SortsStably is everything assumed of the order that sort.SliceStable puts
// the elements of a slice of the given length in, where less is a consistent
// ordering. IsConsistent is whether it is one.
func SortsStably(order, less [][]*term.Term, length *term.Term) *term.Term {
	after := make([][]*term.Term, len(less))
	for p := range after {
		for q := range after {
			is := term.False()
			for i := range less {
				for j := range less {
					is = term.Or(is, all(order[p][i], order[q][j], less[i][j]))
				}
			}
			after[p] = append(after[p], is)
		}
	}
	st := sorterOf(less, length)
	return term.And(st.sorts(order, less, true), st.neverLess(after))
}

// IsConsistent is described at SortsStably.
func IsConsistent(less [][]*term.Term, length *term.Term) *term.Term {
	return sorterOf(less, length).isConsistent(less)
}

func sorterOf(less [][]*term.Term, length *term.Term) *sorter {
	return &sorter{s: &sliceVal{len: length}, before: make([]value, len(less))}
}

// SetByLinker is setByLinker, for tests.
var SetByLinker = setByLinker

// Folded is what the model of function name, such as "strings.ToLower", gives
// for args, which are strings or a rune. It returns text, a rune or a bool.
func Folded(name string, args ...any) any {
	ex := &exec{t: newTranslator(Options{})}
	c := modelledCall{n: &node{reach: term.True(), mem: memory{}}, in: &ssa.Call{}, name: name}
	for _, arg := range args {
		switch arg := arg.(type) {
		case string:
			c.args = append(c.args, constantString(nil, arg, token.NoPos))
		case rune:
			c.args = append(c.args, term.Int(32, int64(arg)))
		}
	}
	v, _ := ex.foldCall(c)
	switch v := v.(type) {
	case *sliceVal:
		var text []byte
		for _, b := range ex.elements(c.n, v, byteType, token.NoPos)[:term.Eval(v.len, nil)] {
			text = append(text, byte(term.Eval(b.(*term.Term), nil)))
		}
		return string(text)
	case *term.Term:
		if v.Sort().IsBool() {
			return v.IsTrue()
		}
		return rune(term.Eval(v, nil))
	}
	return nil
}

// CalledBy is calledBy, for tests.
var CalledBy = calledBy

// Rewritten returns name as it should be in the name of a subtest.
func Rewritten(name string) string { return rewritten(name) }

// NoneOf returns when none of some sites happens, given when each does, as often
// as it is asked.
func NoneOf() func(whens ...*term.Term) *term.Term {
	var none noneOf
	return func(whens ...*term.Term) *term.Term {
		var sites []Site
		for _, w := range whens {
			sites = append(sites, Site{When: w})
		}
		return none.of(sites)
	}
}

// NewAlike returns what gives terms the numbers that alike does, for code that is only
// reached where reach holds.
func NewAlike(reach *term.Term, giveUpIfLate func()) func(*term.Term) int {
	return newAlike(reach, giveUpIfLate).of
}

// NewExact returns what gives terms the numbers that exact does.
func NewExact() func(*term.Term) int { return newExact().of }

// MarchYear is what the calendar says about a day of an unknown year that starts
// in March.
type MarchYear struct {
	Century, OfCentury *term.Term // the unknowns
	First              *term.Term // the first day
	Number             *term.Term
	Has, HasNext       *term.Term // whether the year has the day, and the one after it
	Month, OfMonth     *term.Term // of the day
}

// NewMarchYear returns what the calendar says about day, counted from the first
// of a year.
func NewMarchYear(day *term.Term) MarchYear {
	tr := &translator{dates: newCalendar(func() {})}
	d := (&exec{t: tr}).newYear()
	fromMarch, inMonth := month(day)
	return MarchYear{
		Century: d.unknowns[0], OfCentury: d.unknowns[1],
		First: tr.dates.sums.term(d.first), Number: d.year(),
		Has: d.has(day), HasNext: d.has(term.Add(day, number(1))),
		Month: fromMarch, OfMonth: inMonth,
	}
}
