package symex

import (
	"cmp"
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// A pointer in the inputs may point inside something else: at a field of what
// another one points at, at an element of a slice, or at a package-level
// variable. Most code can't tell. All it could see is that a pointer has some
// address, or that a change made in one place shows in another. So the inputs
// are first made without any such pointers, except those that are equal, which
// inputs.pointer sees to. If the code then compares or changes what one of them
// might have pointed at, everything is made again with those that it could tell.
//
// Leaving the others out is safe. Take an input where p points at some part of
// something, and make p point at a copy of that part instead. The code can only
// tell if it compares p, or if it changes one of the two and uses the other.

// links says which pointers in the inputs may point inside something else, as
// far as the code can tell.
type links struct {
	spots map[string]int // how many places each pointer may point at, by its name

	// What the code has been seen to do, in any translation so far. Names are
	// those of pointers and slices in the inputs, for what they lead to.
	compared       map[string]bool // which pointers it compares
	read, written  map[string]parts
	changesOutside bool // whether it changes anything that isn't in the inputs

	within map[[2]types.Type][][]int // see partsOfType

	readFields map[*types.Var]bool // see unread.go
}

func newLinks() *links {
	return &links{
		spots: map[string]int{}, compared: map[string]bool{},
		read: map[string]parts{}, written: map[string]parts{}, within: map[[2]types.Type][][]int{},
		readFields: map[*types.Var]bool{},
	}
}

// parts is a set of parts of a variable, each by the fields and elements that
// lead to it.
type parts map[string][]int

func (p parts) add(path []int) { p[partKey(path)] = path }

func partKey(path []int) string { return fmt.Sprint(path) }

// overlaps reports whether any of p has the part at path in it, or is in that.
func (p parts) overlaps(path []int) bool {
	for _, part := range p {
		n := min(len(part), len(path))
		if slices.Equal(part[:n], path[:n]) {
			return true
		}
	}
	return false
}

// touched notes what the code does with a variable.
type touched struct {
	isCompared    bool // whether it compares a pointer to it with another
	read, written parts
}

func newTouched() *touched { return &touched{read: parts{}, written: parts{}} }

func (t *touched) reads(at target) {
	if t != nil && !at.when.IsFalse() {
		t.read.add(at.path)
	}
}

func (t *touched) writes(at target) {
	if t != nil && !at.when.IsFalse() {
		t.written.add(at.path)
	}
}

// compared notes that the code compares p with another pointer.
func (p *pointerVal) compared() {
	for _, tg := range p.targets {
		if tg.obj.touched != nil {
			tg.obj.touched.isCompared = true
		}
	}
}

// region is a variable that a pointer may point at, or at a part of.
type region struct {
	at   target // when there is such a variable, and where
	typ  types.Type
	name string // how to write it, or enough of it to write a part of it

	isPointee bool   // whether it is what a pointer in the inputs points at
	isElement bool   // whether it is an element of a slice
	pointer   string // how to write a pointer to all of it, if that isn't & and name
	// under has the pointers in the inputs that lead to it, outermost first. It is
	// there only when each of them points at a variable of its own.
	under []string
}

// spot is one place that a pointer may point at.
type spot struct {
	at      target
	text    string
	isInput bool // whether that is in the inputs
}

// spotBits is how wide Insides.Spot is.
const spotBits = 16

// linked translates a property with every link between its inputs that the code
// could tell.
//
// It also makes every field that the code reads. props are what is being proved.
func linked(opts Options, translate func(*translator) (*Translation, []*inputs), props ...*ssa.Function) *Translation {
	t := newTranslator(opts)
	for _, fn := range props {
		t.links.readsIn(fn)
	}
	for {
		known := len(t.links.readFields)
		tr, ins, err := attempt(func() (*Translation, []*inputs) { return translate(t) })
		switch {
		case len(t.links.readFields) > known:
			clear(t.links.spots) // as there will be more to point at
		case err != nil:
			panic(err)
		case !t.learn(ins):
			return tr
		}
		t.checkAnswers() // as next uses what t worked out
		next := newTranslator(opts)
		next.links, next.shared, next.zones, next.began = t.links, t.shared, t.zones, t.began
		t = next
	}
}

// learn adds what the code did with ins, and reports whether it could tell of
// more links than ins had.
func (t *translator) learn(ins []*inputs) bool {
	l := t.links
	for _, r := range t.outsiders {
		l.changesOutside = l.changesOutside || len(r.at.obj.touched.written) > 0
	}
	for _, in := range ins {
		for _, r := range in.regions {
			obj := r.at.obj
			if l.read[obj.name] == nil {
				l.read[obj.name], l.written[obj.name] = parts{}, parts{}
			}
			maps.Copy(l.read[obj.name], obj.touched.read)
			maps.Copy(l.written[obj.name], obj.touched.written)
			if r.isPointee && obj.touched.isCompared {
				l.compared[obj.name] = true
			}
		}
	}
	more := false
	var outside []region // worked out only if need be, as there can be large tables
	for _, in := range ins {
		for _, p := range in.pointers {
			if outside == nil && l.tellsOutside(p) {
				outside = t.surroundings()
			}
			count := len(in.spotsOf(p, outside))
			more = more || count > l.spots[p.name]
			l.spots[p.name] = count
		}
	}
	return more
}

// link makes the pointers in in point at everything that t.links says. props are
// what in is given to.
func (t *translator) link(in *inputs, props ...closure) {
	t.props = props
	if !slices.ContainsFunc(in.pointers, func(p inputPointer) bool { return p.inside != nil }) {
		return
	}
	t.outsiders = t.surroundings()
	for _, r := range t.outsiders {
		if r.at.obj.touched == nil {
			r.at.obj.touched = newTouched()
		}
	}
	always := in.assume
	in.assume = term.True()
	for _, p := range in.pointers {
		// Those that p may be equal to come before it, so they are done.
		*p.val = *p.pointsAt(in.linked(p, t.outsiders))
	}
	t.covered = term.And(t.covered, in.assume)
	in.assume = term.And(always, in.assume)
}

// linked returns what p points at when it isn't equal to an earlier pointer.
func (in *inputs) linked(p inputPointer, outside []region) *pointerVal {
	val := nilWhen(p.isNil, p.own)
	if p.inside == nil {
		return val
	}
	val.targets[0].when = p.inside.is(0)
	spots := in.spotsOf(p, outside)
	if len(spots) != in.links.spots[p.name] || len(spots) >= 1<<spotBits {
		unsupported(in.fn, token.NoPos, fmt.Sprintf("%s, which may point at any of %d places", p.name, len(spots)))
	}
	in.assume = term.And(in.assume, term.Ule(p.inside.Spot, term.Int(spotBits, int64(len(spots)))))
	var elsewhere []string
	for i, s := range spots {
		here := p.inside.is(i + 1)
		in.assume = term.And(in.assume, term.Implies(here, s.at.when))
		val.targets = append(val.targets, target{when: here, obj: s.at.obj, path: s.at.path})
		part := Inside{Text: s.text}
		if s.isInput {
			part.Of, part.Path = s.at.obj.name, s.at.path
		} else {
			elsewhere = append(elsewhere, s.text)
		}
		p.inside.Parts = append(p.inside.Parts, part)
	}
	if len(elsewhere) > 0 {
		what := elsewhere[0]
		if len(elsewhere) > 1 {
			what = "a pointer to something that the code uses besides its inputs"
		}
		in.elsewhere = append(in.elsewhere, Site{
			// Those are the last ones.
			When:   term.Ugt(p.inside.Spot, term.Int(spotBits, int64(len(spots)-len(elsewhere)))),
			Pos:    position(in.fn, in.fn.Pos()),
			Reason: fmt.Sprintf("%s may be %s", p.name, what),
			Remedy: "if no caller does that, leave it out with prove.Given",
		})
	}
	return val
}

// spotsOf returns the places inside other things that p may point at, as far as
// the code can tell: those in the inputs, then those in outside.
func (in *inputs) spotsOf(p inputPointer, outside []region) []spot {
	l, elem := in.links, p.typ.Underlying().(*types.Pointer).Elem()
	if isZeroSize(elem) {
		return nil
	}
	var spots []spot
	for _, r := range in.regions {
		in.refuseRun(p, r, l.tells(p, r.at.obj.name, r.at.path))
		for _, path := range l.partsOfType(r.typ, elem) {
			if r.isPointee && len(path) == 0 {
				continue // equal pointers
			}
			if l.tells(p, r.at.obj.name, slices.Concat(r.at.path, path)) {
				in.refuseOwn(p, r)
				spots = append(spots, r.spot(path, true))
			}
		}
	}
	if !l.tellsOutside(p) {
		return spots
	}
	for _, r := range outside {
		in.refuseRun(p, r, true)
	}
	found := map[*object]map[string]bool{} // one variable may be in several regions
	for _, r := range outside {
		for _, path := range l.partsOfType(r.typ, elem) {
			s := r.spot(path, false)
			if found[s.at.obj] == nil {
				found[s.at.obj] = map[string]bool{}
			}
			if key := partKey(s.at.path); !found[s.at.obj][key] {
				found[s.at.obj][key] = true
				spots = append(spots, s)
			}
		}
	}
	return spots
}

// refuseRun gives up if p, a pointer to an array, may point at several elements
// in a row of r, as (*[2]int)(s) does, and tells says that the code could tell.
// Such a place is no spot, so a proof would leave those inputs out without
// saying so.
func (in *inputs) refuseRun(p inputPointer, r region, tells bool) {
	array, ok := p.typ.Underlying().(*types.Pointer).Elem().Underlying().(*types.Array)
	if !ok || !tells || isZeroSize(array) {
		return
	}
	if r.isElement && sameVariables(r.typ, array.Elem()) || hasLongerArray(r.typ, array) {
		unsupported(in.fn, token.NoPos, fmt.Sprintf("%s, which may point at %d elements in a row of a slice or a longer array, as (*[%d]%s)(s) does",
			p.name, array.Len(), array.Len(), nameOf(array.Elem())))
	}
}

// hasLongerArray reports whether a variable of type typ has in it an array that
// is longer than run, with elements like its own.
func hasLongerArray(typ types.Type, run *types.Array) bool {
	if isTime(typ) {
		return false
	}
	switch u := typ.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if hasLongerArray(f.Type(), run) {
				return true
			}
		}
	case *types.Array:
		return u.Len() > run.Len() && sameVariables(u.Elem(), run.Elem()) || hasLongerArray(u.Elem(), run)
	}
	return false
}

// refuseOwn gives up if r, which p may point inside, is there only when p points
// at a variable of its own, which another pointer then leads on from. Go can make
// that: a child kept inside its parent, which it points back at, as in
//
//	type Tree struct{ Root Node }
//	type Node struct{ Tree *Tree }
//
// with n = &tree.Root and n.Tree = tree. Here p can't point inside r and have a
// variable of its own that leads to r, so a proof would leave those inputs out
// without saying so. If p is the last pointer on the way, r is in a slice that
// holds itself, which the known gaps leave out.
func (in *inputs) refuseOwn(p inputPointer, r region) {
	if i := slices.Index(r.under, p.name); i >= 0 && i < len(r.under)-1 {
		unsupported(in.fn, token.NoPos, fmt.Sprintf("%s, which may point inside %s, which only it leads to", p.name, strings.TrimPrefix(r.name, "*")))
	}
}

func (r region) spot(path []int, isInput bool) spot {
	s := spot{isInput: isInput, at: target{when: r.at.when, obj: r.at.obj, path: slices.Concat(r.at.path, path)}}
	if len(path) == 0 && r.pointer != "" {
		s.text = r.pointer
	} else {
		s.text = "&" + r.name + partName(r.typ, path)
	}
	return s
}

// partName is how to write the part at path of a value of type typ, after the
// value itself.
func partName(typ types.Type, path []int) string {
	name := ""
	for _, i := range path {
		switch u := typ.Underlying().(type) {
		case *types.Struct:
			name, typ = name+"."+u.Field(i).Name(), u.Field(i).Type()
		case *types.Array:
			name, typ = fmt.Sprintf("%s[%d]", name, i), u.Elem()
		}
	}
	return name
}

// tells reports whether the code could tell p from a pointer to a copy of the
// part at path of what the pointer or slice called name leads to.
func (l *links) tells(p inputPointer, name string, path []int) bool {
	return l.couldTell(p, l.read[name].overlaps(path), l.written[name].overlaps(path))
}

// tellsOutside is tells for something that isn't in the inputs. The code reads
// all of that, as far as this knows.
func (l *links) tellsOutside(p inputPointer) bool { return l.couldTell(p, true, l.changesOutside) }

// couldTell is tells, given whether the code reads and changes the part itself.
func (l *links) couldTell(p inputPointer, reads, changes bool) bool {
	changesP := len(l.written[p.name]) > 0
	usesP := changesP || len(l.read[p.name]) > 0
	return l.compared[p.name] || changesP && (reads || changes) || changes && usesP
}

// partsOfType returns where in a variable of type typ there are variables that a
// pointer to an elem can point at.
func (l *links) partsOfType(typ, elem types.Type) [][]int {
	key := [2]types.Type{typ, elem}
	if found, ok := l.within[key]; ok {
		return found
	}
	var found [][]int
	var look func(typ types.Type, path []int)
	look = func(typ types.Type, path []int) {
		if sameVariables(typ, elem) {
			found = append(found, slices.Clone(path))
			return // it can't have another inside it
		}
		switch u := typ.Underlying().(type) {
		case *types.Struct:
			if isTime(typ) {
				return // only package time can point inside it
			}
			for i := range u.NumFields() {
				look(u.Field(i).Type(), append(path, i))
			}
		case *types.Array:
			for i := range int(min(u.Len(), maxArrayLen)) {
				look(u.Elem(), append(path, i))
			}
		}
	}
	look(typ, nil)
	l.within[key] = found
	return found
}

// surroundings returns every variable that isn't in the inputs but was there
// before the property starts, as far as the code uses it: package-level
// variables, those in the functions around the property, and what they lead to.
func (t *translator) surroundings() []region {
	s := &surroundings{mem: t.seenMem, seen: map[*object]map[string]bool{}}
	globals := slices.SortedFunc(maps.Keys(t.shared), func(a, b *ssa.Global) int {
		return cmp.Or(cmp.Compare(a.Pkg.Pkg.Path(), b.Pkg.Pkg.Path()), cmp.Compare(a.Name(), b.Name()))
	})
	for _, g := range globals {
		name := g.Name()
		if len(t.props) > 0 && g.Pkg != t.props[0].fn.Pkg {
			name = g.Pkg.Pkg.Name() + "." + name
		}
		s.variable(target{obj: t.shared[g]}, g.Type().Underlying().(*types.Pointer).Elem(), name, "")
	}
	for _, prop := range t.props {
		s.closure(prop)
	}
	return s.found
}

type surroundings struct {
	mem   memory
	found []region
	seen  map[*object]map[string]bool
}

// variable adds the variable at at, of type typ, and what it leads to.
func (s *surroundings) variable(at target, typ types.Type, name, pointer string) {
	key := partKey(at.path)
	if s.seen[at.obj][key] || isZone(at.obj) {
		return
	}
	if s.seen[at.obj] == nil {
		s.seen[at.obj] = map[string]bool{}
	}
	s.seen[at.obj][key] = true
	at.when = term.True()
	s.found = append(s.found, region{at: at, typ: typ, name: name, pointer: pointer})
	if !isExpression(at.obj) { // no input can lead inside one
		s.leads(s.mem.at(at), typ, name)
	}
}

// leads adds the variables that v, of type typ and written as name, leads to.
func (s *surroundings) leads(v value, typ types.Type, name string) {
	switch u := typ.Underlying().(type) {
	case *types.Struct:
		for i, part := range v.(*compositeVal).parts {
			s.leads(part, u.Field(i).Type(), name+"."+u.Field(i).Name())
		}
	case *types.Array:
		for i, part := range v.(*compositeVal).parts {
			s.leads(part, u.Elem(), fmt.Sprintf("%s[%d]", name, i))
		}
	case *types.Pointer:
		for _, tg := range v.(*pointerVal).targets {
			s.variable(tg, u.Elem(), pointeeName(name, u.Elem()), name)
		}
	case *types.Slice:
		s.elements(v.(*sliceVal), u, name)
	case *types.Map:
		s.entries(v.(*pointerVal), u, name)
	case *types.Interface:
		for _, h := range v.(*interfaceVal).held {
			if !isUnseen(h.typ) {
				s.leads(h.val, h.typ, fmt.Sprintf("%s.(%s)", name, nameOf(h.typ)))
			}
		}
	case *types.Signature:
		for _, c := range v.(*funcVal).funcs {
			s.closure(c)
		}
	}
}

// elements is leads for a slice.
func (s *surroundings) elements(v *sliceVal, typ *types.Slice, name string) {
	for _, tg := range v.array.targets {
		for i := range s.mem.at(tg).(*compositeVal).parts {
			before := len(s.found)
			s.variable(tg.part(i, term.True()), typ.Elem(), fmt.Sprintf("%s[%d]", name, i), "")
			if len(s.found) > before { // it is new
				s.found[before].isElement = true
			}
		}
	}
}

// entries is leads for a map. No pointer can lead to an entry itself.
func (s *surroundings) entries(v *pointerVal, typ *types.Map, name string) {
	for _, tg := range v.targets {
		for _, slot := range s.mem.at(tg).(*mapVal).slots {
			s.leads(slot.key, typ.Key(), "a key of "+name)
			s.leads(slot.val, typ.Elem(), name+"[...]")
		}
	}
}

// closure adds the variables that c uses from outside it.
func (s *surroundings) closure(c closure) {
	for i, free := range c.free {
		v := c.fn.FreeVars[i]
		if p, isVar := free.(*pointerVal); isVar {
			for _, tg := range p.targets {
				s.variable(tg, v.Type().Underlying().(*types.Pointer).Elem(), v.Name(), "")
			}
		}
	}
}

func isZone(obj *object) bool { _, ok := obj.fixed.(zoneVal); return ok }

// pointeeName is how to write what the pointer written as name points at, a
// variable of type elem, so that the names of its parts can follow.
func pointeeName(name string, elem types.Type) string {
	switch elem.Underlying().(type) {
	case *types.Struct:
		return name
	case *types.Array, *types.Slice, *types.Map:
		return "(*" + name + ")" // as *name[0] is what name[0] points at
	}
	return "*" + name // whether it is nil is another question
}
