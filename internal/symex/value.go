package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// value is what a Go value looks like to symex. It is one of:
//
//   - *term.Term, for an integer or bool
//   - *compositeVal
//   - *pointerVal
//   - *sliceVal, for a slice or string
//   - *interfaceVal
//   - *funcVal
//   - *mapVal, which a map points at
//   - *deferVal, the calls that a function has deferred
//   - *unseenVal, for part of an input that can't be known
//   - unseenThing, which only an unseenHeld points at
//   - *errorVal, which only a modelledError or inputError points at
//   - zoneVal, which only a time.Location holds
//   - *threadsVal, which only threadsAt holds
//   - *iterator, for a range loop over a string
//   - *mapIterator, for a range loop over a map
//
// Values are immutable, so they can be shared between paths.
type value any

// compositeVal is a struct or array: one value per field, in declaration
// order, or per element.
type compositeVal struct {
	parts []value
}

// pointerVal is every variable a pointer may point at, each with when it
// does, and when it is nil instead. Exactly one of those holds at a time,
// unless the code has already panicked.
type pointerVal struct {
	targets []target
	isNil   *term.Term

	// table and index are set if this points at the element at index of an
	// array that never changes, whichever that is.
	table *compositeVal
	index *term.Term
}

// target is a variable, or a field or element inside it.
type target struct {
	when *term.Term
	obj  *object
	path []int // field and element indexes leading from obj to what is pointed at
}

func (a target) sameVariable(b target) bool {
	return a.obj == b.obj && slices.Equal(a.path, b.path)
}

// pointerTo returns a pointer that always points at obj.
func pointerTo(obj *object) *pointerVal {
	return &pointerVal{targets: []target{{when: term.True(), obj: obj}}, isNil: term.False()}
}

// tableObject returns the array that never changes, if table is set.
func (p *pointerVal) tableObject() *object {
	if p.table == nil {
		return nil
	}
	return p.targets[0].obj
}

// field returns a pointer to field i of the struct p points at. It is never
// nil: when p is, taking the field's address already panics.
func (p *pointerVal) field(i int) *pointerVal {
	f := &pointerVal{isNil: term.False()}
	for _, tg := range p.targets {
		f.targets = append(f.targets, tg.part(i, term.True()))
	}
	if p.table != nil {
		f.table, f.index = &compositeVal{}, p.index
		for _, element := range p.table.parts {
			f.table.parts = append(f.table.parts, element.(*compositeVal).parts[i])
		}
	}
	return f
}

// element returns a pointer to element i of the n-element array p points at.
// It points nowhere when i is out of range.
func (p *pointerVal) element(i *term.Term, n int) *pointerVal {
	e := &pointerVal{isNil: term.False()}
	first, end := 0, n
	if i.Kind() == term.KindConst { // it is quicker not to look at the others, in long text
		first = int(min(i.Value(), uint64(n)))
		end = min(first+1, n)
	}
	for k := first; k < end; k++ {
		here := term.Eq(i, term.Const(i.Sort(), uint64(k)))
		if here.IsFalse() {
			continue
		}
		for _, tg := range p.targets {
			e.targets = append(e.targets, tg.part(k, here))
		}
	}
	if from := p.targets; len(from) == 1 && from[0].when.IsTrue() && from[0].obj.fixed != nil && len(e.targets) > 1 {
		e.table, e.index = memory{}.at(from[0]).(*compositeVal), i
	}
	return e
}

// part returns part i of tg, pointed at only when also holds too.
func (tg target) part(i int, also *term.Term) target {
	return target{when: term.And(tg.when, also), obj: tg.obj, path: append(slices.Clone(tg.path), i)}
}

// when returns p, pointing at anything only where cond holds.
func (p *pointerVal) when(cond *term.Term) *pointerVal {
	q := &pointerVal{isNil: p.isNil}
	for _, tg := range p.targets {
		tg.when = term.And(tg.when, cond)
		q.targets = append(q.targets, tg)
	}
	return q
}

// whenAt is when p points at the same variable as tg.
func (p *pointerVal) whenAt(tg target) *term.Term {
	for _, own := range p.targets {
		if own.sameVariable(tg) {
			return own.when
		}
	}
	return term.False()
}

// itePointer is "if cond then a else b".
func itePointer(cond *term.Term, a, b *pointerVal) *pointerVal {
	p := &pointerVal{isNil: term.Ite(cond, a.isNil, b.isNil)}
	inA, inB, inP := newWhens(a.targets), newWhens(b.targets), newWhens(nil)
	for _, tg := range slices.Concat(a.targets, b.targets) {
		if _, done := inP.at(tg); done {
			continue
		}
		whenA, _ := inA.at(tg)
		whenB, _ := inB.at(tg)
		tg.when = term.Ite(cond, whenA, whenB)
		p.targets = append(p.targets, tg)
		inP.add(tg)
	}
	return p
}

// whens says when a pointer points at each of its targets. A pointer into a list
// of lists can have hundreds, so they are kept by object.
type whens map[*object][]target

func newWhens(targets []target) whens {
	w := whens{}
	for _, tg := range targets {
		w.add(tg)
	}
	return w
}

func (w whens) add(tg target) { w[tg.obj] = append(w[tg.obj], tg) }

// at returns when the pointer points at the same variable as tg, and whether it
// ever does.
func (w whens) at(tg target) (*term.Term, bool) {
	for _, own := range w[tg.obj] {
		if own.sameVariable(tg) {
			return own.when, true
		}
	}
	return term.False(), false
}

// inputs makes the unknown values a function is called with.
type inputs struct {
	fn        *ssa.Function
	pkg       string // the path of the package whose test this is for; see hides
	maxLength int    // how many elements each slice or map has room for
	maxNested int    // likewise, in types that contain themselves by way of one; see limitOn
	texts     bound  // how many bytes each string has room for

	exists *term.Term   // when the value being made is part of the input, not past a slice's end
	vars   []*term.Term // every variable made so far
	mem    memory       // the arrays behind the slices made so far
	long   []Site       // when a slice, map or string is longer than it has room for
	assume *term.Term   // what holds for every real Go value, such as len >= 0
	zones  *zones       // the time zones that times may be in
	spans  *spans       // where to say how long each slice, string or map can be

	pointers []inputPointer // every pointer made so far
	making   []string       // those whose own variable is being made, outermost first
	regions  []region       // what they and the slices made so far lead to
	links    *links         // which of the pointers may point inside something else

	elsewhere []Site       // when the inputs are something that a test can't make
	errors    []*errorVal  // every error made so far
	leading   []types.Type // what each pointer, slice or map that leads to the value being made is of

	branching map[types.Type]bool // see branches
	branch    types.Type          // the first type leading to the value being made that branches, if any
	branched  int                 // how many variables such types led to so far

	giveUpIfLate func()
}

// bound is how much of an input of unknown length to keep, and what to call it
// to the user.
type bound struct {
	most       int
	kind, unit string // such as "slice" and "elements"
	remedy     string // what to do about a longer one
	tooDeep    string // why there is no room for any, if so
	ofText     bool
}

// upTo is the bound on a slice or map with elements of type elem.
func (in *inputs) upTo(kind, unit string, elem types.Type) bound {
	b := bound{most: in.room(elem), kind: kind, unit: unit, remedy: longInputRemedy}
	if b.most == 0 {
		b.tooDeep = in.tooDeep(elem)
	}
	return b
}

type inputPointer struct {
	name   string
	typ    types.Type
	val    *pointerVal
	exists *term.Term // when it is part of the input
	isNil  *term.Term
	own    *object // what it points at if nothing else does
	sameAs []SameAs
	others []inputPointer // those in sameAs
	inside *Insides       // nil if links says it never points inside anything else
}

// params returns a value for each of fn's parameters, and its description
// under the given name.
func (in *inputs) params(names []string) (params []Input, args []value) {
	for i, p := range in.fn.Params {
		if m, ok := p.Type().Underlying().(*types.Map); ok {
			refuseFloatKeys(in.fn, m.Key(), p.Pos())
		}
		arg, param := in.value(names[i], p.Type(), p.Pos())
		if _, ok := arg.(*unseenVal); ok {
			unsupported(in.fn, p.Pos(), "type "+p.Type().String())
		}
		args, params = append(args, arg), append(params, param)
	}
	return params, args
}

// paramNames returns a different name for each of fn's parameters.
func paramNames(fn *ssa.Function) []string {
	var names []string
	for i, p := range fn.Params {
		name := p.Name()
		if name == "_" {
			name = fmt.Sprintf("input %d", i+1)
		}
		names = append(names, name)
	}
	return names
}

// value returns a value of type typ in which every integer and bool is an
// unknown, and the description of those unknowns.
func (in *inputs) value(name string, typ types.Type, pos token.Pos) (value, Input) {
	switch {
	case isTime(typ):
		return in.time(name)
	case isZonePointer(typ):
		return in.zone(name)
	case in.isUnseenKind(typ):
		return in.unseen(name, typ, kindWhy)
	}
	refuseZone(typ)
	switch u := typ.Underlying().(type) {
	case *types.Struct:
		v, desc := &compositeVal{}, Input{Name: name}
		for f := range u.Fields() {
			part, partDesc := in.field(name+"."+f.Name(), f, pos)
			v.parts, desc.Parts = append(v.parts, part), append(desc.Parts, partDesc)
		}
		return v, desc
	case *types.Slice:
		return in.slice(name, u.Elem(), pos)
	case *types.Map:
		return in.mapping(name, u, pos)
	case *types.Pointer:
		return in.pointer(name, typ, u.Elem(), pos)
	case *types.Array:
		v, desc := &compositeVal{}, Input{Name: name}
		for i := range arrayLen(in.fn, u, pos) {
			part, partDesc := in.value(fmt.Sprintf("%s[%d]", name, i), u.Elem(), pos)
			v.parts, desc.Parts = append(v.parts, part), append(desc.Parts, partDesc)
		}
		return v, desc
	case *types.Interface:
		if types.Identical(typ, errorType) {
			return in.err(name, pos)
		}
		return in.held(name, typ)
	case *types.Signature:
		return in.function(name)
	}
	if isString(typ) {
		return in.text(name, pos)
	}
	v := in.variable(name, sortOf(in.fn, typ, pos))
	return v, Input{Name: name, Var: v}
}

// field is value for the field f of a struct.
func (in *inputs) field(name string, f *types.Var, pos token.Pos) (value, Input) {
	if in.hides(f) {
		return in.unseen(name, f.Type(), hiddenWhy)
	}
	if in.isUnread(f) {
		return in.unread(name, f)
	}
	return in.value(name, f.Type(), pos)
}

// pointer returns an unknown pointer of type typ. It is nil, equal to an
// earlier one that may point at the same variable, or the only one to a
// variable of its own. If the code could tell, it may also point inside
// something else, which linkInputs sees to once everything is made.
func (in *inputs) pointer(name string, typ, elem types.Type, pos token.Pos) (*pointerVal, Input) {
	desc := Input{Name: name, IsNil: in.variable(name+" is nil", term.Bool)}
	exists, same := in.exists, term.False()
	p := inputPointer{name: name, typ: typ, exists: exists, isNil: desc.IsNil}
	for _, other := range in.pointers {
		if mayAlias(other.typ, typ) {
			equal := in.variable(name+"=="+other.name, term.Bool)
			possible := term.And(term.Not(desc.IsNil), term.And(other.exists, term.Not(other.val.isNil)))
			in.assume = term.And(in.assume, term.Implies(equal, possible))
			in.assume = term.And(in.assume, term.Not(term.And(equal, same))) // equal to one at most
			desc.SameAs, same = append(desc.SameAs, SameAs{When: equal, Name: other.name}), term.Or(same, equal)
			p.others = append(p.others, other)
		}
	}

	in.exists = term.And(exists, term.Not(term.Or(desc.IsNil, same)))
	if in.links.spots[name] > 0 {
		p.inside = &Insides{Spot: term.Var("where "+name+" points", term.BV(spotBits))}
		in.vars = append(in.vars, p.inside.Spot)
		in.assume = term.And(in.assume, term.Implies(term.Not(p.inside.is(0)), in.exists))
		in.exists = term.And(in.exists, p.inside.is(0))
	}
	obj := &object{name: name, touched: newTouched()}
	inner := pointeeName(name, elem)
	p.own, p.sameAs, desc.Inside = obj, desc.SameAs, p.inside
	p.val = p.pointsAt(nilWhen(desc.IsNil, obj))
	// This comes before what it points at, which may lead back to it.
	in.pointers = append(in.pointers, p)
	in.making = append(in.making, name)
	in.regions = append(in.regions, region{at: target{when: in.exists, obj: obj}, typ: elem, name: inner, isPointee: true, under: slices.Clone(in.making)})
	in.mem[obj], desc.Parts = in.pointee(obj, inner, elem, pos)
	in.making = in.making[:len(in.making)-1]
	in.exists = exists
	return p.val, desc
}

// pointsAt returns what p points at, given where that is when it isn't equal to
// an earlier pointer.
func (p inputPointer) pointsAt(val *pointerVal) *pointerVal {
	for i, other := range p.others {
		val = itePointer(p.sameAs[i].When, other.val, val)
	}
	return val
}

// pointee returns what obj, a variable of type elem that a pointer leads to,
// holds, and describes it. That is anything at all if obj comes after as many
// others of its type as are kept, each leading to the next.
func (in *inputs) pointee(obj *object, name string, elem types.Type, pos token.Pos) (value, []Input) {
	if in.isDeep(elem) {
		obj.tooFar = true
		in.long = append(in.long, Site{
			When:   in.exists,
			Pos:    position(in.fn, pos),
			Reason: in.tooDeep(elem),
			Remedy: longInputRemedy,
		})
		if !hasZero(elem) {
			return unseenPart(unseenVal{name: name, typ: elem, why: ", which is further than is covered", remedy: longInputRemedy}), nil
		}
		return zeroValue(in.fn, elem, pos), nil
	}
	var held value
	var desc Input
	in.within(elem, pos, func() { held, desc = in.value(name, elem, pos) })
	return held, []Input{desc}
}

// mayAlias reports whether pointers of types a and b can point at the same
// variable. Go converts between pointers to types with the same underlying type.
func mayAlias(a, b types.Type) bool {
	return sameVariables(a.Underlying().(*types.Pointer).Elem(), b.Underlying().(*types.Pointer).Elem())
}

// sameVariables is mayAlias for pointers to a and to b.
func sameVariables(a, b types.Type) bool {
	return types.IdenticalIgnoreTags(a.Underlying(), b.Underlying())
}

// slice returns an unknown slice.
func (in *inputs) slice(name string, elem types.Type, pos token.Pos) (*sliceVal, Input) {
	array := &object{name: name, grows: true, touched: newTouched()}
	elems, desc := in.sequence(array, in.upTo("slice", "elements", elem), elem, pos)
	in.mem[array] = elems
	for i := range elems.parts {
		isElement := term.And(in.exists, term.Slt(term.Int(64, int64(i)), desc.Len))
		in.regions = append(in.regions, region{
			at: target{when: isElement, obj: array, path: []int{i}}, typ: elem, name: fmt.Sprintf("%s[%d]", name, i),
			isElement: true, under: slices.Clone(in.making),
		})
	}

	desc.IsNil = in.variable(name+" is nil", term.Bool)
	in.assume = term.And(in.assume, term.Implies(desc.IsNil, term.Eq(desc.Len, term.Int(64, 0))))
	return &sliceVal{
		array: nilWhen(desc.IsNil, array), off: term.Int(64, 0),
		len: desc.Len, cap: desc.Len, capIsMin: term.Not(desc.IsNil),
	}, desc
}

// text returns an unknown string.
func (in *inputs) text(name string, pos token.Pos) (*sliceVal, Input) {
	array := &object{name: name}
	bytes, desc := in.sequence(array, in.texts, byteType, pos)
	array.fixed = bytes
	return &sliceVal{
		array: pointerTo(array), off: term.Int(64, 0),
		len: desc.Len, cap: desc.Len, capIsMin: term.False(),
	}, desc
}

// err returns an unknown error, which may be nil.
func (in *inputs) err(name string, pos token.Pos) (*interfaceVal, Input) {
	desc := Input{Name: name, IsNil: in.variable(name+" is nil", term.Bool)}
	exists, before := in.exists, len(in.long)
	in.exists = term.And(exists, term.Not(desc.IsNil))
	text, textDesc := in.text(name+".Error()", pos)
	in.exists = exists
	e := &errorVal{text: text, long: slices.Clone(in.long[before:])}
	in.long = in.long[:before]
	in.errors, desc.Parts = append(in.errors, e), []Input{textDesc}

	v := holding(inputError, pointerTo(&object{name: name, fixed: e}))
	return iteInterface(desc.IsNil, &interfaceVal{isNil: term.True()}, v), desc
}

// sequence returns the elements of array that b keeps, and describes it with an
// unknown length.
func (in *inputs) sequence(array *object, b bound, elem types.Type, pos token.Pos) (*compositeVal, Input) {
	elems, desc := &compositeVal{}, Input{Name: array.name, Len: in.length(array, b, pos)}
	in.each(desc.Len, b, elem, pos, func(i int) {
		part, partDesc := in.value(fmt.Sprintf("%s[%d]", array.name, i), elem, pos)
		elems.parts, desc.Parts = append(elems.parts, part), append(desc.Parts, partDesc)
	})
	return elems, desc
}

// length returns the unknown length of obj, of which only the elements in b are
// kept.
func (in *inputs) length(obj *object, b bound, pos token.Pos) *term.Term {
	reason := b.tooDeep
	if reason == "" {
		reason = fmt.Sprintf("%s %s may have more than %d %s", b.kind, obj.name, b.most, b.unit)
	}
	length := in.variable("len("+obj.name+")", term.BV(64))
	in.assume = term.And(in.assume, term.Sge(length, term.Int(64, 0)))
	in.spans.numbers[length] = span{low: 0, high: int64(b.most)}
	obj.cutOff, obj.kept, obj.ofText = term.Sgt(length, term.Int(64, int64(b.most))), b.most, b.ofText
	in.long = append(in.long, Site{
		When:   term.And(in.exists, obj.cutOff),
		Pos:    position(in.fn, pos),
		Reason: reason,
		Remedy: b.remedy,
		OfText: b.ofText,
	})
	return length
}

// covered is when the inputs are possible, and none is too long.
func (in *inputs) covered() *term.Term {
	covered := in.assume
	for _, s := range in.long {
		covered = term.And(covered, term.Not(s.When))
	}
	for _, e := range in.errors {
		for _, s := range e.long {
			covered = term.And(covered, term.Not(s.When))
		}
	}
	return covered
}

// each calls build for each element that b keeps of something with this length,
// to make its value, of type elem.
func (in *inputs) each(length *term.Term, b bound, elem types.Type, pos token.Pos, build func(i int)) {
	exists := in.exists
	defer func() { in.exists = exists }()
	for i := range b.most {
		in.exists = term.And(exists, term.Slt(term.Int(64, int64(i)), length))
		if _, ok := elem.Underlying().(*types.Pointer); ok {
			build(i) // pointee calls within
		} else {
			in.within(elem, pos, func() { build(i) })
		}
	}
}

// mapping returns an unknown map.
func (in *inputs) mapping(name string, typ *types.Map, pos token.Pos) (*pointerVal, Input) {
	refuseFloatKeys(in.fn, typ.Key(), pos)
	obj := &object{name: name}
	entries := in.upTo("map", "entries", typ.Elem())
	desc := Input{Name: name, Len: in.length(obj, entries, pos)}
	m := &mapVal{size: desc.Len}
	in.each(desc.Len, entries, typ.Elem(), pos, func(i int) {
		key, keyDesc := in.value(fmt.Sprintf("key %d of %s", i+1, name), typ.Key(), pos)
		val, valDesc := in.value(fmt.Sprintf("value %d of %s", i+1, name), typ.Elem(), pos)
		m.slots = append(m.slots, slot{used: term.Slt(term.Int(64, int64(i)), desc.Len), key: key, val: val})
		desc.Keys, desc.Parts = append(desc.Keys, keyDesc), append(desc.Parts, valDesc)
	})
	in.mem[obj] = m
	in.assumeDifferentKeys(m, typ, pos)

	desc.IsNil = in.variable(name+" is nil", term.Bool)
	in.assume = term.And(in.assume, term.Implies(desc.IsNil, term.Eq(desc.Len, term.Int(64, 0))))
	return nilWhen(desc.IsNil, obj), desc
}

// assumeDifferentKeys rules out two entries of m with the same key. It leaves
// out inputs with parts that are too long, as those aren't known in full.
func (in *inputs) assumeDifferentKeys(m *mapVal, typ *types.Map, pos token.Pos) {
	allKept := in.covered()
	ex := &exec{fn: in.fn, t: &translator{spans: in.spans, links: in.links}}
	n := &node{reach: term.True(), mem: in.mem}
	for i, s := range m.slots {
		for _, earlier := range m.slots[:i] {
			same := ex.equal(n, pos, typ.Key(), s.key, earlier.key)
			in.assume = term.And(in.assume, term.Implies(term.And(allKept, s.used), term.Not(same)))
		}
	}
}

func (in *inputs) variable(name string, s term.Sort) *term.Term {
	v := term.Var(name, s)
	in.vars = append(in.vars, v)
	if in.branch != nil {
		in.branched++
	}
	return v
}

// zeroValue returns what a variable of type typ holds before it is assigned.
func zeroValue(fn *ssa.Function, typ types.Type, pos token.Pos) value {
	if typ.String() == "$ssa.deferStack" { // from ssa:deferstack, and not used
		return &pointerVal{isNil: term.True()}
	}
	switch u := typ.Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Chan:
		return &pointerVal{isNil: term.True()}
	case *types.Slice:
		return nilSlice()
	case *types.Interface:
		return &interfaceVal{isNil: term.True()}
	case *types.Signature:
		return &funcVal{isNil: term.True()}
	case *types.Struct:
		v := &compositeVal{}
		for f := range u.Fields() {
			v.parts = append(v.parts, zeroPart(fn, f.Type(), pos))
		}
		return v
	case *types.Array:
		return zeroArray(fn, u.Elem(), arrayLen(fn, u, pos), pos)
	case *types.Basic:
		if isString(u) {
			return constantString(fn, "", pos)
		}
	}
	return term.Const(sortOf(fn, typ, pos), 0)
}

func zeroArray(fn *ssa.Function, elem types.Type, n int, pos token.Pos) *compositeVal {
	return &compositeVal{parts: slices.Repeat([]value{zeroPart(fn, elem, pos)}, n)}
}

// maxArrayLen is the longest array symex takes on; each element is a value of
// its own, so longer ones would take too much time and memory.
const maxArrayLen = 1024

// maxTextLen is the longest constant text symex takes on. It is more than maxArrayLen, as
// code often passes long text on without looking at it, which costs little.
const maxTextLen = 1 << 16

func arrayLen(fn *ssa.Function, typ *types.Array, pos token.Pos) int {
	if typ.Len() > maxArrayLen {
		unsupported(fn, pos, fmt.Sprintf("array of more than %d elements", maxArrayLen))
	}
	return int(typ.Len())
}

// ite is "if cond then a else b" for two values of the same Go type.
func ite(cond *term.Term, a, b value) value {
	if a == b {
		return a
	}
	if eitherUnseen(a, b) {
		return iteUnseen(cond, a, b)
	}
	switch a := a.(type) {
	case *term.Term:
		return term.Ite(cond, a, b.(*term.Term))
	case *compositeVal:
		b := b.(*compositeVal)
		v := &compositeVal{}
		for i := range min(len(a.parts), len(b.parts)) {
			v.parts = append(v.parts, ite(cond, a.parts[i], b.parts[i]))
		}
		// One is longer if append grew it on that path only. Nothing on the
		// other path reaches the extra elements.
		longer := a
		if len(b.parts) > len(a.parts) {
			longer = b
		}
		v.parts = append(v.parts, longer.parts[len(v.parts):]...)
		return v
	case *pointerVal:
		return itePointer(cond, a, b.(*pointerVal))
	case *sliceVal:
		return iteSlice(cond, a, b.(*sliceVal))
	case *interfaceVal:
		return iteInterface(cond, a, b.(*interfaceVal))
	case *funcVal:
		return iteFunc(cond, a, b.(*funcVal))
	case *mapVal:
		return iteMap(cond, a, b.(*mapVal))
	case *deferVal:
		return iteDefers(cond, a, b.(*deferVal))
	case *threadsVal:
		return iteThreads(cond, a, b.(*threadsVal))
	case *iterator, *mapIterator:
		return a // left over from a loop that has ended, so nothing uses it
	}
	panic(fmt.Sprintf("symex: unexpected value %T", a))
}

// firstWhere returns the value whose condition holds, taking the first if
// several do. It assumes one of them does.
func firstWhere(conds []*term.Term, vals []value) value {
	v := vals[len(vals)-1]
	for i := len(vals) - 2; i >= 0; i-- {
		v = ite(conds[i], vals[i], v)
	}
	return v
}

// equal is a == b for two values of Go type typ, compared at pos in n.
func (ex *exec) equal(n *node, pos token.Pos, typ types.Type, a, b value) *term.Term {
	a, b = ex.seen(n, a, typ, pos), ex.seen(n, b, typ, pos)
	switch u := typ.Underlying().(type) {
	case *types.Pointer:
		if isZeroSize(u.Elem()) {
			unsupported(ex.fn, pos, "comparing pointers to zero-size variables")
		}
		ex.comparesZones(n, a.(*pointerVal), b.(*pointerVal), pos)
		return samePointer(a.(*pointerVal), b.(*pointerVal))
	case *types.Interface:
		return ex.sameHeld(n, pos, a.(*interfaceVal), b.(*interfaceVal))
	case *types.Signature: // Go only compares functions with nil
		return term.And(a.(*funcVal).isNil, b.(*funcVal).isNil)
	case *types.Map, *types.Chan: // Go only compares maps with nil, and only errgroup has channels here
		return samePointer(a.(*pointerVal), b.(*pointerVal))
	case *types.Slice: // Go only compares slices with nil
		return samePointer(a.(*sliceVal).array, b.(*sliceVal).array)
	case *types.Struct:
		if typ.String() == matchType {
			unsupported(ex.fn, pos, "comparing what mock.MatchedBy returns")
		}
		return ex.sameFields(n, pos, u, a.(*compositeVal), b.(*compositeVal))
	case *types.Array:
		eq := term.True()
		for i := range a.(*compositeVal).parts {
			eq = term.And(eq, ex.equal(n, pos, u.Elem(), a.(*compositeVal).parts[i], b.(*compositeVal).parts[i]))
		}
		return eq
	case *types.Basic:
		if isString(u) {
			return ex.sameBytes(n, a.(*sliceVal), b.(*sliceVal), pos)
		}
		if f, ok := formatOf(u); ok {
			return f.Eq(a.(*term.Term), b.(*term.Term))
		}
	}
	return term.Eq(a.(*term.Term), b.(*term.Term))
}

// sameFields is a == b for two structs of type typ, compared at pos in n.
func (ex *exec) sameFields(n *node, pos token.Pos, typ *types.Struct, a, b *compositeVal) *term.Term {
	eq := term.True()
	for i := range typ.NumFields() {
		if typ.Field(i).Name() == "_" {
			continue // Go's == ignores blank fields
		}
		eq = term.And(eq, ex.equal(n, pos, typ.Field(i).Type(), a.parts[i], b.parts[i]))
	}
	return eq
}

// samePointer is when both are nil or both point at the same variable.
func samePointer(a, b *pointerVal) *term.Term {
	same := term.And(a.isNil, b.isNil)
	if len(a.targets) > 0 && len(b.targets) > 0 { // otherwise one of them is just nil
		a.compared()
		b.compared()
	}
	for _, tg := range a.targets {
		same = term.Or(same, term.And(tg.when, b.whenAt(tg)))
	}
	return same
}

// isZeroSize reports whether variables of type typ take no space. Go doesn't
// say whether two of those have different addresses.
func isZeroSize(typ types.Type) bool {
	switch u := typ.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if !isZeroSize(f.Type()) {
				return false
			}
		}
		return true
	case *types.Array:
		return u.Len() == 0 || isZeroSize(u.Elem())
	}
	return false
}
