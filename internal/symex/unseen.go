package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// Inputs can have parts that a proof can't cover every value of, such as what an
// interface holds, or a field that another package keeps to itself. Those are
// accepted all the same, as most code never looks at them: it only copies them.
// Where it does look, the code has gone past a limit.
//
// There are three kinds. An interface may be nil, or hold an unseenHeld. A
// function may be nil, or unseenFunc. Both can be compared with nil. Anything
// else is an unseenVal, which only a variable, or a struct or array, can have in
// it: reading it by itself is looking at it.

// unseenVal is part of an input that can't be known.
type unseenVal struct {
	when  *term.Term // when it is that, rather than what the code has put there since
	since value      // or nil if that never happens
	typ   types.Type

	// For a message: what it is, why it can't be known, to follow the name, and what
	// the user can do about it.
	name, why, remedy string

	// fields is set if that is only because the code hasn't been seen to read those
	// fields. See unread.go.
	fields []*types.Var
}

// unseenHeld is the type of whatever an interface in the inputs holds, unless
// that is an error. Each is a pointer to an object of its own.
var unseenHeld types.Type = types.NewNamed(
	types.NewTypeName(token.NoPos, nil, "value held by an input", nil), types.NewStruct(nil, nil), nil)

// unseenFunc is every function in the inputs.
var unseenFunc = &ssa.Function{}

// unseenThing is what the object that an unseenHeld points at holds.
type unseenThing struct{}

const unseenRemedy = "take it out of the inputs and set it in the property"

// unseen returns part of an input that can't be known, because of why.
func (in *inputs) unseen(name string, typ types.Type, why string) (value, Input) {
	return unseenPart(unseenVal{typ: typ, name: name, why: why, remedy: unseenRemedy}), Input{Name: name, Unseen: true}
}

// unseenPart returns u, or a struct whose fields are unseen if it is one, so that
// code can set some of them.
func unseenPart(u unseenVal) value {
	refuseZone(u.typ)
	s, ok := u.typ.Underlying().(*types.Struct)
	if !ok || isTime(u.typ) { // which symex often uses as a whole
		u.when = term.True()
		return &u
	}
	v := &compositeVal{}
	for f := range s.Fields() {
		part := u
		part.typ, part.name = f.Type(), u.name+"."+f.Name()
		v.parts = append(v.parts, unseenPart(part))
	}
	return v
}

// refuseZone gives up on an input of type typ if that is a time.Location itself, as
// symex only knows of pointers to them.
func refuseZone(typ types.Type) {
	if isZonePointer(types.NewPointer(typ)) {
		panic(&UnsupportedError{What: "an input with a time.Location in it; use a pointer to one"})
	}
}

// hides reports whether f is a field that the property's package can't use. A
// prove.Given there couldn't rule out values that f's package never makes.
func (in *inputs) hides(f *types.Var) bool {
	return !f.Exported() && f.Pkg() != nil && f.Pkg().Path() != in.pkg
}

const (
	hiddenWhy = ", which is unexported in another package"
	kindWhy   = ", whose type is one that a proof can't cover every value of"
)

// isUnseenKind reports whether symex has no way to cover every value of type typ,
// which isn't an interface or a function.
func (in *inputs) isUnseenKind(typ types.Type) bool {
	switch u := typ.Underlying().(type) {
	case *types.Chan:
		return true
	case *types.Basic:
		return u.Info()&types.IsComplex != 0 || u.Kind() == types.UnsafePointer
	case *types.Array:
		return u.Len() > maxArrayLen
	case *types.Map:
		return !in.isPlainKey(u.Key())
	}
	return false
}

// hasZero reports whether zeroValue can make a value of type typ.
func hasZero(typ types.Type) bool {
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsComplex == 0 && u.Kind() != types.UnsafePointer
	case *types.Array:
		return u.Len() <= maxArrayLen
	}
	return true
}

// zeroPart is zeroValue for part of a struct or array, which may be of a type that
// symex has no values of, as long as the code doesn't look at it.
func zeroPart(fn *ssa.Function, typ types.Type, pos token.Pos) value {
	if hasZero(typ) {
		return zeroValue(fn, typ, pos)
	}
	return &unseenVal{when: term.True(), typ: typ, name: "a " + nameOf(typ), why: ", a type that proofs don't cover"}
}

// isPlainKey reports whether typ, the type of a map's keys, is one that symex can
// tell apart: made only of numbers, bools and strings that the property can see.
func (in *inputs) isPlainKey(typ types.Type) bool {
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
	case *types.Array:
		return u.Len() <= maxArrayLen && in.isPlainKey(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if in.hides(f) || !in.isPlainKey(f.Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// held returns an unknown interface that isn't an error: nil, or holding
// something unseen.
func (in *inputs) held(name string, typ types.Type) (*interfaceVal, Input) {
	isNil := in.variable(name+" is nil", term.Bool)
	v := holding(unseenHeld, pointerTo(&object{name: name, fixed: unseenThing{}}))
	if m := sealedBy(typ); m != nil {
		in.elsewhere = append(in.elsewhere, Site{
			When:   term.And(in.exists, term.Not(isNil)),
			Pos:    position(in.fn, in.fn.Pos()),
			Reason: fmt.Sprintf("%s may hold what a test can't make, as %s has the unexported method %s", name, nameOf(typ), m.Name()),
			Remedy: unseenRemedy,
		})
	}
	return iteInterface(isNil, &interfaceVal{isNil: term.True()}, v), Input{Name: name, IsNil: isNil, Unseen: true}
}

// sealedBy returns an unexported method of the interface typ, or nil if it has none.
func sealedBy(typ types.Type) *types.Func {
	for m := range typ.Underlying().(*types.Interface).Methods() {
		if !m.Exported() {
			return m
		}
	}
	return nil
}

// function returns an unknown function, which may be nil.
func (in *inputs) function(name string) (*funcVal, Input) {
	isNil := in.variable(name+" is nil", term.Bool)
	return iteFunc(isNil, &funcVal{isNil: term.True()}, funcOf(unseenFunc)), Input{Name: name, IsNil: isNil, Unseen: true}
}

// iteUnseen is ite where a or b is an unseenVal.
func iteUnseen(cond *term.Term, a, b value) value {
	x, y := asUnseen(a), asUnseen(b)
	v := *x
	if x.when.IsFalse() {
		v = *y
	}
	v.when = term.Ite(cond, x.when, y.when)
	v.fields = slices.Clone(x.fields)
	for _, f := range y.fields {
		if !slices.Contains(v.fields, f) { // or many swaps in a row would make a very long list
			v.fields = append(v.fields, f)
		}
	}
	switch {
	case x.since == nil:
		v.since = y.since
	case y.since == nil:
		v.since = x.since
	default:
		v.since = ite(cond, x.since, y.since)
	}
	if v.when.IsFalse() && v.since != nil {
		return v.since
	}
	return &v
}

func isUnseenVal(v value) bool { _, ok := v.(*unseenVal); return ok }

// eitherUnseen reports whether a or b is an unseenVal.
func eitherUnseen(a, b value) bool { return isUnseenVal(a) || isUnseenVal(b) }

// asUnseen returns v as an unseenVal, which it may never be.
func asUnseen(v value) *unseenVal {
	if u, ok := v.(*unseenVal); ok {
		return u
	}
	return &unseenVal{when: term.False(), since: v}
}

// partOf returns part i of the struct or array v.
func partOf(v value, i int) value {
	u, ok := v.(*unseenVal)
	if !ok {
		return v.(*compositeVal).parts[i]
	}
	part := *u
	part.since = nil
	switch t := u.typ.Underlying().(type) {
	case *types.Struct:
		part.typ, part.name = t.Field(i).Type(), u.name+"."+t.Field(i).Name()
	case *types.Array:
		part.typ, part.name = t.Elem(), fmt.Sprintf("%s[%d]", u.name, i)
	}
	if u.since == nil {
		return &part
	}
	return iteUnseen(u.when, &part, partOf(u.since, i))
}

// inParts returns v, a struct or array, as a compositeVal.
func inParts(v value) *compositeVal {
	u, ok := v.(*unseenVal)
	if !ok {
		return v.(*compositeVal)
	}
	size := 0
	switch t := u.typ.Underlying().(type) {
	case *types.Struct:
		size = t.NumFields()
	case *types.Array:
		if t.Len() > maxArrayLen {
			panic(&UnsupportedError{What: fmt.Sprintf("array of more than %d elements", maxArrayLen)})
		}
		size = int(t.Len())
	}
	whole := &compositeVal{}
	for i := range size {
		whole.parts = append(whole.parts, partOf(u, i))
	}
	return whole
}

// seen returns v, of type typ, for the code at pos to look at. Where v can't be
// known, that goes past a limit. Copying a struct or array isn't looking at what
// is in it.
func (ex *exec) seen(n *node, v value, typ types.Type, pos token.Pos) value {
	u, ok := v.(*unseenVal)
	if !ok {
		return v
	}
	switch typ.Underlying().(type) {
	case *types.Struct, *types.Array:
		if !isTime(typ) {
			return inParts(u)
		}
	}
	ex.t.links.reads(u)
	ex.limitAt(n, u.when, Site{
		Pos:    ex.nearest(n, pos),
		Reason: "the code looks at " + u.name + u.why,
		Remedy: u.remedy,
	})
	if u.since == nil {
		return zeroValue(ex.fn, typ, pos)
	}
	return u.since
}

// nearest returns pos, or if that isn't known, as in what a range loop does, where
// the code near it is.
func (ex *exec) nearest(n *node, pos token.Pos) token.Position {
	if !pos.IsValid() && n.block != nil {
		for _, instr := range n.block.Instrs {
			if pos = instr.Pos(); pos.IsValid() {
				break
			}
		}
	}
	return position(ex.fn, pos)
}

// looksInside records that, where cond holds, the code does something that depends
// on what x holds.
func (ex *exec) looksInside(n *node, x *interfaceVal, cond *term.Term, pos token.Pos) {
	if h, ok := x.of(unseenHeld); ok {
		ex.limitAt(n, term.And(h.when, cond), Site{
			Pos:    ex.nearest(n, pos),
			Reason: "the code uses what " + unseenName(h) + " holds, which could be anything",
			Remedy: unseenRemedy,
		})
	}
}

// unseenName returns the name of the input that h, an unseenHeld, comes from.
func unseenName(h held) string { return h.val.(*pointerVal).targets[0].obj.name }

// callsUnseen records that the code calls a function that is an input, or a method
// of what an interface that is one holds, and returns a result for it to go on with.
func (ex *exec) callsUnseen(n *node, in ssa.CallInstruction, what string) value {
	ex.limitAt(n, term.True(), Site{
		Pos:    ex.nearest(n, in.Pos()),
		Reason: "the code calls " + what + ", which could do anything",
		Remedy: unseenRemedy,
	})
	return zeroResult(ex.fn, in.Common().Signature(), in.Pos())
}

// mayHoldAny reports whether a value of type typ has, or leads to, an interface.
func mayHoldAny(typ types.Type) bool {
	seen := map[string]bool{}
	var look func(typ types.Type) bool
	look = func(typ types.Type) bool {
		if types.IsInterface(typ) {
			return true
		}
		if key := typ.String(); seen[key] {
			return false
		}
		seen[typ.String()] = true
		if m, ok := typ.Underlying().(*types.Map); ok && look(m.Key()) {
			return true
		}
		return slices.ContainsFunc(partTypes(typ), look)
	}
	return look(typ)
}
