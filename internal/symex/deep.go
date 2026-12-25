package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"

	"github.com/lordtatty/proofs/internal/term"
)

// reflectCall models reflect.DeepEqual, which finds its way round values by
// their types as the program runs.
func (ex *exec) reflectCall(c modelledCall) (value, bool) {
	if c.name != deepEqualName {
		return nil, false
	}
	d := &deepComparison{ex: ex, pos: c.pos()}
	return d.sameHeld(c.n, c.args[0].(*interfaceVal), c.args[1].(*interfaceVal)), true
}

const deepEqualName = "reflect.DeepEqual"

// deepComparison is one call to reflect.DeepEqual. Each of its methods returns
// when that finds a and b the same, which has a meaning only where n is
// reached.
type deepComparison struct {
	ex     *exec
	pos    token.Pos
	depth  int         // how many values the ones being compared are parts of
	within [][2]target // the pairs of variables that they are parts of, each part of the last
}

// maxDepth is how many values inside each other a deepComparison follows. Only
// a slice, map or interface that holds itself has more.
const maxDepth = 100

// same compares two values of type typ.
func (d *deepComparison) same(n *node, typ types.Type, a, b value) *term.Term {
	if n.reach.IsFalse() {
		return term.True()
	}
	d.ex.t.giveUpIfLate()
	d.depth++
	defer func() { d.depth-- }()
	if d.depth > maxDepth {
		d.limitAt(n, term.True(), fmt.Sprintf("compares values more than %d deep", maxDepth), "limit the inputs with prove.Given")
		return term.True()
	}
	if name := typ.String(); name == callType || name == matchType {
		unsupported(d.ex.fn, d.pos, "comparing what is in a "+name) // which has parts that symex doesn't know
	}
	if isBuffer(typ) { // see bufferCall
		unsupported(d.ex.fn, d.pos, "comparing two of bytes.Buffer; compare what their Bytes methods return")
	}
	a, b = d.ex.seen(n, a, typ, d.pos), d.ex.seen(n, b, typ, d.pos)
	switch u := typ.Underlying().(type) {
	case *types.Struct:
		return d.sameParts(n, a, b, func(i int) types.Type { return u.Field(i).Type() })
	case *types.Array:
		return d.sameParts(n, a, b, func(int) types.Type { return u.Elem() })
	case *types.Slice:
		return d.sameSlices(n, u.Elem(), a.(*sliceVal), b.(*sliceVal))
	case *types.Map:
		return d.sameMaps(n, u, a.(*pointerVal), b.(*pointerVal))
	case *types.Pointer:
		return d.samePointers(n, u.Elem(), a.(*pointerVal), b.(*pointerVal))
	case *types.Interface:
		return d.sameHeld(n, a.(*interfaceVal), b.(*interfaceVal))
	case *types.Signature: // it finds no function the same as another, or as itself
		return term.And(a.(*funcVal).isNil, b.(*funcVal).isNil)
	}
	return d.ex.equal(n, d.pos, typ, a, b)
}

// limitAt records that the comparison does something that isn't covered when
// cond holds.
func (d *deepComparison) limitAt(n *node, cond *term.Term, does, remedy string) {
	d.ex.limitAt(n, cond, Site{Pos: position(d.ex.fn, d.pos), Reason: deepEqualName + " " + does, Remedy: remedy})
}

// sameParts compares two structs or arrays. Unlike ==, this includes any blank
// fields.
func (d *deepComparison) sameParts(n *node, a, b value, typeOf func(i int) types.Type) *term.Term {
	same := term.True()
	for i, part := range a.(*compositeVal).parts {
		same = term.And(same, d.same(n, typeOf(i), part, b.(*compositeVal).parts[i]))
	}
	return same
}

func (d *deepComparison) sameSlices(n *node, elem types.Type, a, b *sliceVal) *term.Term {
	alike := term.And(term.Eq(a.array.isNil, b.array.isNil), term.Eq(a.len, b.len))
	itself := term.False() // whether they start at the same place, so that it doesn't look inside
	for _, tg := range a.array.targets {
		itself = term.Or(itself, all(tg.when, b.array.whenAt(tg), term.Eq(a.off, b.off)))
	}
	looks := n.when(term.And(alike, term.Not(itself)))
	if looks.reach.IsFalse() {
		return alike
	}
	as, bs := d.ex.elements(looks, a, elem, d.pos), d.ex.elements(looks, b, elem, d.pos)
	same := term.True()
	for i := range min(len(as), len(bs)) {
		isElement := term.Slt(term.Int(64, int64(i)), a.len)
		same = term.And(same, term.Implies(isElement, d.same(looks.when(isElement), elem, as[i], bs[i])))
	}
	return term.And(alike, term.Or(itself, same))
}

func (d *deepComparison) sameMaps(n *node, typ *types.Map, a, b *pointerVal) *term.Term {
	entries, others := d.ex.entries(n, a, d.pos), d.ex.entries(n, b, d.pos)
	alike := term.And(term.Eq(a.isNil, b.isNil), term.Eq(entries.size, others.size))
	itself := samePointer(a, b)
	looks := n.when(term.And(alike, term.Not(itself)))
	same := term.True()
	for _, e := range entries.slots {
		found, val := term.False(), zeroValue(d.ex.fn, typ.Elem(), d.pos)
		for _, other := range others.slots {
			here := d.ex.holds(looks.when(e.used), other, e.key, typ, d.pos)
			found, val = term.Or(found, here), ite(here, other.val, val)
		}
		sameVal := d.same(looks.when(term.And(e.used, found)), typ.Elem(), e.val, val)
		same = term.And(same, term.Implies(e.used, term.And(found, sameVal)))
	}
	return term.And(alike, term.Or(itself, same))
}

func (d *deepComparison) samePointers(n *node, elem types.Type, a, b *pointerVal) *term.Term {
	bothSet := term.And(term.Not(a.isNil), term.Not(b.isNil))
	same := term.Or(term.And(a.isNil, b.isNil), bothSet)
	for _, to := range a.targets {
		for _, other := range b.targets {
			looks := n.when(all(bothSet, to.when, other.when))
			if to.sameVariable(other) || looks.reach.IsFalse() || d.isWithin(to, other) {
				continue
			}
			same = term.And(same, term.Implies(all(bothSet, to.when, other.when), d.sameVariables(looks, elem, to, other)))
		}
	}
	return term.Or(samePointer(a, b), same) // saying the first outright makes for quicker proofs
}

// sameVariables compares what is in two variables of type elem.
func (d *deepComparison) sameVariables(n *node, elem types.Type, a, b target) *term.Term {
	if isZone(a.obj) || isZone(b.obj) {
		d.limitAt(n, term.True(), "compares what is in two time zones", "compare the times with their Equal method")
		return term.True()
	}
	d.within = append(d.within, [2]target{a, b})
	defer func() { d.within = d.within[:len(d.within)-1] }()
	at := func(tg target) value {
		tg.when = term.True()
		return d.ex.loaded(n, &pointerVal{targets: []target{tg}, isNil: term.False()}, elem, d.pos)
	}
	return d.same(n, elem, at(a), at(b))
}

// isWithin reports whether a and b are parts of themselves, as in a circle.
// They are then the same unless there is a difference elsewhere.
func (d *deepComparison) isWithin(a, b target) bool {
	return slices.ContainsFunc(d.within, func(pair [2]target) bool {
		return pair[0].sameVariable(a) && pair[1].sameVariable(b)
	})
}

// sameHeld compares what two interfaces hold.
func (d *deepComparison) sameHeld(n *node, a, b *interfaceVal) *term.Term {
	same := term.And(a.isNil, b.isNil)
	d.ex.refuseMockFailure(a, b, d.pos)
	d.ex.looksInside(n, a, term.Not(b.isNil), d.pos)
	d.ex.looksInside(n, b, term.Not(a.isNil), d.pos)
	for _, h := range a.held {
		for _, other := range b.held {
			looks := n.when(term.And(h.when, other.when))
			var equal *term.Term
			switch {
			case looks.reach.IsFalse(), h.typ == unseenHeld, other.typ == unseenHeld:
				continue
			case isError(h.typ) && isError(other.typ) && (isUnseen(h.typ) || isUnseen(other.typ)):
				equal = d.sameErrors(looks, h, other)
			case types.Identical(h.typ, other.typ):
				equal = d.same(looks, h.typ, h.val, other.val)
			default:
				continue
			}
			same = term.Or(same, all(h.when, other.when, equal))
		}
	}
	return same
}

// sameErrors compares two errors, at least one of which isn't of a type that
// symex can look inside. They are the same if they are one error.
func (d *deepComparison) sameErrors(n *node, a, b held) *term.Term {
	itself := term.False()
	if a.typ == b.typ && a.typ != runtimeError {
		itself = samePointer(a.val.(*pointerVal), b.val.(*pointerVal))
	}
	d.limitAt(n, term.Not(itself), "compares what is in two errors", "compare them with errors.Is")
	return itself
}

// isUnseen reports whether typ stands for errors of types that symex can't look
// inside.
func isUnseen(typ types.Type) bool {
	return typ == modelledError || typ == inputError || typ == runtimeError
}
