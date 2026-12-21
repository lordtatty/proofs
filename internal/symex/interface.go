package symex

import (
	"go/token"
	"go/types"
	"slices"

	"github.com/lordtatty/go-proof/internal/term"
)

// interfaceVal is every type of value an interface may hold, each with when
// it does, and when it is nil instead. Exactly one of those holds at a time,
// unless the code has already panicked.
type interfaceVal struct {
	held  []held
	isNil *term.Term
}

// held is a value of the non-interface type typ.
type held struct {
	when *term.Term
	typ  types.Type
	val  value
}

// holding returns an interface that always holds val.
func holding(typ types.Type, val value) *interfaceVal {
	return &interfaceVal{held: []held{{when: term.True(), typ: typ, val: val}}, isNil: term.False()}
}

// of returns what v holds when it is a typ, or false if it never is.
func (v *interfaceVal) of(typ types.Type) (held, bool) {
	i := slices.IndexFunc(v.held, func(h held) bool { return types.Identical(h.typ, typ) })
	if i < 0 {
		return held{when: term.False(), typ: typ}, false
	}
	return v.held[i], true
}

// iteInterface is "if cond then a else b".
func iteInterface(cond *term.Term, a, b *interfaceVal) *interfaceVal {
	v := &interfaceVal{isNil: term.Ite(cond, a.isNil, b.isNil)}
	for _, h := range slices.Concat(a.held, b.held) {
		if _, done := v.of(h.typ); done {
			continue
		}
		inA, isInA := a.of(h.typ)
		inB, isInB := b.of(h.typ)
		if isInA && isInB {
			h.val = ite(cond, inA.val, inB.val)
		}
		h.when = term.Ite(cond, inA.when, inB.when)
		v.held = append(v.held, h)
	}
	return v
}

// sameHeld is a == b, compared at pos in n: both are nil, or both hold equal
// values of the same type.
func (ex *exec) sameHeld(n *node, pos token.Pos, a, b *interfaceVal) *term.Term {
	same := term.And(a.isNil, b.isNil)
	for _, h := range a.held {
		other, ok := b.of(h.typ)
		if !ok {
			continue
		}
		if !types.Comparable(h.typ) {
			unsupported(ex.fn, pos, "comparing interfaces that may hold a "+h.typ.String()+", which panics")
		}
		equal := ex.equal(n, pos, h.typ, h.val, other.val)
		same = term.Or(same, term.And(term.And(h.when, other.when), equal))
	}
	return same
}
