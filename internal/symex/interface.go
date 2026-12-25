package symex

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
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
	ex.refuseMockFailure(a, b, pos)
	ex.looksInside(n, a, term.Not(b.isNil), pos)
	ex.looksInside(n, b, term.Not(a.isNil), pos)
	for _, pair := range [][2]*interfaceVal{{a, b}, {b, a}} {
		input, _ := pair[0].of(inputError)
		for _, h := range pair[1].held {
			if isError(h.typ) {
				ex.kindMatters(n, term.And(input.when, h.when), pos)
			}
		}
	}
	for _, h := range a.held {
		other, ok := b.of(h.typ)
		if !ok || h.typ == unseenHeld {
			continue
		}
		if h.typ == runtimeError {
			unsupported(ex.fn, pos, "comparing runtime errors")
		}
		if !types.Comparable(h.typ) {
			unsupported(ex.fn, pos, "comparing interfaces that may hold a "+h.typ.String()+", which panics")
		}
		equal := ex.equal(n, pos, h.typ, h.val, other.val)
		same = term.Or(same, term.And(term.And(h.when, other.when), equal))
	}
	return same
}

// asserted handles x.(T), and x.(T) with a second result.
func (ex *exec) asserted(n *node, in *ssa.TypeAssert) value {
	x := ex.value(n, in.X).(*interfaceVal)
	ex.refuseRuntimeType(x, in.AssertedType, in.Pos())
	ex.askedFor(n, x, in.AssertedType, in.Pos())
	var result value
	var ok *term.Term
	if _, isInterface := in.AssertedType.Underlying().(*types.Interface); isInterface {
		result, ok = ex.implementing(x, in.AssertedType, in.Pos())
	} else {
		zero := zeroValue(ex.fn, in.AssertedType, in.Pos())
		result, ok = zero, term.False()
		if h, may := x.of(in.AssertedType); may {
			result, ok = ite(h.when, h.val, zero), h.when
		}
	}
	if in.CommaOk {
		return &compositeVal{parts: []value{result, ok}}
	}
	ex.panicAt(n, term.Not(ok), in.Pos(), "the interface doesn't hold a "+in.AssertedType.String())
	return result
}

// askedFor records that code asks whether x holds a typ, or something with the
// methods of the interface typ. An error that is an input might.
func (ex *exec) askedFor(n *node, x *interfaceVal, typ types.Type, pos token.Pos) {
	ex.looksInside(n, x, term.True(), pos)
	input, _ := x.of(inputError)
	might := isError(typ)
	if types.IsInterface(typ) {
		might = !ex.implements(inputError, typ, pos)
	}
	if might {
		ex.kindMatters(n, input.when, pos)
	}
}

// implementing returns what x holds when that implements the interface typ,
// or nil, and when it does.
func (ex *exec) implementing(x *interfaceVal, typ types.Type, pos token.Pos) (*interfaceVal, *term.Term) {
	v, ok := &interfaceVal{}, term.False()
	for _, h := range x.held {
		if ex.implements(h.typ, typ, pos) {
			v.held = append(v.held, h)
			ok = term.Or(ok, h.when)
		}
	}
	v.isNil = term.Not(ok)
	return v, ok
}

// implements reports whether a value of type typ, held in an interface, has
// every method of the interface target.
func (ex *exec) implements(typ, target types.Type, pos token.Pos) bool {
	methods := target.Underlying().(*types.Interface)
	switch typ {
	case runtimeError:
		for m := range methods.Methods() {
			if m.Name() != "Error" && m.Name() != "RuntimeError" {
				return false
			}
		}
		return true
	case modelledError, inputError:
	default:
		return types.Implements(typ, methods)
	}
	hasOnlyError, mayUnwrap := true, true
	for m := range methods.Methods() {
		hasOnlyError = hasOnlyError && m.Name() == "Error"
		mayUnwrap = mayUnwrap && (m.Name() == "Error" || m.Name() == "Unwrap")
	}
	if typ == modelledError && !hasOnlyError && mayUnwrap {
		unsupported(ex.fn, pos, "asking whether an error has an Unwrap method; use errors.Is or errors.As")
	}
	return hasOnlyError
}

// invoked calls method on whatever x holds, as part of in, and returns its
// result.
func (ex *exec) invoked(n *node, in ssa.CallInstruction, x *interfaceVal, method *types.Func, args []value) value {
	ex.panicAt(n, x.isNil, in.Pos(), "nil pointer dereference")
	var conds []*term.Term
	for _, h := range x.held {
		conds = append(conds, h.when)
	}
	return ex.eachPath(n, in, conds, func(path *node, i int) value {
		return ex.methodOf(path, in, x.held[i], method, args)
	})
}

func (ex *exec) methodOf(n *node, in ssa.CallInstruction, h held, method *types.Func, args []value) value {
	if h.typ == unseenHeld {
		return ex.callsUnseen(n, in, "a method of what "+unseenName(h)+" holds")
	}
	if h.typ == runtimeError {
		unsupported(ex.fn, in.Pos(), "the text of a runtime error")
	}
	if h.typ == modelledError || h.typ == inputError { // it only has an Error method
		return ex.textOf(h.val.(*pointerVal), in.Pos())
	}
	sel := ex.fn.Prog.MethodSets.MethodSet(h.typ).Lookup(method.Pkg(), method.Name())
	fn := ex.fn.Prog.MethodValue(sel)
	if v, ok := ex.threadCall(modelledCall{n: n, in: in, callee: fn, name: fn.String(), args: slices.Concat([]value{h.val}, args)}); ok {
		return v
	}
	return ex.result(n, in, closure{fn: fn}, slices.Concat([]value{h.val}, args))
}
