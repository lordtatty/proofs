package symex

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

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

// asserted handles x.(T), and x.(T) with a second result.
func (ex *exec) asserted(n *node, in *ssa.TypeAssert) value {
	x := ex.value(n, in.X).(*interfaceVal)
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
	if typ != modelledError {
		return types.Implements(typ, methods)
	}
	hasOnlyError, mayUnwrap := true, true
	for m := range methods.Methods() {
		hasOnlyError = hasOnlyError && m.Name() == "Error"
		mayUnwrap = mayUnwrap && (m.Name() == "Error" || m.Name() == "Unwrap")
	}
	if !hasOnlyError && mayUnwrap {
		unsupported(ex.fn, pos, "asking whether an error has an Unwrap method; use errors.Is or errors.As")
	}
	return hasOnlyError
}

// invoked calls method on whatever x holds, as part of in, and returns its
// result. Each type that x may hold is a path of its own.
func (ex *exec) invoked(n *node, in *ssa.Call, x *interfaceVal, method *types.Func, args []value) value {
	ex.panicAt(n, x.isNil, in.Pos(), "nil pointer dereference")
	var conds []*term.Term
	var mems []memory
	var results []value
	for _, h := range x.held {
		if h.when.IsFalse() {
			continue
		}
		path := n.when(h.when)
		conds = append(conds, h.when)
		results = append(results, ex.methodOf(path, in, h, method, args))
		mems = append(mems, path.mem)
	}
	if len(conds) == 0 { // it always panics, so any result will do
		return zeroResult(ex.fn, method.Signature(), in.Pos())
	}
	n.mem = mergedMemory(conds, mems)
	if results[0] == nil {
		return nil
	}
	return firstWhere(conds, results)
}

func (ex *exec) methodOf(n *node, in *ssa.Call, h held, method *types.Func, args []value) value {
	if h.typ == modelledError { // it only has an Error method
		return ex.textOf(h.val.(*pointerVal), in.Pos())
	}
	sel := ex.fn.Prog.MethodSets.MethodSet(h.typ).Lookup(method.Pkg(), method.Name())
	return ex.result(n, in, ex.fn.Prog.MethodValue(sel), slices.Concat([]value{h.val}, args))
}
