package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/go-proof/internal/term"
)

// value is what a Go value looks like to symex. It is one of:
//
//   - *term.Term, for an integer or bool
//   - *structVal
//   - *pointerVal
//
// Values are immutable, so they can be shared between paths.
type value interface{}

// structVal holds one value per field, in declaration order.
type structVal struct {
	fields []value
}

// pointerVal is every variable a pointer may point at, each with when it
// does, and when it is nil instead. Exactly one of those holds at a time.
type pointerVal struct {
	targets []target
	isNil   *term.Term
}

// target is a variable, or a field inside it.
type target struct {
	when *term.Term
	obj  *object
	path []int // field indexes leading from obj to what is pointed at
}

func (a target) sameVariable(b target) bool {
	return a.obj == b.obj && slices.Equal(a.path, b.path)
}

// pointerTo returns a pointer that always points at obj.
func pointerTo(obj *object) *pointerVal {
	return &pointerVal{targets: []target{{when: term.True(), obj: obj}}, isNil: term.False()}
}

// field returns a pointer to field i of the struct p points at. It is never
// nil: when p is, taking the field's address already panics.
func (p *pointerVal) field(i int) *pointerVal {
	f := &pointerVal{isNil: term.False()}
	for _, tg := range p.targets {
		f.targets = append(f.targets, target{when: tg.when, obj: tg.obj, path: append(slices.Clone(tg.path), i)})
	}
	return f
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
	p := &pointerVal{isNil: iteTerm(cond, a.isNil, b.isNil)}
	for _, tg := range slices.Concat(a.targets, b.targets) {
		if slices.ContainsFunc(p.targets, tg.sameVariable) {
			continue
		}
		tg.when = iteTerm(cond, a.whenAt(tg), b.whenAt(tg))
		p.targets = append(p.targets, tg)
	}
	return p
}

// iteTerm is term.Ite, but stays a plain constant when a and b are the same
// one, which lets panicAt skip pointers that are never nil.
func iteTerm(cond, a, b *term.Term) *term.Term {
	if a.Kind() == term.KindConst && b.Kind() == term.KindConst && a.Value() == b.Value() {
		return a
	}
	return term.Ite(cond, a, b)
}

// inputValue returns a value of type typ in which every integer and bool is
// an unknown. A struct's unknowns are named after their fields, as in
// "o.Addr.Zip".
func inputValue(fn *ssa.Function, name string, typ types.Type, pos token.Pos) value {
	st, ok := typ.Underlying().(*types.Struct)
	if !ok {
		return term.Var(name, sortOf(fn, typ, pos))
	}
	v := &structVal{}
	for f := range st.Fields() {
		v.fields = append(v.fields, inputValue(fn, name+"."+f.Name(), f.Type(), pos))
	}
	return v
}

// zeroValue returns what a variable of type typ holds before it is assigned.
func zeroValue(fn *ssa.Function, typ types.Type, pos token.Pos) value {
	switch u := typ.Underlying().(type) {
	case *types.Pointer:
		return &pointerVal{isNil: term.True()}
	case *types.Struct:
		v := &structVal{}
		for f := range u.Fields() {
			v.fields = append(v.fields, zeroValue(fn, f.Type(), pos))
		}
		return v
	}
	return term.Const(sortOf(fn, typ, pos), 0)
}

// ite is "if cond then a else b" for two values of the same Go type.
func ite(cond *term.Term, a, b value) value {
	if a == b {
		return a
	}
	switch a := a.(type) {
	case *term.Term:
		return iteTerm(cond, a, b.(*term.Term))
	case *structVal:
		v := &structVal{}
		for i := range a.fields {
			v.fields = append(v.fields, ite(cond, a.fields[i], b.(*structVal).fields[i]))
		}
		return v
	case *pointerVal:
		return itePointer(cond, a, b.(*pointerVal))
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

// equal is a == b for two values of Go type typ, compared at pos in fn.
func equal(fn *ssa.Function, pos token.Pos, typ types.Type, a, b value) *term.Term {
	switch u := typ.Underlying().(type) {
	case *types.Pointer:
		if isZeroSize(u.Elem()) {
			unsupported(fn, pos, "comparing pointers to zero-size variables")
		}
		return samePointer(a.(*pointerVal), b.(*pointerVal))
	case *types.Struct:
		eq := term.True()
		for i := range u.NumFields() {
			if u.Field(i).Name() == "_" {
				continue // Go's == ignores blank fields
			}
			eq = term.And(eq, equal(fn, pos, u.Field(i).Type(), a.(*structVal).fields[i], b.(*structVal).fields[i]))
		}
		return eq
	}
	return term.Eq(a.(*term.Term), b.(*term.Term))
}

// samePointer is when both are nil or both point at the same variable.
func samePointer(a, b *pointerVal) *term.Term {
	same := term.And(a.isNil, b.isNil)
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
