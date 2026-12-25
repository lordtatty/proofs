package symex

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// The pointers, slices, maps and strings in the fields of an input can lead to a
// great many variables. An http.Request leads to tens of thousands. Most code reads
// few of them, so a field that leads on like that is first made as an unseenVal. If
// the code turns out to read it, everything is made again with that field in it.
//
// Leaving out the others is safe, as whatever they hold, code that doesn't read them
// does the same. That goes for however long they are, too.

// isUnread reports whether to leave out what the field f leads to, as nothing has
// been seen to read it so far.
func (in *inputs) isUnread(f *types.Var) bool {
	return leadsOn(f.Type()) && !in.links.readFields[f.Origin()]
}

// leadsOn reports whether values of type typ lead to variables of their own.
func leadsOn(typ types.Type) bool {
	if isZonePointer(typ) {
		return false
	}
	switch typ.Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map:
		return true
	}
	return isString(typ)
}

// unread returns the field f of an input, which nothing reads.
func (in *inputs) unread(name string, f *types.Var) (value, Input) {
	v, desc := in.unseen(name, f.Type(), ", which it wasn't expected to")
	if u, ok := v.(*unseenVal); ok {
		u.fields = []*types.Var{f.Origin()}
	}
	return v, desc
}

// reads records that the code reads u.
func (l *links) reads(u *unseenVal) {
	if u.when.IsFalse() {
		return
	}
	for _, f := range u.fields {
		l.readFields[f] = true
	}
}

// readsIn records the fields that fn, or a function that it calls or makes, reads.
// It needn't find them all, or be right that the code gets there: it only saves
// making everything again so often.
func (l *links) readsIn(fn *ssa.Function) {
	seen := map[*ssa.Function]bool{}
	var visit func(fn *ssa.Function)
	visit = func(fn *ssa.Function) {
		if seen[fn] || !hasSource(fn) {
			return
		}
		seen[fn] = true
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				if f := fieldRead(instr); f != nil && leadsOn(f.Type()) {
					l.readFields[f.Origin()] = true
				}
			}
		}
		for _, inner := range fn.AnonFuncs {
			visit(inner)
		}
		for _, callee := range calledBy(fn) {
			visit(callee)
		}
	}
	visit(fn)
}

// fieldRead returns the field that instr reads, or nil if it reads none.
func fieldRead(instr ssa.Instruction) *types.Var {
	switch in := instr.(type) {
	case *ssa.Field:
		return in.X.Type().Underlying().(*types.Struct).Field(in.Field)
	case *ssa.UnOp:
		if at, ok := in.X.(*ssa.FieldAddr); ok && in.Op == token.MUL {
			return at.X.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Struct).Field(at.Field)
		}
	}
	return nil
}

// attempt calls translate, and returns why it gave up if that is what it did
// because of what the code does.
func attempt(translate func() (*Translation, []*inputs)) (tr *Translation, ins []*inputs, err *UnsupportedError) {
	defer func() {
		switch r := recover().(type) {
		case nil:
		case *UnsupportedError:
			err = r
		default:
			panic(r)
		}
	}()
	tr, ins = translate()
	return tr, ins, nil
}
