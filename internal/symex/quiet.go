package symex

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// printsQuietly gives up if by, which prints v with package fmt, may change something,
// as that can call methods of what v holds and of whatever is inside it.
func (ex *exec) printsQuietly(n *node, by string, v *interfaceVal, pos token.Pos) {
	var outer types.Type
	reachableFrom(n.mem, func(inner value) {
		x, ok := inner.(*interfaceVal)
		if !ok {
			return
		}
		for _, h := range x.held {
			if h.typ == modelledError || h.when.IsFalse() {
				continue
			}
			what := by + " with a "
			if outer == nil {
				outer = h.typ
			} else if x != v {
				what += outer.String() + ", which may hold a "
			}
			ex.typePrintsQuietly(h.typ, what, pos)
		}
	}, v)
}

// typePrintsQuietly is printsQuietly for a value of type typ, leaving out what
// any interfaces inside it hold.
func (ex *exec) typePrintsQuietly(typ types.Type, what string, pos token.Pos) {
	what += typ.String()
	var seen []types.Type
	var visit func(t types.Type)
	visit = func(t types.Type) {
		if slices.ContainsFunc(seen, func(s types.Type) bool { return types.Identical(s, t) }) {
			return
		}
		seen = append(seen, t)
		inside := what
		if t != typ {
			inside += ", which may hold a " + t.String()
		}
		if name := loudMethod(ex.fn.Prog, t, nil); name != "" {
			unsupported(ex.fn, pos, inside+", whose "+name+" method may change something")
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for f := range u.Fields() {
				visit(f.Type())
			}
		case *types.Array:
			visit(u.Elem())
		case *types.Slice:
			visit(u.Elem())
		case *types.Pointer:
			visit(u.Elem())
		case *types.Map:
			visit(u.Key())
			visit(u.Elem())
		}
	}
	visit(typ)
}

// loudMethod returns the name of a method that package fmt may call to print
// a typ and that may change something, or "" if there is none.
func loudMethod(prog *ssa.Program, typ types.Type, callers []*ssa.Function) string {
	if types.IsInterface(typ) {
		return ""
	}
	for _, name := range []string{"Error", "Format", "GoString", "String"} {
		sel := prog.MethodSets.MethodSet(typ).Lookup(nil, name)
		if sel != nil && !isQuiet(prog.MethodValue(sel), callers) {
			return name
		}
	}
	return ""
}

// quietPackages are those whose functions only change what they are given.
var quietPackages = []string{"errors", "fmt", "strconv", "strings", "unicode/utf8"}

// isQuiet reports whether fn, called by those in callers, is sure to change
// nothing but variables of its own.
func isQuiet(fn *ssa.Function, callers []*ssa.Function) bool {
	if slices.Contains(callers, fn) {
		return true // being decided already
	}
	if printsTime(fn) {
		return true
	}
	if !hasSource(fn) {
		return false
	}
	callers = append(slices.Clone(callers), fn)
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			switch in := instr.(type) {
			case *ssa.Store:
				if !isOwn(in.Addr) || !isQuietToPrint(in.Val, callers) {
					return false
				}
			case *ssa.MapUpdate, *ssa.Send, *ssa.Select, *ssa.Go, *ssa.Defer:
				return false
			case *ssa.UnOp:
				if in.Op == token.ARROW {
					return false
				}
			case *ssa.Call:
				if !callsQuietly(in, callers) {
					return false
				}
			}
		}
	}
	return true
}

// printsTime reports whether fn is a method of package time's own types, such as
// Time and Duration, that package fmt may call. They change nothing that code can
// see, though they do more than isQuiet can follow.
func printsTime(fn *ssa.Function) bool {
	method := fn.Object() // the same one if fn only passes a call on to it, as for a *Time
	return method != nil && method.Pkg() != nil && method.Pkg().Path() == "time" && fn.Signature.Recv() != nil &&
		slices.Contains([]string{"Error", "Format", "GoString", "String"}, fn.Name())
}

func callsQuietly(in *ssa.Call, callers []*ssa.Function) bool {
	if in.Call.IsInvoke() {
		name := in.Call.Method.Name()
		return (name == "Error" || name == "String") && isInsideReceiver(in.Call.Value, callers)
	}
	if b, ok := in.Call.Value.(*ssa.Builtin); ok {
		return b.Name() == "len" || b.Name() == "cap" || b.Name() == "min" || b.Name() == "max"
	}
	callee := in.Call.StaticCallee()
	if callee == nil {
		return false
	}
	if callee.Pkg != nil && slices.Contains(quietPackages, callee.Pkg.Pkg.Path()) {
		// What it is given must be this function's own, or unable to change.
		return !slices.ContainsFunc(in.Call.Args, func(arg ssa.Value) bool { return !isOwn(arg) && !isPlain(arg.Type()) })
	}
	return isQuiet(callee, callers)
}

// isQuietToPrint reports whether v is sure not to be an interface holding
// something with a method that changes things. Values are put in interfaces,
// and those in an array, to pass them to a function such as fmt.Sprint.
func isQuietToPrint(v ssa.Value, callers []*ssa.Function) bool {
	if !types.IsInterface(v.Type()) || isInsideReceiver(v, callers) {
		return true
	}
	made, ok := v.(*ssa.MakeInterface)
	return ok && isPlain(made.X.Type()) && loudMethod(made.Parent().Prog, made.X.Type(), callers) == ""
}

// isInsideReceiver reports whether v is an interface read from inside the value
// being printed, by the method that package fmt called. What such interfaces
// hold is looked at separately; see printsQuietly.
func isInsideReceiver(v ssa.Value, callers []*ssa.Function) bool {
	if len(callers) != 1 || callers[0].Signature.Recv() == nil {
		return false
	}
	for {
		switch from := v.(type) {
		case *ssa.Parameter:
			return from == callers[0].Params[0]
		case *ssa.Alloc:
			return onlyHolds(from, callers[0].Params[0])
		case *ssa.ChangeInterface:
			v = from.X
		case *ssa.UnOp:
			if from.Op != token.MUL {
				return false
			}
			v = from.X
		case *ssa.FieldAddr:
			v = from.X
		case *ssa.Field:
			v = from.X
		case *ssa.IndexAddr:
			v = from.X
		default:
			return false
		}
	}
}

// onlyHolds reports whether the variable at addr, or the part of one, is only
// ever read, apart from being set to v.
func onlyHolds(addr, v ssa.Value) bool {
	for _, use := range *addr.Referrers() {
		switch use := use.(type) {
		case *ssa.Store:
			if use.Addr != addr || use.Val != v {
				return false
			}
		case *ssa.UnOp:
		case *ssa.FieldAddr:
			if !onlyHolds(use, nil) {
				return false
			}
		case *ssa.IndexAddr:
			if use.X != addr || !onlyHolds(use, nil) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// isOwn reports whether addr points into a variable of the function it is in.
func isOwn(addr ssa.Value) bool {
	switch a := addr.(type) {
	case *ssa.Alloc:
		return true
	case *ssa.FieldAddr:
		return isOwn(a.X)
	case *ssa.IndexAddr:
		return isOwn(a.X)
	case *ssa.Slice:
		return isOwn(a.X)
	}
	return false
}

// isPlain reports whether a value of type typ leads to no variables.
func isPlain(typ types.Type) bool {
	_, ok := typ.Underlying().(*types.Basic)
	return ok
}
