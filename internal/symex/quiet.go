package symex

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// printsQuietly gives up if printing a typ with package fmt may change
// something, as that can call methods of typ and of whatever is inside it.
func (ex *exec) printsQuietly(typ types.Type, pos token.Pos) {
	var seen []types.Type
	var visit func(t types.Type)
	visit = func(t types.Type) {
		if slices.ContainsFunc(seen, func(s types.Type) bool { return types.Identical(s, t) }) {
			return
		}
		seen = append(seen, t)
		what := "fmt.Errorf with a " + typ.String()
		if t != typ {
			what += ", which may hold a " + t.String()
		}
		if name := loudMethod(ex.fn.Prog, t, nil); name != "" {
			unsupported(ex.fn, pos, what+", whose "+name+" method may change something")
		}
		switch u := t.Underlying().(type) {
		case *types.Interface:
			unsupported(ex.fn, pos, what)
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

func callsQuietly(in *ssa.Call, callers []*ssa.Function) bool {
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
	if !types.IsInterface(v.Type()) {
		return true
	}
	made, ok := v.(*ssa.MakeInterface)
	return ok && isPlain(made.X.Type()) && loudMethod(made.Parent().Prog, made.X.Type(), callers) == ""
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
