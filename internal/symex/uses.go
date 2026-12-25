package symex

import (
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// uses looks through the program for anything that may change a package-level
// variable after it is set up.
type uses struct {
	// throughLoads is whether what the variable holds leads to something that
	// could be changed too, such as the elements of a slice.
	throughLoads bool

	seen     map[ssa.Value]bool
	copies   map[ssa.Value]bool // likewise, for copyReadOnly
	full     *ssa.Global        // a slice with no spare capacity, if set, so that append doesn't write to its array
	noSource *ssa.Function      // one that is given it, if that is as far as uses can follow
}

// onlyRead reports whether every use of g but those in settingUp only reads
// it, as far as can be seen.
func (u *uses) onlyRead(g *ssa.Global, settingUp []ssa.Instruction) bool {
	if u.seen[g] {
		return true
	}
	u.seen[g] = true
	return everyUse(g, g.Object(), func(instr ssa.Instruction) bool {
		return slices.Contains(settingUp, instr) || u.reads(instr, g) || isPartOfInit(instr, g)
	})
}

// isPartOfInit reports whether instr only writes to g, in a function that carrying out
// what callsInitThatSets finds has followed.
func isPartOfInit(instr ssa.Instruction, g *ssa.Global) bool {
	return isInitOf(instr.Parent(), g.Pkg) && isSettableByInit(g) && onlySets(instr, g)
}

// onlySets reports whether instr writes to g, and to nothing by way of it, a value that
// nothing else leads to.
func onlySets(instr ssa.Instruction, g *ssa.Global) bool {
	switch in := instr.(type) {
	case *ssa.Store:
		return in.Addr == g && (!holdsReference(in.Val.Type()) || isNewExpression(in.Val))
	case *ssa.IndexAddr, *ssa.FieldAddr:
		return isOnlyWritten(in.(ssa.Value))
	}
	return false
}

// isNewExpression reports whether v is one that regexp.MustCompile has just made, and that is
// used only once.
func isNewExpression(v ssa.Value) bool {
	call, ok := v.(*ssa.Call)
	if !ok || call.Call.StaticCallee() == nil || call.Call.StaticCallee().String() != "regexp.MustCompile" {
		return false
	}
	uses := slices.DeleteFunc(slices.Clone(*v.Referrers()), func(instr ssa.Instruction) bool { _, ok := instr.(*ssa.DebugRef); return ok })
	return len(uses) == 1
}

// isOnlyWritten reports whether everything done with the address at reads what is there
// or writes to it, so that nothing keeps it.
func isOnlyWritten(at ssa.Value) bool {
	return !slices.ContainsFunc(*at.Referrers(), func(instr ssa.Instruction) bool {
		switch in := instr.(type) {
		case *ssa.Store:
			return in.Addr != at || in.Val == at
		case *ssa.IndexAddr, *ssa.FieldAddr:
			return !isOnlyWritten(in.(ssa.Value))
		case *ssa.UnOp, *ssa.DebugRef:
			return false
		}
		return true
	})
}

// everyUse reports whether ok holds for each instruction that uses v, which is
// what a package declares as obj. It is false if some source isn't available.
func everyUse(v ssa.Value, obj types.Object, ok func(ssa.Instruction) bool) bool {
	pkgs := v.(ssa.Member).Package().Prog.AllPackages()
	return !slices.ContainsFunc(pkgs, func(pkg *ssa.Package) bool {
		canName := pkg.Pkg == obj.Pkg() || obj.Exported() && slices.Contains(pkg.Pkg.Imports(), obj.Pkg())
		return canName && (!hasSource(pkg.Func("init")) ||
			slices.ContainsFunc(functions(pkg), func(fn *ssa.Function) bool { return !everyUseIn(fn, v, ok) }))
	})
}

func everyUseIn(fn *ssa.Function, v ssa.Value, ok func(ssa.Instruction) bool) bool {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			names := slices.ContainsFunc(instr.Operands(nil), func(operand *ssa.Value) bool { return *operand == v })
			if names && !ok(instr) {
				return false
			}
		}
	}
	return !slices.ContainsFunc(fn.AnonFuncs, func(f *ssa.Function) bool { return !everyUseIn(f, v, ok) })
}

// readOnly reports whether everything done with v only reads what it leads to.
func (u *uses) readOnly(v ssa.Value) bool {
	if u.seen[v] {
		return true
	}
	u.seen[v] = true
	return !slices.ContainsFunc(*v.Referrers(), func(instr ssa.Instruction) bool { return !u.reads(instr, v) })
}

// reads reports whether instr, and everything done with its result, only
// reads what v leads to.
func (u *uses) reads(instr ssa.Instruction, v ssa.Value) bool {
	switch in := instr.(type) {
	case *ssa.DebugRef, *ssa.BinOp:
		return true
	case *ssa.UnOp:
		return in.Op == token.MUL && (!u.throughLoads || !holdsReference(in.Type()) || u.readOnly(in))
	case *ssa.IndexAddr, *ssa.FieldAddr, *ssa.Slice, *ssa.SliceToArrayPointer, *ssa.Phi, *ssa.Range, *ssa.Next:
		return u.readOnly(in.(ssa.Value))
	case *ssa.Field, *ssa.Index, *ssa.Lookup, *ssa.Extract, *ssa.ChangeType, *ssa.ChangeInterface, *ssa.MakeInterface, *ssa.TypeAssert:
		return !holdsReference(in.(ssa.Value).Type()) || u.readOnly(in.(ssa.Value))
	case *ssa.Store, *ssa.MapUpdate:
		return !changes(in, v) && u.storedReadOnly(in)
	case *ssa.Return:
		return u.resultReadOnly(in.Parent())
	case *ssa.MakeClosure:
		return u.capturedReadOnly(in, v)
	case ssa.CallInstruction:
		return u.addsToFull(in, v) || u.readsArg(in.Common(), v)
	}
	return false
}

// changes reports whether instr, a Store or MapUpdate, writes straight to v.
func changes(instr ssa.Instruction, v ssa.Value) bool {
	return *instr.Operands(nil)[0] == v
}

// storedReadOnly reports whether what instr stores somewhere is only read
// by way of there.
func (u *uses) storedReadOnly(instr ssa.Instruction) bool {
	switch into := writesTo(instr).(type) {
	case *ssa.Alloc, *ssa.MakeMap:
		return u.copyReadOnly(into)
	case *ssa.Global:
		u.throughLoads = true
		return u.onlyRead(into, settingUp(into.Pkg.Func("init"), into))
	}
	return false
}

// copyReadOnly reports whether everything done with the variable or map at,
// which holds a copy of what is being followed, only reads what the copy leads
// to. The copy itself may change.
func (u *uses) copyReadOnly(at ssa.Value) bool {
	if u.copies[at] {
		return true
	}
	u.copies[at] = true
	return !slices.ContainsFunc(*at.Referrers(), func(instr ssa.Instruction) bool {
		switch in := instr.(type) {
		case *ssa.Store:
			if in.Addr == at {
				return false
			}
		case *ssa.MapUpdate:
			if in.Map == at {
				return false
			}
		case *ssa.UnOp:
			return holdsReference(in.Type()) && !u.readOnly(in)
		case *ssa.MakeClosure:
			for i, bound := range in.Bindings {
				if bound == at && !u.copyReadOnly(in.Fn.(*ssa.Function).FreeVars[i]) {
					return true
				}
			}
			return false
		case *ssa.FieldAddr:
			return !u.copyReadOnly(in)
		case *ssa.IndexAddr:
			return !u.copyReadOnly(in)
		}
		return !u.reads(instr, at)
	})
}

// capturedReadOnly reports whether the closure made only reads what v, which it
// captures, leads to.
func (u *uses) capturedReadOnly(made *ssa.MakeClosure, v ssa.Value) bool {
	fn := made.Fn.(*ssa.Function)
	if len(fn.Blocks) == 0 {
		return false
	}
	for i, bound := range made.Bindings {
		if bound == v && !u.readOnly(fn.FreeVars[i]) {
			return false
		}
	}
	return true
}

// resultReadOnly reports whether every caller of fn only reads what its results
// lead to. It gives up on methods, closures and generic functions, as their
// callers are harder to find.
func (u *uses) resultReadOnly(fn *ssa.Function) bool {
	if u.seen[fn] {
		return true
	}
	u.seen[fn] = true
	if fn.Object() == nil || fn.Signature.Recv() != nil || fn.Origin() != nil || fn.TypeParams().Len() > 0 {
		return false
	}
	return everyUse(fn, fn.Object(), func(instr ssa.Instruction) bool {
		call, ok := instr.(*ssa.Call)
		return ok && call.Call.Value == fn && !slices.Contains(call.Call.Args, ssa.Value(fn)) && u.readOnly(call)
	})
}

// addsToFull reports whether in only appends to v, which is what u.full holds. If there is
// nothing to add then the result is v itself.
func (u *uses) addsToFull(in ssa.CallInstruction, v ssa.Value) bool {
	call, isCall := in.(*ssa.Call)
	from, isLoad := v.(*ssa.UnOp)
	if !isCall || !isLoad || u.full == nil || from.X != u.full {
		return false
	}
	b, ok := call.Call.Value.(*ssa.Builtin)
	return ok && b.Name() == "append" && call.Call.Args[0] == v && call.Call.Args[1] != v && u.readOnly(call)
}

// readsArg is reads for a call that is given v.
func (u *uses) readsArg(call *ssa.CallCommon, v ssa.Value) bool {
	if b, ok := call.Value.(*ssa.Builtin); ok {
		switch b.Name() {
		case "len", "cap":
			return true
		case "append", "copy":
			return call.Args[0] != v && !holdsReference(call.Args[0].Type().Underlying().(*types.Slice).Elem())
		}
		return false
	}
	callee := call.StaticCallee()
	if callee == nil {
		return false
	}
	if callee.String() == "reflect.DeepEqual" || keepsExpression(callee) { // too hard to follow, but they only read
		return true
	}
	if !hasSource(callee) {
		if callee.Pkg != nil && callee.Pkg.Pkg.Path() == "internal/bytealg" { // in assembly, to search and compare
			return true
		}
		u.noSource = callee
		return false
	}
	for i, arg := range call.Args {
		if arg == v && !u.readOnly(callee.Params[i]) {
			return false
		}
	}
	return true
}

// keepsExpression reports whether fn is a method of a regexp.Regexp that doesn't change it
// or return anything that leads to it.
func keepsExpression(fn *ssa.Function) bool {
	name, isMethod := strings.CutPrefix(fn.String(), "(*regexp.Regexp).")
	return isMethod && slices.Contains([]string{
		"FindString", "FindStringIndex", "FindStringSubmatch", "FindStringSubmatchIndex", "FindAllString",
		"Match", "MatchString", "NumSubexp", "ReplaceAllString", "ReplaceAllLiteralString", "Split", "String",
	}, name)
}

// holdsReference reports whether a value of type typ may lead to a variable
// that others can change through it. Functions count as if they don't.
func holdsReference(typ types.Type) bool {
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Signature:
		return false
	case *types.Array:
		return holdsReference(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if holdsReference(f.Type()) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for v := range u.Variables() {
			if holdsReference(v.Type()) {
				return true
			}
		}
		return false
	}
	return true
}

// functions returns every function and method declared in pkg.
func functions(pkg *ssa.Package) []*ssa.Function {
	var fns []*ssa.Function
	for _, m := range pkg.Members {
		switch m := m.(type) {
		case *ssa.Function:
			fns = append(fns, m)
		case *ssa.Type:
			named, ok := types.Unalias(m.Type()).(*types.Named)
			if !ok {
				continue
			}
			for method := range named.Methods() {
				if fn := pkg.Prog.FuncValue(method); fn != nil {
					fns = append(fns, fn)
				}
			}
		}
	}
	return fns
}
