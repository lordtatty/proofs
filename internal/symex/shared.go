package symex

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// sharedError returns the error that a package-level variable always holds,
// for one such as var ErrNotFound = errors.New("not found"). It gives up on
// any other variable, and on one that the program may change.
func (ex *exec) sharedError(load ssa.Instruction, g *ssa.Global) value {
	if err, ok := ex.t.shared[g]; ok {
		return err
	}
	what := "package-level variable " + g.Name()
	if !types.Identical(g.Type().(*types.Pointer).Elem(), types.Universe.Lookup("error").Type()) {
		unsupported(ex.fn, instrPos(load), what)
	}
	start := g.Pkg.Func("init")
	if !hasSource(start) {
		panic(&UnsupportedError{
			Pos:      position(ex.fn, instrPos(load)),
			What:     what + ", as its Go source isn't available",
			NoSource: true,
		})
	}
	var set *ssa.Store
	for _, b := range start.Blocks {
		for _, instr := range b.Instrs {
			if s, ok := instr.(*ssa.Store); ok && s.Addr == g {
				set = s
			}
		}
	}
	if set == nil || !makesPlainError(set.Val) {
		unsupported(ex.fn, instrPos(load), what+", which isn't set by errors.New")
	}
	if mayChange(g, set) {
		unsupported(ex.fn, instrPos(load), what+", which other code may change")
	}
	err := newError(&errorVal{text: textSet(ex.fn, set.Val.(*ssa.Call), instrPos(load))})
	ex.t.shared[g] = err
	return err
}

// makesPlainError reports whether v is a call to errors.New, or to fmt.Errorf
// with nothing to wrap.
func makesPlainError(v ssa.Value) bool {
	call, ok := v.(*ssa.Call)
	if !ok || call.Call.StaticCallee() == nil {
		return false
	}
	switch call.Call.StaticCallee().String() {
	case "errors.New":
		return true
	case "fmt.Errorf":
		format, ok := call.Call.Args[0].(*ssa.Const)
		if !ok {
			return false
		}
		wrapped, ok := wrappedArgs(constant.StringVal(format.Value))
		return ok && len(wrapped) == 0
	}
	return false
}

// textSet returns the text of the error that call, which makesPlainError,
// makes, or nil if it isn't simply its argument.
func textSet(fn *ssa.Function, call *ssa.Call, pos token.Pos) *sliceVal {
	arg, ok := call.Call.Args[0].(*ssa.Const)
	if !ok {
		return nil
	}
	text := constant.StringVal(arg.Value)
	if call.Call.StaticCallee().String() != "errors.New" && strings.Contains(text, "%") {
		return nil
	}
	return constantString(fn, text, pos)
}

// mayChange reports whether anything but set, which gives g its first value,
// does more than read g, or can't be seen not to.
func mayChange(g *ssa.Global, set *ssa.Store) bool {
	for _, pkg := range g.Pkg.Prog.AllPackages() {
		canName := pkg == g.Pkg || g.Object().Exported() && slices.Contains(pkg.Pkg.Imports(), g.Pkg.Pkg)
		if !canName {
			continue
		}
		if !hasSource(pkg.Func("init")) {
			return true
		}
		for _, fn := range functions(pkg) {
			if changes(fn, g, set) {
				return true
			}
		}
	}
	return false
}

func changes(fn *ssa.Function, g *ssa.Global, set *ssa.Store) bool {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if instr == set || !slices.ContainsFunc(instr.Operands(nil), func(v *ssa.Value) bool { return *v == g }) {
				continue
			}
			if load, ok := instr.(*ssa.UnOp); !ok || load.Op != token.MUL {
				return true
			}
		}
	}
	return slices.ContainsFunc(fn.AnonFuncs, func(f *ssa.Function) bool { return changes(f, g, set) })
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
