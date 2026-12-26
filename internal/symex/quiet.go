package symex

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// printsQuietly gives up if by, which prints v with package fmt, may change something,
// panic or never return, as that can call methods of what v holds and of whatever is inside it.
func (ex *exec) printsQuietly(n *node, by string, v *interfaceVal, pos token.Pos) {
	if holdsItself(n.mem, v) {
		unsupported(ex.fn, pos, by+" with a value that holds itself, which may never finish printing")
	}
	var outer types.Type
	reachableFrom(n.mem, func(inner value) {
		if u, ok := inner.(*unseenVal); ok && (len(u.fields) > 0 || mayHoldAny(u.typ)) {
			ex.seen(n, u, types.Typ[types.Int], pos)
		}
		x, ok := inner.(*interfaceVal)
		if !ok {
			return
		}
		ex.looksInside(n, x, term.True(), pos)
		for _, h := range x.held {
			if h.typ == modelledError || h.typ == unseenHeld || h.when.IsFalse() {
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
			unsupported(ex.fn, pos, inside+", whose "+name+" method may change something, panic or never return")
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
// a typ and that may change something, panic or never return, or "" if there is none.
func loudMethod(prog *ssa.Program, typ types.Type, callers []*ssa.Function) string {
	return loudMethodOf(prog, typ, []string{"Error", "Format", "GoString", "String"}, callers)
}

// loudMethodOf is loudMethod for only the methods called names.
func loudMethodOf(prog *ssa.Program, typ types.Type, names []string, callers []*ssa.Function) string {
	if types.IsInterface(typ) {
		return ""
	}
	for _, name := range names {
		sel := prog.MethodSets.MethodSet(typ).Lookup(nil, name)
		if sel != nil && !isQuiet(prog.MethodValue(sel), callers) {
			return name
		}
	}
	return ""
}

// quietPackages are those whose functions only change what they are given.
var quietPackages = []string{"errors", "fmt", "strconv", "strings", "unicode/utf8"}

// isQuiet reports whether fn, called by those in callers, is sure to return or to
// panic with a value that package fmt can print, and to change nothing but
// variables of its own.
func isQuiet(fn *ssa.Function, callers []*ssa.Function) bool {
	if printsTime(fn) {
		return true
	}
	if slices.Contains(callers, fn) { // it may call itself for ever
		return false
	}
	if !hasSource(fn) || mayLoopForEver(fn) {
		return false
	}
	callers = append(slices.Clone(callers), fn)
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if !isQuietStep(instr, callers) {
				return false
			}
		}
	}
	return true
}

// isQuietStep is isQuiet for one instruction of a function, the last of callers.
func isQuietStep(instr ssa.Instruction, callers []*ssa.Function) bool {
	switch in := instr.(type) {
	case *ssa.Store:
		return isOwn(in.Addr) && isQuietToPrint(in, callers)
	case *ssa.MapUpdate, *ssa.Send, *ssa.Select, *ssa.Go, *ssa.Defer:
		return false
	case *ssa.Panic:
		return panicsPrintably(in)
	case *ssa.UnOp:
		return in.Op != token.ARROW
	case *ssa.Call:
		return callsQuietly(in, callers)
	}
	return true
}

// panicsPrintably reports whether in panics with a value that package fmt is sure
// to be able to print: a number, text or the like, of a type with no methods that
// fmt would call. fmt recovers from a panic in a method that it calls and prints
// the value instead, so if printing that panics too, so does fmt.
func panicsPrintably(in *ssa.Panic) bool {
	made, ok := in.X.(*ssa.MakeInterface)
	if !ok || !isPlain(made.X.Type()) {
		return false
	}
	methods := in.Parent().Prog.MethodSets.MethodSet(made.X.Type())
	return !slices.ContainsFunc([]string{"Error", "Format", "GoString", "String"}, func(name string) bool {
		return methods.Lookup(nil, name) != nil
	})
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

// isQuietToPrint reports whether what in stores is sure not to be an interface
// holding something with a method that changes things, panics or never returns. Values are
// put in interfaces, and those in an array, to pass them to a function such as
// fmt.Sprint.
func isQuietToPrint(in *ssa.Store, callers []*ssa.Function) bool {
	if !types.IsInterface(in.Val.Type()) || isInsideReceiver(in.Val, callers) {
		return true
	}
	made, ok := in.Val.(*ssa.MakeInterface)
	if !ok || !isPlain(made.X.Type()) {
		return false
	}
	names := []string{"Error", "Format", "GoString", "String"}
	if isPrintedAsItIs(in) {
		names = []string{"Format"}
	}
	return loudMethodOf(in.Parent().Prog, made.X.Type(), names, callers) == ""
}

// isPrintedAsItIs reports whether in stores an argument for a call such as
// fmt.Sprintf("%d", x), with a verb for which fmt uses no method but Format.
func isPrintedAsItIs(in *ssa.Store) bool {
	addr, ok := in.Addr.(*ssa.IndexAddr)
	if !ok {
		return false
	}
	at, ok := addr.Index.(*ssa.Const)
	args, isOwn := addr.X.(*ssa.Alloc)
	if !ok || !isOwn {
		return false
	}
	printed := false
	for _, use := range *args.Referrers() {
		switch use := use.(type) {
		case *ssa.IndexAddr, *ssa.DebugRef:
		case *ssa.Slice:
			for _, by := range *use.Referrers() {
				call, ok := by.(*ssa.Call)
				if !ok || !printsAsItIs(call, use, int(at.Int64())) {
					return false
				}
				printed = true
			}
		default:
			return false
		}
	}
	return printed
}

// printsAsItIs is isPrintedAsItIs for argument i of args, which call is given.
func printsAsItIs(call *ssa.Call, args ssa.Value, i int) bool {
	callee := call.Call.StaticCallee()
	if callee == nil || callee.String() != "fmt.Sprintf" && callee.String() != "fmt.Errorf" || call.Call.Args[1] != args {
		return false
	}
	format, ok := call.Call.Args[0].(*ssa.Const)
	if !ok {
		return false
	}
	next := 0
	for _, part := range formatParts(constant.StringVal(format.Value)) {
		switch part.verb {
		case '*', '[':
			return false
		case 0, '%':
			continue
		}
		if next == i {
			return !strings.ContainsRune("vsxXqw", part.verb)
		}
		next++
	}
	return false // fmt adds it at the end, as if for %v
}

// mayLoopForEver reports whether fn has a loop other than a range over a list, a
// map, text or a number, which all end.
func mayLoopForEver(fn *ssa.Function) bool {
	const inProgress, done = 1, 2
	state := map[*ssa.BasicBlock]int{}
	var loops func(b *ssa.BasicBlock) bool
	loops = func(b *ssa.BasicBlock) bool {
		state[b] = inProgress
		for _, next := range b.Succs {
			isRange := next.Dominates(b) && slices.Contains([]string{"rangeindex.loop", "rangeiter.loop", "rangeint.body"}, next.Comment)
			if !isRange && (state[next] == inProgress || state[next] == 0 && loops(next)) {
				return true
			}
		}
		state[b] = done
		return false
	}
	return len(fn.Blocks) > 0 && loops(fn.Blocks[0])
}

// link is a way from one variable to another, by what the first holds.
type link struct {
	to          *object
	inInterface bool // so package fmt may call its methods, which may follow any link
	isPointer   bool // which package fmt only follows for the value it is given
}

// holdsItself reports whether a value inside v holds itself in a way that package
// fmt, or a method that it calls, may follow round for ever. An example is a slice
// of interfaces, one of which holds the slice.
func holdsItself(mem memory, v value) bool {
	links := map[*object][]link{}
	for obj := range reachableFrom(mem, func(value) {}, v) {
		links[obj] = append(linksIn(mem, mem[obj], false), linksIn(mem, obj.fixed, false)...)
	}
	for from, ways := range links {
		for _, way := range ways {
			if !way.isPointer && leadsBack(links, way.to, from, way.inInterface, map[*object]bool{}) {
				return true
			}
		}
	}
	return false
}

// leadsBack reports whether links lead from at to the variable to. Unless
// byPointer, they can't be plain pointers.
func leadsBack(links map[*object][]link, at, to *object, byPointer bool, seen map[*object]bool) bool {
	if at == to {
		return true
	}
	if seen[at] {
		return false
	}
	seen[at] = true
	return slices.ContainsFunc(links[at], func(way link) bool {
		return (byPointer || !way.isPointer) && leadsBack(links, way.to, to, byPointer, seen)
	})
}

// linksIn returns the variables that v leads straight to.
func linksIn(mem memory, v value, inInterface bool) []link {
	switch v := v.(type) {
	case nil:
		return nil
	case *sliceVal:
		var links []link
		for _, way := range linksIn(mem, v.array, inInterface) {
			way.isPointer = false
			links = append(links, way)
		}
		return links
	case *pointerVal:
		var links []link
		for _, tg := range v.targets {
			_, isMap := mem[tg.obj].(*mapVal)
			_, isFixedMap := tg.obj.fixed.(*mapVal)
			links = append(links, link{to: tg.obj, inInterface: inInterface, isPointer: !inInterface && !isMap && !isFixedMap})
		}
		return links
	case *interfaceVal:
		inInterface = true
	}
	var links []link
	for _, part := range inside(v) {
		links = append(links, linksIn(mem, part, inInterface)...)
	}
	return links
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
