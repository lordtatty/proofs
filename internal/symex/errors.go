package symex

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// modelledError is the type of every error made by a function of the standard
// library. Each is a pointer to an errorVal of its own.
var modelledError = types.NewPointer(types.NewNamed(
	types.NewTypeName(token.NoPos, nil, "modelledError", nil), types.Typ[types.Int], nil))

// inputError is the type of every error that is an input. Each is a pointer to
// an errorVal of its own. A real one could be of any type that is an error.
var inputError = types.NewPointer(types.NewNamed(
	types.NewTypeName(token.NoPos, nil, "inputError", nil), types.Typ[types.Int], nil))

var errorType = types.Universe.Lookup("error").Type()

// errorVal is what a modelledError or inputError points at.
type errorVal struct {
	text    *sliceVal       // nil if it isn't known
	wrapped []*interfaceVal // in order; any may be nil

	// For an input: when its text is too long, and whether that matters
	// because code has read it.
	long []Site
	read bool
}

// isError reports whether a value of type typ, held in an interface, is an
// error.
func isError(typ types.Type) bool {
	return typ == modelledError || typ == inputError || typ == runtimeError ||
		types.Implements(typ, errorType.Underlying().(*types.Interface))
}

// kindMatters records that, where cond holds, the code does something that
// depends on the type of an error that is an input.
func (ex *exec) kindMatters(n *node, cond *term.Term, pos token.Pos) {
	ex.limitAt(n, cond, Site{
		Pos:    position(ex.fn, pos),
		Reason: "the result depends on what kind of error an input is",
		Remedy: "build the errors that matter in the property",
	})
}

// newError returns an error unlike any other.
func newError(e *errorVal) *interfaceVal {
	return holding(modelledError, pointerTo(&object{name: "error", fixed: e}))
}

// errorf handles fmt.Errorf(format, a...).
func (ex *exec) errorf(n *node, in ssa.CallInstruction, a *sliceVal) value {
	args := ex.interfacesIn(n, a, in.Pos())
	for _, arg := range args {
		ex.printsQuietly(n, arg, in.Pos())
	}
	format, ok := in.Common().Args[0].(*ssa.Const)
	if !ok {
		unsupported(ex.fn, in.Pos(), "fmt.Errorf with a format that isn't a constant")
	}
	text := constant.StringVal(format.Value)
	indexes, ok := wrappedArgs(text)
	if !ok {
		unsupported(ex.fn, in.Pos(), "fmt.Errorf with * or [ in its format")
	}
	e := &errorVal{}
	if len(args) == 0 && !strings.Contains(text, "%") {
		e.text = constantString(ex.fn, text, in.Pos())
	}
	for _, i := range indexes {
		if i < len(args) {
			err, _ := ex.implementing(args[i], errorType, in.Pos())
			e.wrapped = append(e.wrapped, err)
		}
	}
	return newError(e)
}

// joinedErrors handles errors.Join(errs...).
func (ex *exec) joinedErrors(n *node, in ssa.CallInstruction, errs *sliceVal) value {
	e := &errorVal{wrapped: ex.interfacesIn(n, errs, in.Pos())}
	allNil := term.True()
	for _, err := range e.wrapped {
		allNil = term.And(allNil, err.isNil)
	}
	return iteInterface(allNil, &interfaceVal{isNil: term.True()}, newError(e))
}

// interfacesIn returns what the slice s of interfaces holds, with nil for any
// past its end.
func (ex *exec) interfacesIn(n *node, s *sliceVal, pos token.Pos) []*interfaceVal {
	var vals []*interfaceVal
	for i, v := range ex.elements(n, s, types.NewInterfaceType(nil, nil), pos) {
		exists := term.Slt(term.Int(64, int64(i)), s.len)
		vals = append(vals, iteInterface(exists, v.(*interfaceVal), &interfaceVal{isNil: term.True()}))
	}
	return vals
}

// wrappedArgs returns the indexes of the arguments that a format for
// fmt.Errorf uses %w for. It returns false for a format that picks its
// arguments out of order, or takes a width from one.
func wrappedArgs(format string) (indexes []int, ok bool) {
	arg := 0
	for {
		_, rest, found := strings.Cut(format, "%")
		if !found {
			return indexes, true
		}
		rest = strings.TrimLeft(rest, "+-# 0123456789.")
		if rest == "" {
			return indexes, true
		}
		switch verb, size := utf8.DecodeRuneInString(rest); verb {
		case '*', '[':
			return nil, false
		case '%':
			format = rest[size:]
			continue
		case 'w':
			indexes = append(indexes, arg)
			fallthrough
		default:
			arg++
			format = rest[size:]
		}
	}
}

// textOf returns the text of the modelledError or inputError that p points at.
func (ex *exec) textOf(p *pointerVal, pos token.Pos) value {
	var conds []*term.Term
	var texts []value
	for _, tg := range p.targets {
		if tg.when.IsFalse() {
			continue
		}
		e := tg.obj.fixed.(*errorVal)
		if e.text == nil {
			unsupported(ex.fn, pos, "the text of an error from fmt.Errorf or errors.Join")
		}
		e.read = true
		conds, texts = append(conds, tg.when), append(texts, e.text)
	}
	return firstWhere(conds, texts)
}

// errorIs handles errors.Is(err, target).
func (ex *exec) errorIs(n *node, in ssa.CallInstruction, err, target *interfaceVal) value {
	bothNil := term.And(err.isNil, target.isNil)
	start := n.when(term.Not(target.isNil))
	found := ex.firstError(start, in, err, 0, func(path *node, h held) *term.Term {
		same := term.False()
		if h.typ == inputError {
			ex.kindMatters(path, term.True(), in.Pos())
			return same
		}
		if input, ok := target.of(inputError); ok {
			ex.kindMatters(path, input.when, in.Pos())
		}
		if _, ok := target.of(runtimeError); ok && h.typ == runtimeError {
			unsupported(ex.fn, in.Pos(), "comparing runtime errors")
		}
		if other, ok := target.of(h.typ); ok && types.Comparable(h.typ) {
			same = term.And(other.when, ex.equal(path, in.Pos(), h.typ, h.val, other.val))
		}
		is := ex.methodLike(h.typ, "Is", []types.Type{errorType}, types.Typ[types.Bool])
		if is == nil || same.IsTrue() {
			return same
		}
		rest := path.when(term.Not(same))
		says := ex.result(rest, in, closure{fn: is}, []value{h.val, target}).(*term.Term)
		path.mem = eitherMemory(same, path.mem, rest.mem)
		return term.Or(same, says)
	})
	n.mem = eitherMemory(target.isNil, n.mem, start.mem)
	return term.Or(bothNil, term.And(term.Not(target.isNil), found))
}

// errorAs handles errors.As(err, target).
func (ex *exec) errorAs(n *node, in ssa.CallInstruction, err, target *interfaceVal) value {
	if len(target.held) != 1 || !target.held[0].when.IsTrue() {
		unsupported(ex.fn, in.Pos(), "errors.As with a target that isn't simply a pointer to a variable")
	}
	pointer, ok := target.held[0].typ.Underlying().(*types.Pointer)
	if !ok || !types.IsInterface(pointer.Elem()) && !types.Implements(pointer.Elem(), errorType.Underlying().(*types.Interface)) {
		ex.panicAt(n, term.Not(err.isNil), in.Pos(), "errors.As needs a pointer to an interface, or to a type that implements error")
		return term.False()
	}
	p := target.held[0].val.(*pointerVal)
	ex.panicAt(n, term.And(term.Not(err.isNil), p.isNil), in.Pos(), "errors.As needs a target that isn't nil")
	return ex.assignedTo(n, in, err, p, pointer.Elem())
}

// assignedTo is when err, or an error that it wraps, can be assigned to a
// variable of type typ. It stores the first one in target.
func (ex *exec) assignedTo(n *node, in ssa.CallInstruction, err *interfaceVal, target *pointerVal, typ types.Type) *term.Term {
	return ex.firstError(n, in, err, 0, func(path *node, h held) *term.Term {
		ex.refuseRuntimeType(holding(h.typ, h.val), typ, in.Pos())
		ex.askedFor(path, holding(h.typ, h.val), typ, in.Pos())
		if types.IsInterface(typ) && ex.implements(h.typ, typ, in.Pos()) {
			path.mem.store(target, holding(h.typ, h.val))
			return term.True()
		}
		if types.Identical(h.typ, typ) {
			path.mem.store(target, h.val)
			return term.True()
		}
		if ex.methodLike(h.typ, "As", []types.Type{types.NewInterfaceType(nil, nil)}, types.Typ[types.Bool]) != nil {
			unsupported(ex.fn, in.Pos(), "errors.As with a "+h.typ.String()+", which has its own As method")
		}
		return term.False()
	})
}

// firstError goes through err and the errors it wraps, in the order that
// errors.Is does, up to the first that matches. It returns when there is one.
// matches says when h does, in a node where every error before h didn't.
func (ex *exec) firstError(n *node, in ssa.CallInstruction, err *interfaceVal, depth int, matches func(n *node, h held) *term.Term) *term.Term {
	if depth > ex.t.opts.MaxIterations {
		ex.limitAt(n, term.Not(err.isNil), Site{
			Pos:    position(ex.fn, in.Pos()),
			Reason: fmt.Sprintf("an error wraps others more than %d deep", ex.t.opts.MaxIterations),
			Remedy: moreIterationsRemedy,
		})
		return term.False()
	}
	found := term.False()
	conds, mems := []*term.Term{err.isNil}, []memory{n.mem}
	for _, h := range err.held {
		if h.when.IsFalse() {
			continue
		}
		path := n.when(h.when)
		match := matches(path, h)
		if !match.IsTrue() {
			rest := path.when(term.Not(match))
			deeper := ex.firstErrorIn(rest, in, ex.unwrapped(rest, in, h), depth+1, matches)
			path.mem = eitherMemory(match, path.mem, rest.mem)
			match = term.Or(match, deeper)
		}
		found = term.Or(found, term.And(h.when, match))
		conds, mems = append(conds, h.when), append(mems, path.mem)
	}
	n.mem = mergedMemory(conds, mems)
	return found
}

// firstErrorIn is firstError for each of errs in turn.
func (ex *exec) firstErrorIn(n *node, in ssa.CallInstruction, errs []*interfaceVal, depth int, matches func(n *node, h held) *term.Term) *term.Term {
	if len(errs) == 0 {
		return term.False()
	}
	found := ex.firstError(n, in, errs[0], depth, matches)
	if found.IsTrue() || len(errs) == 1 {
		return found
	}
	rest := n.when(term.Not(found))
	later := ex.firstErrorIn(rest, in, errs[1:], depth, matches)
	n.mem = eitherMemory(found, n.mem, rest.mem)
	return term.Or(found, later)
}

// unwrapped returns the errors that h, an error, directly wraps. Any may be
// nil.
func (ex *exec) unwrapped(n *node, in ssa.CallInstruction, h held) []*interfaceVal {
	if h.typ == modelledError {
		var errs []*interfaceVal
		for _, tg := range h.val.(*pointerVal).targets {
			for _, err := range tg.obj.fixed.(*errorVal).wrapped {
				errs = append(errs, iteInterface(tg.when, err, &interfaceVal{isNil: term.True()}))
			}
		}
		return errs
	}
	if unwrap := ex.methodLike(h.typ, "Unwrap", nil, errorType); unwrap != nil {
		return []*interfaceVal{ex.result(n, in, closure{fn: unwrap}, []value{h.val}).(*interfaceVal)}
	}
	if unwrap := ex.methodLike(h.typ, "Unwrap", nil, types.NewSlice(errorType)); unwrap != nil {
		return ex.interfacesIn(n, ex.result(n, in, closure{fn: unwrap}, []value{h.val}).(*sliceVal), in.Pos())
	}
	return nil
}

// methodLike returns typ's method called name if it has these parameters and
// this result, or nil.
func (ex *exec) methodLike(typ types.Type, name string, params []types.Type, result types.Type) *ssa.Function {
	if typ == modelledError || typ == inputError {
		return nil
	}
	sel := ex.fn.Prog.MethodSets.MethodSet(typ).Lookup(nil, name)
	if sel == nil {
		return nil
	}
	var vars []*types.Var
	for _, p := range params {
		vars = append(vars, types.NewParam(token.NoPos, nil, "", p))
	}
	results := types.NewTuple(types.NewParam(token.NoPos, nil, "", result))
	if !types.Identical(sel.Type(), types.NewSignatureType(nil, nil, nil, types.NewTuple(vars...), results, false)) {
		return nil
	}
	return ex.fn.Prog.MethodValue(sel)
}
