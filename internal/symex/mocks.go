package symex

import (
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// The mocks of testify are followed through testify's own code, which keeps
// what was expected and what was called in slices. Only the functions of it that
// need reflect, or the running program's call stack, are modelled here. Some of
// those aren't exported, so only versions of testify that were compared with this
// are accepted.

const (
	testify   = "github.com/stretchr/testify"
	mockPkg   = testify + "/mock"
	mockType  = "(*" + mockPkg + ".Mock)."
	callType  = mockPkg + ".Call"
	matchType = mockPkg + ".argumentMatcher"
)

// testifyVersions are those whose mocks do what the code here says.
var testifyVersions = []string{"v1.10.0", "v1.11.0", "v1.11.1", "v1.12.0", "v1.12.1"}

// mockFailure is the type of what a mock panics with when it is called in a way
// that nothing expects. That is really a string, whose text symex doesn't know.
// See refuseRuntimeType.
var mockFailure types.Type = types.NewNamed(types.NewTypeName(token.NoPos, nil, "message from a mock", nil),
	types.NewSignatureType(nil, nil, nil, nil, nil, false), nil)

// mockCall models the parts of testify's mocks that can't be followed.
func (ex *exec) mockCall(c modelledCall) (value, bool) {
	if c.callee.Pkg == nil || !strings.HasPrefix(c.callee.Pkg.Pkg.Path(), testify+"/") {
		return nil, false
	}
	pos := c.pos()
	switch c.name {
	case mockType + "Called":
		return ex.mockCalled(c), true
	case mockType + "On":
		return ex.mockExpects(c), true
	case mockPkg + ".MatchedBy":
		return ex.matchedBy(c), true
	case mockPkg + ".IsType", mockPkg + ".FunctionalOptions":
		unsupported(ex.fn, pos, "a mock that expects a mock."+c.callee.Name())
	case mockType + "fail":
		ex.mockFails(c)
		return nil, true
	}
	if v, ok := ex.mockText(c); ok {
		return v, true
	}
	if c.callee.Pkg.Pkg.Path() != mockPkg {
		return nil, false
	}
	ex.checkTestify(c)
	return nil, false
}

// mockText models the functions of testify that make text which only ends up in
// a mockFailure, or in a field that nothing may compare. The text is left out.
func (ex *exec) mockText(c modelledCall) (value, bool) {
	noText := constantString(ex.fn, "", c.pos())
	switch c.name {
	case "(" + mockPkg + ".Arguments).Diff":
		if ex.fn.Pkg == c.callee.Pkg {
			return &compositeVal{parts: []value{noText, ex.differences(c)}}, true
		}
	case mockType + "findClosestCall": // to say more when it fails
		return &compositeVal{parts: []value{&pointerVal{isNil: term.True()}, noText}}, true
	case mockPkg + ".callString":
		user, userPos := ex.usesMock(c)
		for _, arg := range ex.elements(c.n, c.args[1].(*sliceVal), types.NewInterfaceType(nil, nil), c.pos()) {
			user.printsQuietly(c.n, "a mock", printed(arg.(*interfaceVal)), userPos)
		}
		return noText, true
	case testify + "/assert.CallerInfo":
		if ex.fn.Pkg != nil && ex.fn.Pkg.Pkg.Path() == mockPkg {
			return nilSlice(), true // see deepComparison.same
		}
	}
	return nil, false
}

// checkTestify gives up if c is in a version of testify that wasn't compared
// with the code here. The directory that go downloads a module to is named after
// its version. The program itself only says which it has since Go 1.27.
func (ex *exec) checkTestify(c modelledCall) {
	if !hasSource(c.callee) {
		panic(noSource(c.callee, ex.fn, c.pos()))
	}
	file := filepath.ToSlash(position(c.callee, c.callee.Pos()).Filename)
	_, after, isDownloaded := strings.Cut(file, "/"+testify+"@")
	if !isDownloaded {
		unsupported(ex.fn, c.pos(), "testify's mocks, unless testify is where go downloads it to, as its version isn't known")
	}
	version, _, _ := strings.Cut(after, "/")
	if !slices.Contains(testifyVersions, version) {
		unsupported(ex.fn, c.pos(), "the mocks of testify "+version+"; they work with "+strings.Join(testifyVersions, ", "))
	}
}

// mockCalled handles m.Called(args...), which finds out which method called it
// from the call stack. That is ex.fn, if it is written as a plain call.
func (ex *exec) mockCalled(c modelledCall) value {
	ex.checkTestify(c)
	_, isPlain := c.in.(*ssa.Call)
	fn := ex.fn
	if fn.Origin() != nil {
		fn = fn.Origin()
	}
	if !isPlain || fn.Object() == nil || fn.Synthetic != "" || fn.TypeParams().Len() > fn.Signature.RecvTypeParams().Len() ||
		strings.Contains(fn.String(), ".pN") { // which Called takes for a name made by gccgo
		unsupported(ex.fn, c.pos(), "Called, except as a plain call inside a method of the mock")
	}
	byName := ex.mockFunc(c, "MethodCalled")
	return ex.applied(c.n, c.in, closure{fn: byName}, []value{c.args[0], constantString(ex.fn, fn.Name(), c.pos()), c.args[1]})
}

// mockFunc returns the function called name, or the method of Mock, that c needs.
func (ex *exec) mockFunc(c modelledCall, name string) *ssa.Function {
	pkg := c.callee.Pkg
	fn := pkg.Func(name) // nil if only the compiled package was read, or there is none
	if sel := pkg.Prog.MethodSets.MethodSet(types.NewPointer(pkg.Type("Mock").Type())).Lookup(pkg.Pkg, name); sel != nil {
		fn = pkg.Prog.MethodValue(sel)
	}
	if fn == nil || !hasSource(fn) {
		panic(noSource(c.callee, ex.fn, c.pos()))
	}
	return fn
}

// mockExpects handles m.On(name, args...).
func (ex *exec) mockExpects(c modelledCall) value {
	ex.checkTestify(c)
	n, m := c.n, c.args[0].(*pointerVal)
	in, isPlain := c.in.(*ssa.Call)
	if !isPlain {
		unsupported(ex.fn, c.pos(), "On, except as a plain call")
	}
	anyType := types.NewInterfaceType(nil, nil)
	isFunc := term.False()
	given := c.args[2].(*sliceVal)
	for i, arg := range ex.elements(n, given, anyType, c.pos()) {
		ex.looksInside(n, arg.(*interfaceVal), term.True(), c.pos())
		for _, h := range arg.(*interfaceVal).held {
			_, ok := h.typ.Underlying().(*types.Signature)
			if ok && h.typ != mockFailure && h.typ != runtimeError { // which aren't what they seem
				isFunc = term.Or(isFunc, term.And(term.Slt(term.Int(64, int64(i)), given.len), h.when))
			}
		}
	}
	ex.panicWith(n, isFunc, c.pos(), "mock: cannot use Func in expectations", holding(mockFailure, nil))
	ex.panicAt(n, m.isNil, c.pos(), "nil pointer dereference")
	ex.mockLocks(c, m, true)
	call := ex.applied(n, in, closure{fn: ex.mockFunc(c, "newCall")}, []value{m, c.args[1], nilSlice(), given, emptySlice()})
	typ := c.callee.Pkg.Type("Mock").Type()
	expected := m.field(fieldCalled(typ, "ExpectedCalls"))
	elem := types.NewPointer(c.callee.Pkg.Type("Call").Type())
	old := ex.loaded(n, expected, types.NewSlice(elem), c.pos()).(*sliceVal)
	n.mem.store(expected, nilSlice()) // so that append can tell whether anything else has the slice
	n.mem.store(expected, ex.appended(n, in, old, newString([]value{call}, term.Int(64, 1)), elem))
	ex.mockLocks(c, m, false)
	return call
}

// emptySlice returns a slice with no elements that isn't nil.
func emptySlice() *sliceVal { return newString(nil, term.Int(64, 0)) }

// mockLocks locks the mutex of m, or unlocks it.
func (ex *exec) mockLocks(c modelledCall, m *pointerVal, locks bool) {
	typ := c.callee.Pkg.Type("Mock").Type()
	i := fieldCalled(typ, "mutex")
	u := mutexUse{n: c.n, m: m.field(i), typ: typ.Underlying().(*types.Struct).Field(i).Type(), pos: c.pos()}
	if locks {
		ex.lock(u)
	} else {
		ex.unlock(u)
	}
}

// mockFails handles a call to a mock that nothing expects. It is a panic where
// the mock's method was called.
func (ex *exec) mockFails(c modelledCall) {
	n, m := c.n, c.args[0].(*pointerVal)
	typ := c.callee.Pkg.Type("Mock").Type()
	ex.mockLocks(c, m, true)
	field := fieldCalled(typ, "test")
	test := ex.loaded(n, m.field(field), typ.Underlying().(*types.Struct).Field(field).Type(), c.pos()).(*interfaceVal)
	ex.mockLocks(c, m, false)
	ex.limitAt(n, term.Not(test.isNil), Site{
		Pos:    position(ex.fn, c.pos()),
		Reason: "a mock would report a call that nothing expects to its test",
		Remedy: "leave out the mock's call to Test",
	})
	before := len(ex.out.panics)
	ex.panicWith(n, term.True(), c.pos(), "a mock is called in a way that no On allows", holding(mockFailure, nil))
	user, at := ex.usesMock(c)
	for i := range ex.out.panics[before:] {
		site := &ex.out.panics[before+i]
		site.Pos, site.Reason = position(user.fn, at), "mock: "+user.fn.Name()+" is called in a way that no On allows"
		site.BeforeACall = false // it comes from inside a call, after what that is given
	}
}

// usesMock returns the code outside package mock that led to c, and where in it.
func (ex *exec) usesMock(c modelledCall) (*exec, token.Pos) {
	for _, f := range slices.Backward(ex.t.callers) {
		if ex.fn.Pkg == c.callee.Pkg && f.ex.fn.Pkg != c.callee.Pkg {
			return f.ex, instrPos(f.instr)
		}
	}
	return ex, c.pos()
}

// matchedBy handles mock.MatchedBy(fn). The result holds fn itself, where testify
// has a reflect.Value of it.
func (ex *exec) matchedBy(c modelledCall) value {
	ex.checkTestify(c)
	fn := c.args[0].(*interfaceVal)
	if len(fn.held) != 1 || !fn.isNil.IsFalse() || !isMatcher(fn.held[0].typ) {
		unsupported(ex.fn, c.pos(), "mock.MatchedBy with anything but a function that takes one value and returns a bool")
	}
	return &compositeVal{parts: []value{fn}}
}

func isMatcher(typ types.Type) bool {
	sig, ok := typ.Underlying().(*types.Signature)
	if !ok || sig.Params().Len() != 1 || sig.Variadic() || sig.Results().Len() != 1 {
		return false
	}
	b, ok := sig.Results().At(0).Type().Underlying().(*types.Basic)
	return ok && b.Kind() == types.Bool
}

// differences returns how many of the arguments in c.args[1] aren't as the
// expected ones in c.args[0] say.
func (ex *exec) differences(c modelledCall) *term.Term {
	n, pos := c.n, c.pos()
	user, userPos := ex.usesMock(c)
	expected, actual := c.args[0].(*sliceVal), c.args[1].(*sliceVal)
	anyType := types.NewInterfaceType(nil, nil)
	want, got := ex.elements(n, expected, anyType, pos), ex.elements(n, actual, anyType, pos)
	missing := holding(types.Typ[types.String], constantString(ex.fn, "(Missing)", pos))
	count := term.Int(64, 0)
	for i := range max(len(want), len(got)) {
		at := term.Int(64, int64(i))
		w, g := missing, missing
		if i < len(want) {
			w = iteInterface(term.Slt(at, expected.len), want[i].(*interfaceVal), missing)
		}
		if i < len(got) {
			g = iteInterface(term.Slt(at, actual.len), got[i].(*interfaceVal), missing)
		}
		for _, v := range []*interfaceVal{w, g} {
			user.printsQuietly(n, "a mock", printed(v), userPos)
		}
		isArg := term.Or(term.Slt(at, expected.len), term.Slt(at, actual.len))
		differs := term.And(isArg, term.Not(ex.matches(n.when(isArg), c, w, g)))
		count = term.Add(count, term.Ite(differs, term.Int(64, 1), term.Int(64, 0)))
	}
	return count
}

// printed returns v without what is known to change nothing when it is printed, as
// a mock does with all that it compares: testify's own types, and the contexts
// from groupWithContext.
func printed(v *interfaceVal) *interfaceVal {
	left := *v
	left.held = slices.DeleteFunc(slices.Clone(v.held), func(h held) bool {
		name := types.Unalias(h.typ).String()
		return name == matchType || name == "*context.cancelCtx"
	})
	return &left
}

// matches returns when the argument got is as want says.
func (ex *exec) matches(n *node, c modelledCall, want, got *interfaceVal) *term.Term {
	matches := term.False()
	plain := &interfaceVal{isNil: want.isNil}
	for _, h := range want.held {
		switch types.Unalias(h.typ).String() {
		case mockPkg + ".anythingOfTypeArgument":
			ex.panicAt(n, term.And(h.when, got.isNil), c.pos(), "mock: AnythingOfType is given nil")
			for _, g := range got.held {
				matches = term.Or(matches, all(h.when, g.when, ex.isTypeCalled(n, g.typ, h.val, c.pos())))
			}
		case matchType:
			for _, fn := range h.val.(*compositeVal).parts[0].(*interfaceVal).held {
				when := term.And(h.when, fn.when)
				matches = term.Or(matches, term.And(when, ex.matcherAccepts(n.when(when), c, fn, got)))
			}
		default:
			plain.held = append(plain.held, h)
		}
	}
	isPlain := plain.isNil
	for _, h := range plain.held {
		isPlain = term.Or(isPlain, h.when)
	}
	looks := n.when(isPlain)
	d := &deepComparison{ex: ex, pos: c.pos()}
	anything := holding(types.Typ[types.String], constantString(ex.fn, "mock.Anything", c.pos()))
	isAny := term.Or(d.sameHeld(looks, plain, anything), d.sameHeld(looks, got, anything))
	same := d.sameHeld(looks.when(term.Not(isAny)), plain, got)
	return term.Or(matches, term.And(isPlain, term.Or(isAny, same)))
}

// isTypeCalled returns when text is what package reflect calls typ, with or
// without the name of its package.
func (ex *exec) isTypeCalled(n *node, typ types.Type, text value, pos token.Pos) *term.Term {
	name, ok := writtenName(typ)
	if !ok {
		unsupported(ex.fn, pos, "mock.AnythingOfType for the name of the type "+typeName(typ))
	}
	names := []string{name}
	switch t := types.Unalias(typ).(type) {
	case *types.Named:
		names = append(names, t.Obj().Name())
	case *types.Basic:
	default:
		names = append(names, "") // it has no name
	}
	is := term.False()
	for _, name := range names {
		is = term.Or(is, ex.equal(n, pos, types.Typ[types.String], text, constantString(ex.fn, name, pos)))
	}
	return is
}

// matcherAccepts returns when fn, given to mock.MatchedBy, returns true for got.
func (ex *exec) matcherAccepts(n *node, c modelledCall, fn held, got *interfaceVal) *term.Term {
	param := fn.typ.Underlying().(*types.Signature).Params().At(0).Type()
	accepts := term.False()
	ask := func(when *term.Term, arg value) {
		path := n.when(when)
		if path.reach.IsFalse() {
			return
		}
		accepts = term.Or(accepts, term.And(when, ex.asked(path, c.in, fn.val.(*funcVal), []value{arg}, question{
			by:     "a mock with a mock.MatchedBy function",
			remedy: "make the function return false instead of panicking",
		})))
	}
	switch param.Underlying().(type) {
	case *types.Interface:
		held, ok := ex.implementing(got, param, c.pos())
		ask(term.Or(ok, got.isNil), held)
		return accepts
	case *types.Chan, *types.Signature, *types.Map, *types.Slice, *types.Pointer:
		ask(got.isNil, zeroValue(ex.fn, param, c.pos()))
	}
	for _, h := range got.held {
		if types.AssignableTo(h.typ, param) {
			ask(h.when, h.val)
		}
	}
	return accepts
}

// refuseMockFailure gives up on comparing a with b if one may hold a mockFailure
// and the other a string.
func (ex *exec) refuseMockFailure(a, b *interfaceVal, pos token.Pos) {
	for _, pair := range [][2]*interfaceVal{{a, b}, {b, a}} {
		_, fails := pair[0].of(mockFailure)
		_, isText := pair[1].of(types.Typ[types.String])
		_, both := pair[1].of(mockFailure)
		if fails && (isText || both) {
			unsupported(ex.fn, pos, "the text of a mock's failure")
		}
	}
}
