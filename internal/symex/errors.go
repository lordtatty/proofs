package symex

import (
	"go/constant"
	"go/token"
	"go/types"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/go-proof/internal/term"
)

// modelledError is the type of every error made by errors.New or fmt.Errorf.
// Each is a pointer to a variable of its own, fixed to hold what it wraps.
// Its text isn't kept, as nothing that can be translated reads it.
var modelledError = types.NewPointer(types.NewNamed(
	types.NewTypeName(token.NoPos, nil, "modelledError", nil), types.Typ[types.Int], nil))

// newError returns an error unlike any other, which wraps the given errors.
func newError(wrapped ...value) *interfaceVal {
	return holding(modelledError, pointerTo(&object{name: "error", fixed: &compositeVal{parts: wrapped}}))
}

// modelled translates a call to one of the standard library's functions that
// symex describes by what it does, rather than by following its source. It
// returns false for any other function.
func (ex *exec) modelled(n *node, in *ssa.Call, callee *ssa.Function, args []value) (value, bool) {
	switch callee.String() {
	case "errors.New":
		return newError(), true
	case "fmt.Errorf":
		return ex.errorf(n, in, args[1].(*sliceVal)), true
	case "errors.Is":
		err, target := args[0].(*interfaceVal), args[1].(*interfaceVal)
		bothNil := term.And(err.isNil, target.isNil)
		return term.Or(bothNil, ex.wraps(n, in.Pos(), err, target)), true
	}
	return nil, false
}

// errorf handles fmt.Errorf(format, a...).
func (ex *exec) errorf(n *node, in *ssa.Call, a *sliceVal) value {
	args := ex.elements(n, a, types.NewInterfaceType(nil, nil), in.Pos())
	for _, arg := range args {
		for _, h := range arg.(*interfaceVal).held {
			if h.typ != modelledError {
				ex.printsQuietly(h.typ, in.Pos())
			}
		}
	}
	format, ok := in.Call.Args[0].(*ssa.Const)
	if !ok {
		unsupported(ex.fn, in.Pos(), "fmt.Errorf with a format that isn't a constant")
	}
	indexes, ok := wrappedArgs(constant.StringVal(format.Value))
	if !ok {
		unsupported(ex.fn, in.Pos(), "fmt.Errorf with * or [ in its format")
	}
	var wrapped []value
	for _, i := range indexes {
		if i < len(args) {
			given := term.Slt(term.Int(64, int64(i)), a.len)
			missing := &interfaceVal{isNil: term.True()}
			wrapped = append(wrapped, ite(given, args[i], missing))
		}
	}
	return newError(wrapped...)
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

// wraps is when target isn't nil, and err or an error that it wraps, however
// deeply, equals it.
func (ex *exec) wraps(n *node, pos token.Pos, err, target *interfaceVal) *term.Term {
	found := term.False()
	for _, h := range err.held {
		if other, ok := target.of(h.typ); ok && types.Comparable(h.typ) {
			equal := ex.equal(n, pos, h.typ, h.val, other.val)
			found = term.Or(found, term.And(term.And(h.when, other.when), equal))
		}
		if h.typ != modelledError {
			ex.hasNoMethods(h.typ, pos, "Is", "Unwrap")
			continue
		}
		for _, tg := range h.val.(*pointerVal).targets {
			for _, inner := range tg.obj.fixed.(*compositeVal).parts {
				deeper := ex.wraps(n, pos, inner.(*interfaceVal), target)
				found = term.Or(found, term.And(term.And(h.when, tg.when), deeper))
			}
		}
	}
	return found
}

// hasNoMethods gives up if an error of type typ has any of the methods named,
// which errors.Is would call.
func (ex *exec) hasNoMethods(typ types.Type, pos token.Pos, names ...string) {
	methods := types.NewMethodSet(typ)
	for _, name := range names {
		if methods.Lookup(nil, name) != nil {
			unsupported(ex.fn, pos, "errors.Is with a "+typ.String()+", which has its own "+name+" method")
		}
	}
}
