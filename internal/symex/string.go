package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// A string is a sliceVal over an array of bytes that nothing can write to.

var byteType, runeType = types.Typ[types.Uint8], types.Typ[types.Int32]

func isString(typ types.Type) bool {
	b, ok := typ.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// newString returns a string of the first length of bytes.
func newString(bytes []value, length *term.Term) *sliceVal {
	array := &object{name: "string", fixed: &compositeVal{parts: bytes}}
	return &sliceVal{array: pointerTo(array), off: term.Int(64, 0), len: length, cap: length, capIsMin: term.False()}
}

func constantString(fn *ssa.Function, s string, pos token.Pos) *sliceVal {
	if len(s) > maxTextLen {
		unsupported(fn, pos, fmt.Sprintf("string of more than %d bytes", maxTextLen))
	}
	bytes := make([]value, len(s))
	for i := range bytes {
		bytes[i] = term.Const(term.BV(8), uint64(s[i]))
	}
	return newString(bytes, term.Int(64, int64(len(s))))
}

// stringByte handles s[i], where s is a string.
func (ex *exec) stringByte(n *node, in *ssa.Index) value {
	s := ex.value(n, in.X).(*sliceVal)
	return ex.loaded(n, ex.slotAt(n, s, in.Index, in.Pos()), byteType, in.Pos())
}

// sameBytes is a == b for two strings.
func (ex *exec) sameBytes(n *node, a, b *sliceVal, pos token.Pos) *term.Term {
	ex.t.compares(a, b)
	same := term.Eq(a.len, b.len)
	if same.IsFalse() {
		return same
	}
	as, bs := ex.elementsWhere(n, same, a, byteType, pos), ex.elementsWhere(n, same, b, byteType, pos)
	for i := range min(len(as), len(bs)) {
		past := term.Uge(term.Int(64, int64(i)), a.len)
		same = term.And(same, term.Or(past, term.Eq(as[i].(*term.Term), bs[i].(*term.Term))))
	}
	return same
}

// compares notes that the code compares a with b, for Translation.PastText.
func (t *translator) compares(a, b *sliceVal) {
	for _, pair := range [][2]*sliceVal{{a, b}, {b, a}} {
		text, ok := pair[1].constant()
		if ok && len(text) > len(t.pastText) && slices.ContainsFunc(pair[0].array.targets, func(tg target) bool {
			return tg.obj.ofText && tg.obj.kept < len(text)
		}) {
			t.pastText = text
		}
	}
}

// constant returns the text in s, and whether it is always the same.
func (s *sliceVal) constant() (string, bool) {
	if s.off.Kind() != term.KindConst || s.len.Kind() != term.KindConst || len(s.array.targets) != 1 {
		return "", false
	}
	held, ok := s.array.targets[0].obj.fixed.(*compositeVal)
	from, to := s.off.Value(), s.off.Value()+s.len.Value()
	if !ok || from > to || to > uint64(len(held.parts)) {
		return "", false
	}
	var text []byte
	for _, part := range held.parts[from:to] {
		b, ok := part.(*term.Term)
		if !ok || b.Kind() != term.KindConst {
			return "", false
		}
		text = append(text, byte(b.Value()))
	}
	return string(text), true
}

// stringOp handles operators on strings other than == and !=.
func (ex *exec) stringOp(n *node, in *ssa.BinOp) value {
	x, y := ex.value(n, in.X).(*sliceVal), ex.value(n, in.Y).(*sliceVal)
	switch in.Op {
	case token.ADD:
		return ex.joined(n, x, y, in.Pos())
	case token.LSS:
		return ex.sortsBefore(n, x, y, in.Pos())
	case token.GTR:
		return ex.sortsBefore(n, y, x, in.Pos())
	case token.LEQ:
		return term.Not(ex.sortsBefore(n, y, x, in.Pos()))
	case token.GEQ:
		return term.Not(ex.sortsBefore(n, x, y, in.Pos()))
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("operator %v on strings", in.Op))
	return nil
}

// sortsBefore is x < y. It works back from the last byte: whether the rest
// of x sorts before the rest of y is settled by the first bytes, or if they
// are equal, by what follows them.
func (ex *exec) sortsBefore(n *node, x, y *sliceVal, pos token.Pos) *term.Term {
	xs, ys := ex.elements(n, x, byteType, pos), ex.elements(n, y, byteType, pos)
	before := term.Ult(x.len, y.len) // when one is the start of the other
	for i := min(len(xs), len(ys)) - 1; i >= 0; i-- {
		at := term.Int(64, int64(i))
		inBoth := term.And(term.Ult(at, x.len), term.Ult(at, y.len))
		xb, yb := xs[i].(*term.Term), ys[i].(*term.Term)
		byBytes := term.Ite(term.Eq(xb, yb), before, term.Ult(xb, yb))
		before = term.Ite(inBoth, byBytes, term.Ult(x.len, y.len))
	}
	return before
}

// order is -1 if x sorts before y, 0 if they are the same and 1 otherwise.
func (ex *exec) order(n *node, x, y *sliceVal, pos token.Pos) *term.Term {
	unlessBefore := term.Ite(ex.sameBytes(n, x, y, pos), term.Int(64, 0), term.Int(64, 1))
	return term.Ite(ex.sortsBefore(n, x, y, pos), term.Int(64, -1), unlessBefore)
}

// joined is x + y.
func (ex *exec) joined(n *node, x, y *sliceVal, pos token.Pos) *sliceVal {
	xs, ys := ex.elements(n, x, byteType, pos), ex.elements(n, y, byteType, pos)
	if x.len.Kind() == term.KindConst {
		return newString(slices.Concat(xs, ys), term.Add(x.len, y.len))
	}
	bytes := slices.Concat(xs, zeroArray(ex.fn, byteType, len(ys), pos).parts)
	for i := range bytes {
		for j := range ys {
			at := term.Add(x.len, term.Int(64, int64(j)))
			bytes[i] = ite(term.Eq(at, term.Int(64, int64(i))), ys[j], bytes[i])
		}
	}
	return newString(bytes, term.Add(x.len, y.len))
}

// convertString handles conversions to and from strings. Each makes a copy.
func (ex *exec) convertString(n *node, in *ssa.Convert) value {
	if isString(in.Type()) && isBytes(in.X.Type()) {
		b := ex.value(n, in.X).(*sliceVal)
		return newString(ex.elements(n, b, byteType, in.Pos()), b.len)
	}
	if isString(in.X.Type()) && isBytes(in.Type()) {
		return ex.asBytes(n, ex.value(n, in.X).(*sliceVal), in.Pos())
	}
	if isString(in.X.Type()) && isRunes(in.Type()) {
		return ex.runesOf(n, ex.value(n, in.X).(*sliceVal), in.Pos())
	}
	if isString(in.Type()) && isRunes(in.X.Type()) {
		s := ex.value(n, in.X).(*sliceVal)
		return ex.encodedText(ex.elements(n, s, runeType, in.Pos()), s.len, true, in.Pos())
	}
	if from, ok := in.X.Type().Underlying().(*types.Basic); ok && from.Info()&types.IsInteger != 0 {
		return ex.encodedText([]value{ex.scalar(n, in.X)}, term.Int(64, 1), !isUnsigned(from), in.Pos())
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("conversion from %v to %v", in.X.Type(), in.Type()))
	return nil
}

// asBytes is []byte(s), for a string s.
func (ex *exec) asBytes(n *node, s *sliceVal, pos token.Pos) *sliceVal {
	array := &object{name: "bytes", grows: true}
	n.mem[array] = &compositeVal{parts: ex.elements(n, s, byteType, pos)}
	return &sliceVal{array: pointerTo(array), off: term.Int(64, 0), len: s.len, cap: s.len, capIsMin: term.True()}
}

func isRunes(typ types.Type) bool {
	s, ok := typ.Underlying().(*types.Slice)
	return ok && types.Identical(s.Elem().Underlying(), runeType)
}

func isBytes(typ types.Type) bool {
	s, ok := typ.Underlying().(*types.Slice)
	return ok && types.Identical(s.Elem().Underlying(), byteType)
}
