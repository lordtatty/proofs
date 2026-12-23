// Package term describes the formulas that package prove reasons about.
//
// A formula is a tree of Terms, built with the functions in this package:
//
//	x := term.Var("x", term.BV(64))                   // a 64-bit integer unknown
//	abs := term.Ite(term.Slt(x, zero), term.Neg(x), x) // if x < 0 { -x } else { x }
//	broken := term.Slt(abs, zero)                     // "abs is negative"
//
// Integers are fixed-width bit-vectors that wrap on overflow, exactly like
// Go's int8 ... int64 and uint8 ... uint64. A bit-vector has no sign of its
// own; signed and unsigned operations (Slt versus Ult) read the same bits
// differently, just as Go's int8(-1) and uint8(255) are the same byte.
//
// Terms are immutable and can be shared freely between formulas. Formulas
// whose value is plain from their constants are simplified as they are built:
// Add of 1 and 2 is the constant 3.
package term

import (
	"fmt"
	"strings"
)

// Sort is the type of a term: a boolean, or a bit-vector of a fixed width.
type Sort struct {
	width int // 0 means boolean
}

// Bool is the sort of true/false terms.
var Bool = Sort{}

// MaxWidth is the widest bit-vector supported.
const MaxWidth = 64

// BV returns the sort of bit-vectors with the given width in bits,
// from 1 to MaxWidth.
func BV(width int) Sort {
	if width < 1 || width > MaxWidth {
		panic(fmt.Sprintf("term: bit-vector width %d out of range 1..%d", width, MaxWidth))
	}
	return Sort{width: width}
}

// IsBool reports whether s is Bool.
func (s Sort) IsBool() bool { return s.width == 0 }

// Width returns a bit-vector sort's width in bits, or 0 for Bool.
func (s Sort) Width() int { return s.width }

func (s Sort) String() string {
	if s.IsBool() {
		return "bool"
	}
	return fmt.Sprintf("bv%d", s.width)
}

// mask returns a uint64 with the sort's low width bits set.
func (s Sort) mask() uint64 {
	if s.IsBool() {
		return 1
	}
	if s.width == 64 {
		return ^uint64(0)
	}
	return 1<<s.width - 1
}

// Kind says which operation a term is.
type Kind int

// The kinds of term. Each matches the constructor of the same name.
const (
	KindVar Kind = iota
	KindConst
	KindNot
	KindAnd
	KindOr
	KindEq
	KindIte
	KindAdd
	KindSub
	KindNeg
	KindMul
	KindUlt
	KindSlt
	KindUdiv
	KindUrem
	KindSdiv
	KindSrem
	KindBvAnd
	KindBvOr
	KindBvXor
	KindBvNot
	KindShl
	KindLshr
	KindAshr
	KindZeroExt
	KindSignExt
	KindTrunc
)

var kindNames = [...]string{
	KindVar: "var", KindConst: "const", KindNot: "not", KindAnd: "and",
	KindOr: "or", KindEq: "=", KindIte: "ite", KindAdd: "+", KindSub: "-",
	KindNeg: "neg", KindMul: "*", KindUlt: "<u", KindSlt: "<s",
	KindUdiv: "/u", KindUrem: "%u", KindSdiv: "/s", KindSrem: "%s",
	KindBvAnd: "&", KindBvOr: "|", KindBvXor: "^", KindBvNot: "~",
	KindShl: "<<", KindLshr: ">>u", KindAshr: ">>s",
	KindZeroExt: "zext", KindSignExt: "sext", KindTrunc: "trunc",
}

func (k Kind) String() string { return kindNames[k] }

// Term is one node of a formula.
type Term struct {
	kind  Kind
	sort  Sort
	name  string  // KindVar only
	value uint64  // KindConst only; booleans are 0 or 1
	args  []*Term // operands, in order
}

// Kind returns the operation t performs.
func (t *Term) Kind() Kind { return t.kind }

// Sort returns t's type.
func (t *Term) Sort() Sort { return t.sort }

// Name returns a variable's name.
func (t *Term) Name() string { return t.name }

// Value returns a constant's value: its bits, or 0/1 for a boolean.
func (t *Term) Value() uint64 { return t.value }

// IsTrue and IsFalse report whether t is that boolean constant. A formula
// that merely always comes out that way may be neither.
func (t *Term) IsTrue() bool  { return t.sort.IsBool() && t.kind == KindConst && t.value == 1 }
func (t *Term) IsFalse() bool { return t.sort.IsBool() && t.kind == KindConst && t.value == 0 }

// Args returns t's operands. The caller must not modify the slice.
func (t *Term) Args() []*Term { return t.args }

// WithArgs returns the operation t performs on other operands of the same
// sorts, given in the same order.
func (t *Term) WithArgs(args ...*Term) *Term { return op(t.kind, t.sort, args...) }

func (t *Term) String() string {
	switch t.kind {
	case KindVar:
		return t.name
	case KindConst:
		if t.sort.IsBool() {
			return fmt.Sprint(t.value == 1)
		}
		return fmt.Sprintf("%d:%v", t.value, t.sort)
	}
	parts := make([]string, len(t.args))
	for i, a := range t.args {
		parts[i] = a.String()
	}
	return fmt.Sprintf("(%v %s)", t.kind, strings.Join(parts, " "))
}

// Var returns a named unknown. Terms with the same name are the same unknown,
// so they must also have the same sort.
func Var(name string, s Sort) *Term {
	return &Term{kind: KindVar, sort: s, name: name}
}

// Const returns a constant of sort s. For bit-vectors, bits above the width
// are dropped; for Bool, any non-zero value is true.
func Const(s Sort, value uint64) *Term {
	if s.IsBool() && value != 0 {
		value = 1
	}
	return &Term{kind: KindConst, sort: s, value: value & s.mask()}
}

// Int returns a bit-vector constant of the given width holding v in two's
// complement, as Go would store it in a signed integer of that width.
func Int(width int, v int64) *Term { return Const(BV(width), uint64(v)) }

// True and False return the boolean constants.
func True() *Term  { return Const(Bool, 1) }
func False() *Term { return Const(Bool, 0) }

// Not is boolean negation: !a.
func Not(a *Term) *Term { return op(KindNot, Bool, mustBool(a)) }

// And is a && b.
func And(a, b *Term) *Term {
	switch mustBool(a); {
	case mustBool(b).IsFalse() || a.IsTrue():
		return b
	case a.IsFalse() || b.IsTrue():
		return a
	}
	return op(KindAnd, Bool, a, b)
}

// Or is a || b.
func Or(a, b *Term) *Term {
	switch mustBool(a); {
	case mustBool(b).IsTrue() || a.IsFalse():
		return b
	case a.IsTrue() || b.IsFalse():
		return a
	}
	return op(KindOr, Bool, a, b)
}

// Implies is "if a then b", the same as !a || b.
func Implies(a, b *Term) *Term { return Or(Not(a), b) }

// Eq is a == b, for two booleans or two bit-vectors of the same width.
func Eq(a, b *Term) *Term {
	if a == b {
		return True()
	}
	return op(KindEq, Bool, sameSort(a, b)...)
}

// Ite is "if cond then a else b"; a and b must have the same sort.
func Ite(cond, a, b *Term) *Term {
	sameSort(a, b)
	switch {
	case mustBool(cond).IsTrue() || a == b:
		return a
	case cond.IsFalse():
		return b
	case a.kind == KindConst && b.kind == KindConst && a.value == b.value:
		return a
	}
	return op(KindIte, a.sort, cond, a, b)
}

// Add is a + b, wrapping on overflow.
func Add(a, b *Term) *Term { return bvOp(KindAdd, a, b) }

// Sub is a - b, wrapping on overflow.
func Sub(a, b *Term) *Term { return bvOp(KindSub, a, b) }

// Mul is a * b, wrapping on overflow.
func Mul(a, b *Term) *Term { return bvOp(KindMul, a, b) }

// Neg is -a in two's complement, so Neg of the minimum signed value is itself.
func Neg(a *Term) *Term { return op(KindNeg, mustBV(a).sort, a) }

// Ult is a < b reading both as unsigned integers.
func Ult(a, b *Term) *Term { return op(KindUlt, Bool, bvArgs(a, b)...) }

// Slt is a < b reading both as signed (two's complement) integers.
func Slt(a, b *Term) *Term { return op(KindSlt, Bool, bvArgs(a, b)...) }

// Udiv and Urem are a / b and a % b reading both as unsigned integers.
//
// Division by zero has no meaning in Go (it panics), but every term needs
// a value, so this package fixes one, as the SMT-LIB standard does:
// a / 0 is all ones and a % 0 is a. Callers that care must check for
// zero themselves, as symex does to report the panic.
func Udiv(a, b *Term) *Term { return bvOp(KindUdiv, a, b) }
func Urem(a, b *Term) *Term { return bvOp(KindUrem, a, b) }

// Sdiv and Srem are Go's a / b and a % b on signed integers: the quotient
// is truncated towards zero and the remainder takes the sign of a. As in
// Go, MinInt / -1 overflows back to MinInt and MinInt % -1 is 0. Division
// by zero follows Udiv and Urem on the magnitudes.
func Sdiv(a, b *Term) *Term { return bvOp(KindSdiv, a, b) }
func Srem(a, b *Term) *Term { return bvOp(KindSrem, a, b) }

// BvAnd, BvOr and BvXor are Go's bitwise &, | and ^ on integers.
func BvAnd(a, b *Term) *Term { return bvOp(KindBvAnd, a, b) }
func BvOr(a, b *Term) *Term  { return bvOp(KindBvOr, a, b) }
func BvXor(a, b *Term) *Term { return bvOp(KindBvXor, a, b) }

// BvNot is Go's bitwise complement, ^a.
func BvNot(a *Term) *Term { return op(KindBvNot, mustBV(a).sort, a) }

// Shl, Lshr and Ashr shift a by n bits: left, right filling with zeros
// (Go's >> on unsigned), and right copying the sign bit (Go's >> on signed).
// n is read as unsigned and has a's sort; shifting by the width or more
// gives 0, or all copies of the sign bit for Ashr, as in Go.
func Shl(a, n *Term) *Term  { return bvOp(KindShl, a, n) }
func Lshr(a, n *Term) *Term { return bvOp(KindLshr, a, n) }
func Ashr(a, n *Term) *Term { return bvOp(KindAshr, a, n) }

// ZeroExt widens a to width bits, filling the new high bits with zeros,
// like converting a uint8 to a uint64.
func ZeroExt(a *Term, width int) *Term { return resize(KindZeroExt, a, width, true) }

// SignExt widens a to width bits, copying its sign bit into the new high
// bits, like converting an int8 to an int64.
func SignExt(a *Term, width int) *Term { return resize(KindSignExt, a, width, true) }

// Trunc keeps the low width bits of a, like converting an int64 to an int8.
func Trunc(a *Term, width int) *Term { return resize(KindTrunc, a, width, false) }

// Resize converts a to width bits the way a Go integer conversion does:
// truncating if narrower, and sign- or zero-extending if wider depending
// on whether a's Go type is signed.
func Resize(a *Term, width int, signed bool) *Term {
	switch {
	case width == mustBV(a).sort.width:
		return a
	case width < a.sort.width:
		return Trunc(a, width)
	case signed:
		return SignExt(a, width)
	default:
		return ZeroExt(a, width)
	}
}

func resize(k Kind, a *Term, width int, wider bool) *Term {
	from := mustBV(a).sort.width
	if wider && width < from || !wider && width > from {
		panic(fmt.Sprintf("term: cannot %v %v to %d bits", k, a.sort, width))
	}
	return op(k, BV(width), a)
}

// Ule, Ugt and Uge are the other unsigned comparisons.
func Ule(a, b *Term) *Term { return Not(Ult(b, a)) }
func Ugt(a, b *Term) *Term { return Ult(b, a) }
func Uge(a, b *Term) *Term { return Not(Ult(a, b)) }

// Sle, Sgt and Sge are the other signed comparisons.
func Sle(a, b *Term) *Term { return Not(Slt(b, a)) }
func Sgt(a, b *Term) *Term { return Slt(b, a) }
func Sge(a, b *Term) *Term { return Not(Slt(a, b)) }

// op returns the operation k on args, worked out if they are all constants.
func op(k Kind, s Sort, args ...*Term) *Term {
	t := &Term{kind: k, sort: s, args: args}
	for _, a := range args {
		if a.kind != KindConst {
			return t
		}
	}
	return Const(s, Eval(t, nil))
}

func bvOp(k Kind, a, b *Term) *Term {
	args := bvArgs(a, b)
	return op(k, a.sort, args...)
}

func bvArgs(a, b *Term) []*Term {
	mustBV(a)
	return sameSort(a, b)
}

func sameSort(a, b *Term) []*Term {
	if a.sort != b.sort {
		panic(fmt.Sprintf("term: sort mismatch: %v is %v but %v is %v", a, a.sort, b, b.sort))
	}
	return []*Term{a, b}
}

func mustBool(a *Term) *Term {
	if !a.sort.IsBool() {
		panic(fmt.Sprintf("term: %v is %v, want bool", a, a.sort))
	}
	return a
}

func mustBV(a *Term) *Term {
	if a.sort.IsBool() {
		panic(fmt.Sprintf("term: %v is bool, want a bit-vector", a))
	}
	return a
}
