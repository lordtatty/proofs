// Package term describes the formulas go-proof reasons about.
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
// Terms are immutable and can be shared freely between formulas.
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
)

var kindNames = [...]string{
	KindVar: "var", KindConst: "const", KindNot: "not", KindAnd: "and",
	KindOr: "or", KindEq: "=", KindIte: "ite", KindAdd: "+", KindSub: "-",
	KindNeg: "neg", KindMul: "*", KindUlt: "<u", KindSlt: "<s",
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

// Args returns t's operands. The caller must not modify the slice.
func (t *Term) Args() []*Term { return t.args }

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
func And(a, b *Term) *Term { return op(KindAnd, Bool, mustBool(a), mustBool(b)) }

// Or is a || b.
func Or(a, b *Term) *Term { return op(KindOr, Bool, mustBool(a), mustBool(b)) }

// Implies is "if a then b", the same as !a || b.
func Implies(a, b *Term) *Term { return Or(Not(a), b) }

// Eq is a == b, for two booleans or two bit-vectors of the same width.
func Eq(a, b *Term) *Term { return op(KindEq, Bool, sameSort(a, b)...) }

// Ite is "if cond then a else b"; a and b must have the same sort.
func Ite(cond, a, b *Term) *Term {
	args := sameSort(a, b)
	return op(KindIte, a.sort, mustBool(cond), args[0], args[1])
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

// Ule, Ugt and Uge are the other unsigned comparisons.
func Ule(a, b *Term) *Term { return Not(Ult(b, a)) }
func Ugt(a, b *Term) *Term { return Ult(b, a) }
func Uge(a, b *Term) *Term { return Not(Ult(a, b)) }

// Sle, Sgt and Sge are the other signed comparisons.
func Sle(a, b *Term) *Term { return Not(Slt(b, a)) }
func Sgt(a, b *Term) *Term { return Slt(b, a) }
func Sge(a, b *Term) *Term { return Not(Slt(a, b)) }

func op(k Kind, s Sort, args ...*Term) *Term {
	return &Term{kind: k, sort: s, args: args}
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
