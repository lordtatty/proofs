// Package float does Go's floating-point arithmetic on terms.
//
// A float is a bit-vector holding its bits, laid out as IEEE 754 says: a sign,
// an exponent and a fraction. Results round to the nearest float, and to the
// even one of two that are equally near, as in Go. An operation that gives a
// NaN always gives the same one, although Go doesn't promise which.
package float

import (
	"math"

	"github.com/lordtatty/proofs/internal/term"
)

// Format is a floating-point type.
type Format struct {
	width  int // bits in all
	digits int // binary digits of precision, with the leading 1 that isn't stored
}

// The formats of Go's float32 and float64.
var (
	Float32 = Format{width: 32, digits: 24}
	Float64 = Format{width: 64, digits: 53}
)

// Sort is the sort of the terms that hold f's floats.
func (f Format) Sort() term.Sort { return term.BV(f.width) }

// Digits is how many binary digits f's floats have, at most.
func (f Format) Digits() int { return f.digits }

func (f Format) fraction() int { return f.digits - 1 }

// infinite is the exponent bits of an infinity or NaN.
func (f Format) infinite() int64 { return 1<<(f.width-f.digits) - 1 }

// bias is the exponent bits of 1.
func (f Format) bias() int64 { return f.infinite() / 2 }

func (f Format) bits(v uint64) *term.Term { return term.Const(f.Sort(), v) }

// Of32 and Of64 return the float x as a constant.
func Of32(x float32) *term.Term { return Float32.bits(uint64(math.Float32bits(x))) }
func Of64(x float64) *term.Term { return Float64.bits(math.Float64bits(x)) }

func (f Format) signBit() *term.Term { return f.bits(1 << (f.width - 1)) }
func (f Format) infinity() *term.Term {
	return f.bits(uint64(f.infinite()) << f.fraction())
}

// nan is the one that math.NaN returns, or as a float32, what it converts to.
func (f Format) nan() *term.Term {
	bits := uint64(f.infinite())<<f.fraction() | 1<<(f.fraction()-1)
	if f == Float64 {
		bits |= 1
	}
	return f.bits(bits)
}

// Exponents are 16 bits, which is room to add and subtract them freely.
// Significands are 64.
const expWidth = 16

func exponent(v int64) *term.Term     { return term.Int(expWidth, v) }
func significand(v uint64) *term.Term { return term.Const(term.BV(64), v) }

// number is a float taken apart. Unless it is infinite or NaN, its size is
// sig * 2^exp.
type number struct {
	neg, inf, nan *term.Term
	exp, sig      *term.Term
}

func (f Format) parts(a *term.Term) number {
	stored := f.exponentBits(a)
	fraction := term.BvAnd(term.ZeroExt(a, 64), significand(1<<f.fraction()-1))
	special := term.Eq(stored, exponent(f.infinite()))
	whole := term.Eq(fraction, significand(0))
	small := term.Eq(stored, exponent(0)) // no leading 1, and the exponent of the next size up
	return number{
		neg: f.IsNegative(a),
		inf: term.And(special, whole),
		nan: term.And(special, term.Not(whole)),
		exp: term.Sub(term.Ite(small, exponent(1), stored), exponent(f.bias()+int64(f.fraction()))),
		sig: term.Ite(small, fraction, term.BvOr(fraction, significand(1<<f.fraction()))),
	}
}

func (f Format) exponentBits(a *term.Term) *term.Term {
	high := term.Trunc(term.Lshr(term.ZeroExt(a, 64), significand(uint64(f.fraction()))), expWidth)
	return term.BvAnd(high, exponent(f.infinite()))
}

// IsNegative is when a has a minus sign, as -0 does.
func (f Format) IsNegative(a *term.Term) *term.Term { return term.Slt(a, f.bits(0)) }

// size is a without its sign.
func (f Format) size(a *term.Term) *term.Term { return term.BvAnd(a, term.BvNot(f.signBit())) }

func (n number) isZero() *term.Term { return term.Eq(n.sig, significand(0)) }

// scaled returns n with its significand's first 1 at bit top, unless that is
// 0. It must have no 1 above there.
func (n number) scaled(top int) number {
	for shift := 32; shift > 0; shift /= 2 {
		if shift > top {
			continue
		}
		low := term.Ult(n.sig, significand(1<<(top+1-shift)))
		n.sig = term.Ite(low, term.Shl(n.sig, significand(uint64(shift))), n.sig)
		n.exp = term.Ite(low, term.Sub(n.exp, exponent(int64(shift))), n.exp)
	}
	return n
}

// shiftedRight returns sig >> by, with the last bit set if a 1 was lost.
func shiftedRight(sig, by *term.Term) *term.Term {
	by = term.ZeroExt(term.Ite(term.Ult(by, exponent(63)), by, exponent(63)), 64)
	shifted := term.Lshr(sig, by)
	return markedIf(term.Not(term.Eq(term.Shl(shifted, by), sig)), shifted)
}

// markedIf returns sig with its last bit set if lost holds: that there were
// lower digits that weren't 0.
func markedIf(lost, sig *term.Term) *term.Term {
	return term.Ite(lost, term.BvOr(sig, significand(1)), sig)
}

// rounded puts together the float nearest to n. The last bit of n's
// significand may stand for lower digits, if there are more digits above it
// than fit in f.
func (f Format) rounded(n number) *term.Term {
	zero := n.isZero()
	n = n.scaled(63)
	stored := term.Add(n.exp, exponent(63+f.bias()))
	small := term.Slt(stored, exponent(1))
	sig := term.Ite(small, shiftedRight(n.sig, term.Sub(exponent(1), stored)), n.sig)

	kept := term.Lshr(sig, significand(uint64(64-f.digits)))
	rest := term.Shl(sig, significand(uint64(f.digits)))
	half := significand(1 << 63)
	odd := term.Not(term.Eq(term.BvAnd(kept, significand(1)), significand(0)))
	up := term.Or(term.Ult(half, rest), term.And(term.Eq(rest, half), odd))

	// The leading 1 in kept adds one to the exponent bits. Rounding up may
	// carry into them too, which gives the next float in every case.
	below := term.ZeroExt(term.Ite(small, exponent(0), term.Sub(stored, exponent(1))), 64)
	bits := term.Add(term.Shl(below, significand(uint64(f.fraction()))), kept)
	bits = term.Trunc(term.Ite(up, term.Add(bits, significand(1)), bits), f.width)

	tooBig := term.Sge(stored, exponent(f.infinite()))
	bits = term.Ite(term.Or(n.inf, tooBig), f.infinity(), bits)
	bits = term.Ite(term.And(zero, term.Not(n.inf)), f.bits(0), bits)
	bits = term.Ite(n.neg, term.BvOr(bits, f.signBit()), bits)
	return term.Ite(n.nan, f.nan(), bits)
}

// IsNaN is when a isn't a number.
func (f Format) IsNaN(a *term.Term) *term.Term { return term.Ult(f.infinity(), f.size(a)) }

// IsInfinite is when a is an infinity, of either sign.
func (f Format) IsInfinite(a *term.Term) *term.Term { return term.Eq(f.size(a), f.infinity()) }

// Eq is a == b.
func (f Format) Eq(a, b *term.Term) *term.Term {
	zeros := term.Eq(f.size(term.BvOr(a, b)), f.bits(0)) // 0 == -0
	return term.And(term.Not(f.IsNaN(a)), term.Or(term.Eq(a, b), zeros))
}

// Less is a < b.
func (f Format) Less(a, b *term.Term) *term.Term {
	zeros := term.Eq(f.size(term.BvOr(a, b)), f.bits(0))
	less := term.Ite(f.IsNegative(a),
		term.Ite(f.IsNegative(b), term.Ult(b, a), term.Not(zeros)),
		term.And(term.Not(f.IsNegative(b)), term.Ult(a, b)))
	return term.And(f.numbers(a, b), less)
}

// LessEq is a <= b.
func (f Format) LessEq(a, b *term.Term) *term.Term { return term.Or(f.Less(a, b), f.Eq(a, b)) }

// numbers is when neither a nor b is NaN.
func (f Format) numbers(a, b *term.Term) *term.Term {
	return term.Not(term.Or(f.IsNaN(a), f.IsNaN(b)))
}

// Min is Go's min(a, b): NaN if either is, and -0 before 0.
func (f Format) Min(a, b *term.Term) *term.Term {
	least := term.Ite(term.Or(f.Less(a, b), term.And(f.Eq(a, b), f.IsNegative(a))), a, b)
	return term.Ite(f.numbers(a, b), least, f.nan())
}

// Max is Go's max(a, b).
func (f Format) Max(a, b *term.Term) *term.Term { return f.Neg(f.Min(f.Neg(a), f.Neg(b))) }

// Abs is math.Abs(a).
func (f Format) Abs(a *term.Term) *term.Term { return f.size(a) }

// AsNaN returns the bits a, changed where need be to make a NaN.
func (f Format) AsNaN(a *term.Term) *term.Term {
	return term.BvOr(a, f.bits(uint64(f.infinite())<<f.fraction()|1<<(f.fraction()-1)))
}

// Neg is -a.
func (f Format) Neg(a *term.Term) *term.Term { return term.BvXor(a, f.signBit()) }

// Sub is a - b.
func (f Format) Sub(a, b *term.Term) *term.Term { return f.Add(a, f.Neg(b)) }

// Add is a + b.
func (f Format) Add(a, b *term.Term) *term.Term {
	swap := term.Ult(f.size(a), f.size(b))
	big, small := f.parts(term.Ite(swap, b, a)), f.parts(term.Ite(swap, a, b))
	sameSign := term.Eq(big.neg, small.neg)

	const spare = 10 // digits to work with below the last, leaving one for a carry
	bigSig := term.Shl(big.sig, significand(spare))
	smallSig := shiftedRight(term.Shl(small.sig, significand(spare)), term.Sub(big.exp, small.exp))
	sum := number{
		sig: term.Ite(sameSign, term.Add(bigSig, smallSig), term.Sub(bigSig, smallSig)),
		exp: term.Sub(big.exp, exponent(spare)),
		inf: big.inf,
		nan: term.Or(term.Or(big.nan, small.nan), term.And(small.inf, term.Not(sameSign))),
	}
	sum.neg = term.And(big.neg, term.Or(sameSign, term.Not(sum.isZero())))
	return f.rounded(sum)
}

// Mul is a * b.
func (f Format) Mul(a, b *term.Term) *term.Term {
	x, y := f.parts(a).scaled(f.fraction()), f.parts(b).scaled(f.fraction())
	// Each significand is split in two, as 64 bits can't hold the product of
	// two whole ones. The product's lowest digits only matter if not 0.
	half := (f.digits + 1) / 2
	dropped := max(0, 2*f.digits-half-63) // as well as the lowest half
	low := func(sig *term.Term) *term.Term { return term.BvAnd(sig, significand(1<<half-1)) }
	high := func(sig *term.Term) *term.Term { return term.Lshr(sig, significand(uint64(half))) }
	last := term.Mul(low(x.sig), low(y.sig))
	middle := term.Add(term.Add(term.Mul(high(x.sig), low(y.sig)), term.Mul(low(x.sig), high(y.sig))), high(last))
	first := term.Mul(high(x.sig), high(y.sig))
	lost := term.Or(
		term.Not(term.Eq(low(last), significand(0))),
		term.Not(term.Eq(term.BvAnd(middle, significand(1<<dropped-1)), significand(0))))

	return f.rounded(number{
		sig: markedIf(lost, term.Add(term.Shl(first, significand(uint64(half-dropped))), term.Lshr(middle, significand(uint64(dropped))))),
		exp: term.Add(term.Add(x.exp, y.exp), exponent(int64(half+dropped))),
		neg: term.Not(term.Eq(x.neg, y.neg)),
		inf: term.Or(x.inf, y.inf),
		nan: term.Or(term.Or(x.nan, y.nan), term.Or(term.And(x.inf, y.isZero()), term.And(x.isZero(), y.inf))),
	})
}

// Div is a / b.
func (f Format) Div(a, b *term.Term) *term.Term {
	x, y := f.parts(a).scaled(f.fraction()), f.parts(b).scaled(f.fraction())
	quotient, rest := significand(0), x.sig
	places := f.digits + 2 // after the point
	for range places + 1 {
		fits := term.Uge(rest, y.sig)
		quotient = term.Shl(quotient, significand(1))
		quotient = term.Ite(fits, term.BvOr(quotient, significand(1)), quotient)
		rest = term.Shl(term.Ite(fits, term.Sub(rest, y.sig), rest), significand(1))
	}
	return f.rounded(number{
		sig: markedIf(term.Not(term.Eq(rest, significand(0))), term.Ite(y.inf, significand(0), quotient)),
		exp: term.Sub(term.Sub(x.exp, y.exp), exponent(int64(places))),
		neg: term.Not(term.Eq(x.neg, y.neg)),
		inf: term.Or(x.inf, y.isZero()),
		nan: term.Or(term.Or(x.nan, y.nan), term.Or(term.And(x.inf, y.inf), term.And(x.isZero(), y.isZero()))),
	})
}

// Sqrt is math.Sqrt(a).
func (f Format) Sqrt(a *term.Term) *term.Term {
	x := f.parts(a).scaled(f.fraction())
	odd := term.Not(term.Eq(term.BvAnd(x.exp, exponent(1)), exponent(0)))
	sig := term.Ite(odd, term.Shl(x.sig, significand(1)), x.sig)
	exp := term.Ite(odd, term.Sub(x.exp, exponent(1)), x.exp)

	// This finds the root of sig * 4^places a digit at a time, taking two
	// digits of sig in turn.
	const places = 30
	root, rest := significand(0), significand(0)
	for digit := (f.digits+2)/2 - 1 + places; digit >= 0; digit-- {
		rest = term.Shl(rest, significand(2))
		if digit >= places {
			next := term.Lshr(sig, significand(uint64(2*(digit-places))))
			rest = term.BvOr(rest, term.BvAnd(next, significand(3)))
		}
		try := term.BvOr(term.Shl(root, significand(2)), significand(1))
		fits := term.Uge(rest, try)
		rest = term.Ite(fits, term.Sub(rest, try), rest)
		root = term.Shl(root, significand(1))
		root = term.Ite(fits, term.BvOr(root, significand(1)), root)
	}
	return f.rounded(number{
		sig: markedIf(term.Not(term.Eq(rest, significand(0))), root),
		exp: term.Sub(term.Ashr(exp, exponent(1)), exponent(places)),
		neg: x.neg, // only -0 has a root
		inf: x.inf,
		nan: term.Or(x.nan, term.And(x.neg, term.Not(x.isZero()))),
	})
}

// To is a converted to the format g.
func (f Format) To(g Format, a *term.Term) *term.Term {
	if f == g {
		return a
	}
	return g.rounded(f.parts(a))
}

// OfInt is the integer i converted to a float.
func (f Format) OfInt(i *term.Term, signed bool) *term.Term {
	i = term.Resize(i, 64, signed)
	neg := term.False()
	if signed {
		neg = term.Slt(i, significand(0))
	}
	return f.rounded(number{sig: term.Ite(neg, term.Neg(i), i), exp: exponent(0), neg: neg, inf: term.False(), nan: term.False()})
}

// ToInt is a converted to an integer, dropping any fraction, and whether the
// integer fits in width bits. If it doesn't, Go promises nothing about it.
func (f Format) ToInt(a *term.Term, width int, signed bool) (i, fits *term.Term) {
	x := f.parts(a)
	left := term.Shl(x.sig, term.ZeroExt(x.exp, 64))
	right := term.Lshr(x.sig, term.ZeroExt(term.Neg(x.exp), 64))
	size := term.Ite(term.Slt(x.exp, exponent(0)), right, left)

	most, least := significand(^uint64(0)>>(64-width)), significand(0) // least is without its sign
	if signed {
		most, least = significand(1<<(width-1)-1), significand(1<<(width-1))
	}
	fits = term.And(
		term.Slt(f.exponentBits(a), exponent(f.bias()+64)),
		term.Ule(size, term.Ite(x.neg, least, most)))
	return term.Trunc(term.Ite(x.neg, term.Neg(size), size), width), fits
}

// Trunc is math.Trunc(a).
func (f Format) Trunc(a *term.Term) *term.Term {
	whole, _ := f.whole(a)
	return whole
}

// Floor is math.Floor(a).
func (f Format) Floor(a *term.Term) *term.Term { return f.awayFromZero(a, f.IsNegative(a)) }

// Ceil is math.Ceil(a).
func (f Format) Ceil(a *term.Term) *term.Term {
	return f.awayFromZero(a, term.Not(f.IsNegative(a)))
}

// awayFromZero is a without its fraction, but the next whole number away from
// zero if it had one and cond holds.
func (f Format) awayFromZero(a, cond *term.Term) *term.Term {
	whole, unit := f.whole(a)
	one := term.BvOr(term.BvAnd(a, f.signBit()), f.bits(uint64(f.bias())<<f.fraction()))
	next := term.Ite(term.Eq(f.size(whole), f.bits(0)), one, term.Add(whole, unit))
	return term.Ite(term.And(cond, term.Not(term.Or(f.IsNaN(a), term.Eq(whole, a)))), next, whole)
}

// whole is a without its fraction, and what to add to the bits of that to get
// the next whole number away from zero, unless it is 0.
func (f Format) whole(a *term.Term) (whole, unit *term.Term) {
	above := term.Sub(f.exponentBits(a), exponent(f.bias())) // how many digits of the fraction are whole
	unit = term.Lshr(f.bits(1<<f.fraction()), term.Resize(above, f.width, true))
	whole = term.BvAnd(a, term.Neg(unit))
	whole = term.Ite(term.Slt(above, exponent(int64(f.fraction()))), whole, a)
	return term.Ite(term.Slt(above, exponent(0)), term.BvAnd(a, f.signBit()), whole), unit
}
