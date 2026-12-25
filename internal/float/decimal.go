package float

import "github.com/lordtatty/proofs/internal/term"

// MostPlaces is the most digits after the point that Decimal can work out.
const MostPlaces = 15

// halfBits is how many bits each half of a fraction has; see fraction. Ten
// times one of them still fits in 64.
const halfBits = 60

// Decimal is the size of a, rounded to a number of decimal places as strconv
// does it: to the nearest, or if two are equally near, to the one whose last
// digit is even. It returns the whole part as 64 bits and each digit after the
// point as 8, and when a is so large, infinite or NaN that these mean nothing.
func (f Format) Decimal(a *term.Term, places int) (whole *term.Term, digits []*term.Term, isLost *term.Term) {
	x := f.parts(a)
	isLost = term.Sge(f.exponentBits(a), exponent(f.bias()+63))
	whole, rest := x.split()
	digits = make([]*term.Term, places)
	last := whole
	for i := range digits {
		last, rest = rest.timesTen()
		digits[i] = term.Trunc(last, 8)
	}
	isOdd := term.Eq(term.BvAnd(last, significand(1)), significand(1))
	carry := rest.roundsUp(isOdd)
	for i := places - 1; i >= 0; i-- {
		isNine := term.Eq(digits[i], term.Int(8, 9))
		digits[i] = term.Ite(carry, term.Ite(isNine, term.Int(8, 0), term.Add(digits[i], term.Int(8, 1))), digits[i])
		carry = term.And(carry, isNine)
	}
	return term.Ite(carry, term.Add(whole, significand(1)), whole), digits, isLost
}

// fraction is a number from 0 up to 1: high / 2^60 + low / 2^120.
type fraction struct{ high, low *term.Term }

// split returns the whole part of n's size, which must be less than 2^64, and
// the rest. Anything in the rest below 2^-120 only counts as something, which is
// all that rounding to MostPlaces needs.
func (n number) split() (whole *term.Term, rest fraction) {
	places := term.ZeroExt(term.Neg(n.exp), 64) // how many bits of n are after the point, if any
	is := func(most uint64) *term.Term { return term.Ule(places, significand(most)) }
	up := func(by uint64) *term.Term { return term.Shl(n.sig, term.Sub(significand(by), places)) }
	down := func(by *term.Term) *term.Term { return term.Lshr(n.sig, by) }
	isWhole := term.Sge(n.exp, exponent(0))
	zero, half, all := significand(0), significand(halfBits), significand(1<<halfBits-1)

	whole = term.Ite(isWhole, term.Shl(n.sig, term.ZeroExt(n.exp, 64)), down(places))
	high := term.Ite(is(halfBits), term.BvAnd(up(halfBits), all), down(term.Sub(places, half)))
	low := term.Ite(is(halfBits), zero, term.Ite(is(2*halfBits), term.BvAnd(up(2*halfBits), all), markedIf(term.Not(n.isZero()), zero)))
	return whole, fraction{term.Ite(isWhole, zero, high), term.Ite(isWhole, zero, low)}
}

// timesTen returns the whole part of ten times x, and the rest.
func (x fraction) timesTen() (digit *term.Term, rest fraction) {
	ten := func(t *term.Term) *term.Term {
		return term.Add(term.Shl(t, significand(3)), term.Shl(t, significand(1)))
	}
	half, all := significand(halfBits), significand(1<<halfBits-1)
	low := ten(x.low)
	high := term.Add(ten(x.high), term.Lshr(low, half))
	return term.Lshr(high, half), fraction{term.BvAnd(high, all), term.BvAnd(low, all)}
}

// roundsUp is when x is over a half, or just a half after an odd digit.
func (x fraction) roundsUp(isOdd *term.Term) *term.Term {
	half := significand(1 << (halfBits - 1))
	isHalf := term.And(term.Eq(x.high, half), term.Eq(x.low, significand(0)))
	return term.And(term.Uge(x.high, half), term.Or(term.Not(isHalf), isOdd))
}
