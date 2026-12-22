package symex

import (
	"math"

	"github.com/lordtatty/proofs/internal/term"
)

// span is a range of numbers, both ends included, that a term's value lies in
// for every input a proof has to cover. The value is read as signed.
type span struct{ low, high int64 }

func widest(width int) span {
	return span{low: math.MinInt64 >> (64 - width), high: math.MaxInt64 >> (64 - width)}
}

func (s span) within(outer span) bool { return outer.low <= s.low && s.high <= outer.high }

func around(a, b span) span { return span{low: min(a.low, b.low), high: max(a.high, b.high)} }

// spans finds a span for each term. It looks only at the shape of a term, so
// the span can be wider than need be.
type spans struct {
	numbers map[*term.Term]span
	bools   map[*term.Term]truth
}

// truth is what is known about a condition.
type truth struct{ canBeTrue, canBeFalse bool }

func newSpans() *spans {
	return &spans{numbers: map[*term.Term]span{}, bools: map[*term.Term]truth{}}
}

func (s *spans) of(t *term.Term) span {
	known, ok := s.numbers[t]
	if !ok {
		known = s.worked(t)
		if all := widest(t.Sort().Width()); !known.within(all) { // it may wrap around
			known = all
		}
		s.numbers[t] = known
	}
	return known
}

func (s *spans) worked(t *term.Term) span {
	all, args := widest(t.Sort().Width()), t.Args()
	switch t.Kind() {
	case term.KindConst:
		v := term.Signed(t.Value(), t.Sort().Width())
		return span{v, v}
	case term.KindIte:
		return around(s.of(args[1]), s.of(args[2]))
	case term.KindAdd:
		a, b := s.of(args[0]), s.of(args[1])
		return sum(a, b, all)
	case term.KindSub:
		a, b := s.of(args[0]), s.of(args[1])
		if b.low == math.MinInt64 {
			return all
		}
		return sum(a, span{low: -b.high, high: -b.low}, all)
	case term.KindSignExt:
		return s.of(args[0])
	case term.KindZeroExt:
		if a := s.of(args[0]); a.low >= 0 {
			return a
		}
		return span{low: 0, high: int64(1)<<args[0].Sort().Width() - 1}
	case term.KindTrunc:
		return s.of(args[0])
	case term.KindBvAnd:
		for _, a := range args {
			if a := s.of(a); a.low >= 0 {
				return span{low: 0, high: a.high}
			}
		}
	}
	return all
}

// sum returns the span of a+b, or all if that may be too big for 64 bits.
func sum(a, b, all span) span {
	low, high := a.low+b.low, a.high+b.high
	if (a.low < 0) == (b.low < 0) && (low < 0) != (a.low < 0) || (a.high < 0) == (b.high < 0) && (high < 0) != (a.high < 0) {
		return all
	}
	return span{low: low, high: high}
}

func (s *spans) truthOf(t *term.Term) truth {
	known, ok := s.bools[t]
	if !ok {
		known = s.decided(t)
		s.bools[t] = known
	}
	return known
}

func (s *spans) decided(t *term.Term) truth {
	args := t.Args()
	switch t.Kind() {
	case term.KindConst:
		return truth{canBeTrue: t.IsTrue(), canBeFalse: t.IsFalse()}
	case term.KindNot:
		a := s.truthOf(args[0])
		return truth{canBeTrue: a.canBeFalse, canBeFalse: a.canBeTrue}
	case term.KindAnd:
		a, b := s.truthOf(args[0]), s.truthOf(args[1])
		return truth{canBeTrue: a.canBeTrue && b.canBeTrue, canBeFalse: a.canBeFalse || b.canBeFalse}
	case term.KindOr:
		a, b := s.truthOf(args[0]), s.truthOf(args[1])
		return truth{canBeTrue: a.canBeTrue || b.canBeTrue, canBeFalse: a.canBeFalse && b.canBeFalse}
	}
	return s.compared(t)
}

// compared is decided for a comparison of integers; for any other term,
// it may be true or false.
func (s *spans) compared(t *term.Term) truth {
	args := t.Args()
	switch t.Kind() {
	case term.KindSlt:
		return less(s.of(args[0]), s.of(args[1]))
	case term.KindUlt:
		if a, b := s.of(args[0]), s.of(args[1]); a.low >= 0 && b.low >= 0 {
			return less(a, b)
		}
	case term.KindEq:
		if args[0].Sort().IsBool() {
			break
		}
		a, b := s.of(args[0]), s.of(args[1])
		return truth{canBeTrue: a.low <= b.high && b.low <= a.high, canBeFalse: a != b || a.low != a.high}
	}
	return truth{canBeTrue: true, canBeFalse: true}
}

func less(a, b span) truth { return truth{canBeTrue: a.low < b.high, canBeFalse: a.high >= b.low} }
