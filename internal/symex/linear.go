package symex

import (
	"maps"
	"slices"

	"github.com/lordtatty/proofs/internal/term"
)

// linear is a sum of 64-bit terms, each times a number, that wraps on overflow.
// Written this way, two sums that differ by a constant are seen to.
type linear struct {
	fixed uint64
	times map[int]uint64 // how many times each term is in it, by its number in sums; never 0
}

// sums turns terms into linear and back.
type sums struct {
	al    *alike
	terms map[int]*term.Term // one with each number
}

func newSums(giveUpIfLate func()) *sums {
	return &sums{al: newAlike(term.True(), giveUpIfLate), terms: map[int]*term.Term{}}
}

func fixedSum(v int64) linear { return linear{fixed: uint64(v), times: map[int]uint64{}} }

// plus returns a + k*b.
func (a linear) plus(k uint64, b linear) linear {
	sum := linear{fixed: a.fixed + k*b.fixed, times: maps.Clone(a.times)}
	for id, n := range b.times {
		if sum.times[id] += k * n; sum.times[id] == 0 {
			delete(sum.times, id)
		}
	}
	return sum
}

func (a linear) minus(b linear) linear { return a.plus(^uint64(0), b) }

func (a linear) equals(b linear) bool { return a.fixed == b.fixed && maps.Equal(a.times, b.times) }

// of returns t as a sum.
func (s *sums) of(t *term.Term) linear {
	args := t.Args()
	switch t.Kind() {
	case term.KindConst:
		return fixedSum(int64(t.Value()))
	case term.KindAdd:
		return s.of(args[0]).plus(1, s.of(args[1]))
	case term.KindSub:
		return s.of(args[0]).minus(s.of(args[1]))
	case term.KindNeg:
		return fixedSum(0).minus(s.of(args[0]))
	case term.KindMul:
		for i, by := range args {
			if by.Kind() == term.KindConst {
				return fixedSum(0).plus(by.Value(), s.of(args[1-i]))
			}
		}
	}
	id := s.al.of(t)
	if s.terms[id] == nil {
		s.terms[id] = t
	}
	return linear{times: map[int]uint64{id: 1}}
}

// term returns a as a term.
func (s *sums) term(a linear) *term.Term {
	sum := term.Const(term.BV(64), a.fixed)
	for _, id := range slices.Sorted(maps.Keys(a.times)) {
		part, n := s.terms[id], a.times[id]
		if n == ^uint64(0) {
			sum = term.Sub(sum, part)
			continue
		}
		if n != 1 {
			part = term.Mul(part, term.Const(term.BV(64), n))
		}
		if sum.Kind() == term.KindConst && sum.Value() == 0 {
			sum = part
			continue
		}
		sum = term.Add(sum, part)
	}
	return sum
}

// dividedBy returns a as k*whole + rest, where rest has only the terms that
// aren't in a a multiple of k times, and a constant from 0 to k-1.
func (a linear) dividedBy(k uint64) (whole, rest linear) {
	whole, rest = fixedSum(0), fixedSum(0)
	whole.fixed, rest.fixed = a.fixed/k, a.fixed%k
	if n := int64(a.fixed); -1<<62 < n && n < 0 { // more likely to be below 0 than that large
		whole.fixed, rest.fixed = uint64(floorDiv(n, int64(k))), uint64(floorMod(n, int64(k)))
	}
	for id, n := range a.times {
		if int64(n)%int64(k) == 0 {
			whole.times[id] = uint64(int64(n) / int64(k))
		} else {
			rest.times[id] = n
		}
	}
	return whole, rest
}

func floorMod(a, k int64) int64 { return ((a % k) + k) % k }

func floorDiv(a, k int64) int64 { return (a - floorMod(a, k)) / k }
