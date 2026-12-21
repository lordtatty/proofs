package symex

import (
	"go/token"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/provably/internal/term"
)

// iterator is where a range loop over a string has got to.
type iterator struct {
	str *sliceVal
	at  *object // holds the index of the next byte, and how many steps led there
}

func (ex *exec) rangeOver(n *node, in *ssa.Range) value {
	if !isString(in.X.Type()) {
		return ex.rangeOverMap(n, in)
	}
	at := &object{name: "range"}
	n.mem[at] = &compositeVal{parts: []value{term.Int(64, 0), term.Int(64, 0)}}
	return &iterator{str: ex.value(n, in.X).(*sliceVal), at: at}
}

// next handles one step of a range loop: whether there is another rune, its
// index, and the rune.
func (ex *exec) next(n *node, in *ssa.Next) value {
	if it, ok := ex.value(n, in.Iter).(*mapIterator); ok {
		return ex.nextEntry(n, in, it)
	}
	it := ex.value(n, in.Iter).(*iterator)
	at := n.mem[it.at].(*compositeVal).parts
	s, pos, steps := it.str, at[0].(*term.Term), at[1].(*term.Term)

	more, r, size := ex.runeAt(n, s, pos, in.Pos())
	// Each step takes at least a byte, so there are no more steps than
	// bytes. Saying so lets the loop end after a known number of rounds.
	most := len(ex.elements(n, s, byteType, in.Pos()))
	more = term.And(more, term.Ult(steps, term.Int(64, int64(most))))
	n.mem[it.at] = &compositeVal{parts: []value{
		term.Ite(more, term.Add(pos, size), pos),
		term.Add(steps, term.Int(64, 1)),
	}}
	return &compositeVal{parts: []value{more, pos, r}}
}

// runeAt returns whether s has a byte at i, and the rune that starts there with
// its size in bytes.
func (ex *exec) runeAt(n *node, s *sliceVal, i *term.Term, pos token.Pos) (exists, r, size *term.Term) {
	var bytes, there [4]*term.Term
	for j := range bytes {
		k := term.Add(i, term.Int(64, int64(j)))
		there[j] = term.Ult(k, s.len)
		ex.reachesInto(n, s, there[j], term.Add(k, term.Int(64, 1)), pos)
		bytes[j] = ex.loaded(n, n.mem.slot(s, k), byteType, pos).(*term.Term)
	}
	r, size = decodedRune(bytes, there)
	return there[0], r, size
}

// runesOf is []rune(s).
func (ex *exec) runesOf(n *node, s *sliceVal, pos token.Pos) *sliceVal {
	at, count := term.Int(64, 0), term.Int(64, 0)
	runes := &compositeVal{}
	for range ex.elements(n, s, byteType, pos) { // each rune takes at least a byte
		exists, r, size := ex.runeAt(n, s, at, pos)
		runes.parts = append(runes.parts, r)
		at = term.Ite(exists, term.Add(at, size), at)
		count = term.Ite(exists, term.Add(count, term.Int(64, 1)), count)
	}
	array := &object{name: "runes", grows: true}
	n.mem[array] = runes
	return &sliceVal{array: pointerTo(array), off: term.Int(64, 0), len: count, cap: count, capIsMin: term.True()}
}

// encodedText returns the string of the first count of runes, which are integers
// of any type.
func (ex *exec) encodedText(runes []value, count *term.Term, signed bool, pos token.Pos) *sliceVal {
	text, size := zeroArray(ex.fn, byteType, 4*len(runes), pos).parts, term.Int(64, 0)
	for i, r := range runes {
		exists := term.Slt(term.Int(64, int64(i)), count)
		bytes, needs := encodedRune(term.Resize(r.(*term.Term), 64, signed))
		for k := i; k < len(text); k++ {
			for j := max(0, k-4*i); j < 4; j++ {
				here := term.Eq(term.Add(size, term.Int(64, int64(j))), term.Int(64, int64(k)))
				text[k] = ite(term.And(exists, here), bytes[j], text[k])
			}
		}
		size = term.Ite(exists, term.Add(size, needs), size)
	}
	return newString(text, size)
}

// encodedRune returns r as UTF-8, and its size in bytes. As in Go, a number
// that is no valid rune counts as U+FFFD.
func encodedRune(r *term.Term) (b [4]value, size *term.Term) {
	below := func(limit int64) *term.Term { return term.Ult(r, term.Int(64, limit)) }
	r = term.Ite(term.And(below(0x110000), term.Or(below(0xD800), term.Not(below(0xE000)))), r, term.Int(64, 0xFFFD))
	// bits is count bits of r from the one at down, after the given marker.
	bits := func(marker int64, down, count int) *term.Term {
		low := term.BvAnd(term.Lshr(r, term.Int(64, int64(down))), term.Int(64, 1<<count-1))
		return term.Trunc(term.BvOr(term.Int(64, marker), low), 8)
	}
	one, two, three := below(0x80), below(0x800), below(0x10000)
	next := func(down int) *term.Term { return bits(0x80, down, 6) }
	b[0] = term.Ite(one, bits(0, 0, 7), term.Ite(two, bits(0xC0, 6, 5), term.Ite(three, bits(0xE0, 12, 4), bits(0xF0, 18, 3))))
	b[1] = term.Ite(two, next(0), term.Ite(three, next(6), next(12)))
	b[2] = term.Ite(three, next(0), next(6))
	b[3] = next(0)
	size = term.Ite(one, term.Int(64, 1), term.Ite(two, term.Int(64, 2), term.Ite(three, term.Int(64, 3), term.Int(64, 4))))
	return b, size
}

// decodedRune returns the rune that b starts with, as UTF-8, and its size in
// bytes. there says which of b are in the string. As in Go, a byte that
// starts no valid rune counts as U+FFFD, of size 1.
func decodedRune(b, there [4]*term.Term) (r, size *term.Term) {
	between := func(x *term.Term, low, high uint64) *term.Term {
		return term.And(term.Uge(x, term.Const(x.Sort(), low)), term.Ule(x, term.Const(x.Sort(), high)))
	}
	// bits is the low count bits of x, moved up to make room for later bytes.
	bits := func(x *term.Term, count, up int) *term.Term {
		low := term.BvAnd(x, term.Const(x.Sort(), 1<<count-1))
		return term.Shl(term.ZeroExt(low, 32), term.Int(32, int64(up)))
	}
	follows := func(i int) *term.Term { return term.And(there[i], between(b[i], 0x80, 0xBF)) }

	two := term.And(between(b[0], 0xC2, 0xDF), follows(1))
	// The second byte's range is narrower after some first bytes, which
	// rules out overlong encodings, surrogates and runes past U+10FFFF.
	after := func(first, low, high uint64) *term.Term {
		return term.Implies(term.Eq(b[0], term.Const(b[0].Sort(), first)), between(b[1], low, high))
	}
	three := all(between(b[0], 0xE0, 0xEF), follows(1), after(0xE0, 0xA0, 0xBF), after(0xED, 0x80, 0x9F), follows(2))
	four := all(between(b[0], 0xF0, 0xF4), follows(1), after(0xF0, 0x90, 0xBF), after(0xF4, 0x80, 0x8F), follows(2), follows(3))

	r, size = term.Int(32, 0xFFFD), term.Int(64, 1)
	choose := func(when, rune *term.Term, bytes int64) {
		r, size = term.Ite(when, rune, r), term.Ite(when, term.Int(64, bytes), size)
	}
	choose(between(b[0], 0, 0x7F), bits(b[0], 7, 0), 1)
	choose(two, term.BvOr(bits(b[0], 5, 6), bits(b[1], 6, 0)), 2)
	choose(three, term.BvOr(bits(b[0], 4, 12), term.BvOr(bits(b[1], 6, 6), bits(b[2], 6, 0))), 3)
	choose(four, term.BvOr(term.BvOr(bits(b[0], 3, 18), bits(b[1], 6, 12)), term.BvOr(bits(b[2], 6, 6), bits(b[3], 6, 0))), 4)
	return r, size
}
