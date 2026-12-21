package symex

import (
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

	var bytes, there [4]*term.Term
	for i := range bytes {
		k := term.Add(pos, term.Int(64, int64(i)))
		there[i] = term.Ult(k, s.len)
		ex.reachesInto(n, s, there[i], term.Add(k, term.Int(64, 1)), in.Pos())
		bytes[i] = ex.loaded(n, n.mem.slot(s, k), byteType, in.Pos()).(*term.Term)
	}
	r, size := decodedRune(bytes, there)
	// Each step takes at least a byte, so there are no more steps than
	// bytes. Saying so lets the loop end after a known number of rounds.
	most := len(ex.elements(n, s, byteType, in.Pos()))
	more := term.And(there[0], term.Ult(steps, term.Int(64, int64(most))))
	n.mem[it.at] = &compositeVal{parts: []value{
		term.Ite(more, term.Add(pos, size), pos),
		term.Add(steps, term.Int(64, 1)),
	}}
	return &compositeVal{parts: []value{more, pos, r}}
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
