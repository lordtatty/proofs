package symex

import (
	"go/token"
	"slices"
	"sync"
	"unicode"

	"github.com/lordtatty/proofs/internal/term"
)

// Text is modelled here one byte at a time from the end back to the start, so
// that no formula has to work out where in the text it is.

// foldCall models functions of packages strings and unicode that change case,
// ignore it or trim spaces. Go's own go through tables that are slow to follow.
func (ex *exec) foldCall(c modelledCall) (value, bool) {
	text := func(i int) runeText { return ex.runesIn(c.n, c.args[i].(*sliceVal), c.pos()) }
	switch c.name {
	case "strings.ToLower":
		return text(0).mapped(toLower()), true
	case "strings.ToUpper":
		return text(0).mapped(toUpper()), true
	case "strings.EqualFold", "bytes.EqualFold":
		ex.t.compares(c.args[0].(*sliceVal), c.args[1].(*sliceVal))
		return equalFold(text(0), text(1)), true
	case "strings.TrimSpace":
		return text(0).trimmed(), true
	case "unicode.ToLower":
		return toLower().of(c.args[0].(*term.Term)), true
	case "unicode.ToUpper":
		return toUpper().of(c.args[0].(*term.Term)), true
	}
	return nil, false
}

// runeText is a string or slice of bytes, and the runes in it.
type runeText struct {
	bytes []*term.Term
	len   *term.Term
	at    []runeAt // the rune that starts at each byte, if one does
}

type runeAt struct {
	starts *term.Term
	r      *term.Term
	size   [5]*term.Term // whether r takes each number of bytes
}

func (ex *exec) runesIn(n *node, s *sliceVal, pos token.Pos) runeText {
	t := runeText{len: s.len}
	for _, b := range ex.elements(n, s, byteType, pos) {
		t.bytes = append(t.bytes, b.(*term.Term))
	}
	for i := range t.bytes {
		var bytes, there [4]*term.Term
		for j := range bytes {
			bytes[j], there[j] = term.Const(term.BV(8), 0), term.False()
			if i+j < len(t.bytes) {
				bytes[j], there[j] = t.bytes[i+j], t.reaches(i+j+1)
			}
		}
		r, size := decodedRune(bytes, there)
		at := runeAt{r: r, starts: term.Const(term.Bool, boolBit(i == 0))}
		for w := 1; w <= 4; w++ {
			at.size[w] = term.Eq(size, term.Int(64, int64(w)))
			if i >= w {
				before := t.at[i-w]
				at.starts = term.Or(at.starts, term.And(before.starts, before.size[w]))
			}
		}
		at.starts = term.And(at.starts, there[0])
		t.at = append(t.at, at)
	}
	return t
}

// reaches is whether t has at least n bytes.
func (t runeText) reaches(n int) *term.Term { return term.Sge(t.len, term.Int(64, int64(n))) }

// piece is a text of no more than len(bytes) bytes.
type piece struct {
	bytes []*term.Term
	len   *term.Term
}

func emptyPiece() piece { return piece{len: term.Int(64, 0)} }

func (p piece) value() *sliceVal {
	var bytes []value
	for _, b := range p.bytes {
		bytes = append(bytes, b)
	}
	return newString(bytes, p.len)
}

// after returns the first w of start, then p.
func (p piece) after(start [4]value, w int) piece {
	var bytes []*term.Term
	for _, b := range start[:w] {
		bytes = append(bytes, b.(*term.Term))
	}
	return piece{bytes: append(bytes, p.bytes...), len: term.Add(p.len, term.Int(64, int64(w)))}
}

// itePiece is "if cond then a else b".
func itePiece(cond *term.Term, a, b piece) piece {
	if cond.IsFalse() {
		return b
	}
	p := piece{len: term.Ite(cond, a.len, b.len)}
	for i := range max(len(a.bytes), len(b.bytes)) {
		switch {
		case i >= len(a.bytes):
			p.bytes = append(p.bytes, b.bytes[i])
		case i >= len(b.bytes):
			p.bytes = append(p.bytes, a.bytes[i])
		default:
			p.bytes = append(p.bytes, term.Ite(cond, a.bytes[i], b.bytes[i]))
		}
	}
	return p
}

// mapped returns t with m applied to each rune, and U+FFFD in place of each
// byte that starts none.
func (t runeText) mapped(m *runeMap) *sliceVal {
	rest := emptyPiece()
	for _, at := range slices.Backward(t.at) {
		bytes, size := encodedRune(term.ZeroExt(m.of(at.r), 64))
		with := rest.after(bytes, 4)
		for w := 3; w >= 1; w-- {
			with = itePiece(term.Eq(size, term.Int(64, int64(w))), rest.after(bytes, w), with)
		}
		rest = itePiece(at.starts, with, rest)
	}
	return rest.value()
}

// trimmed returns t without the spaces at either end.
func (t runeText) trimmed() *sliceVal {
	// ends is where t ends without the spaces before byte i, if it has i.
	ends := []*term.Term{term.Int(64, 0)}
	for i := 1; i <= len(t.bytes); i++ {
		end := term.Int(64, int64(i))
		for w := 1; w <= min(3, i); w++ {
			end = term.Ite(t.spaceAt(i-w, w), ends[i-w], end)
		}
		ends = append(ends, end)
	}
	end := ends[len(t.bytes)]
	for i := range slices.Backward(t.bytes) {
		end = term.Ite(term.Eq(t.len, term.Int(64, int64(i))), ends[i], end)
	}
	// from is t from byte i on, without the spaces there.
	from := make([]piece, len(t.bytes)+1)
	from[len(t.bytes)] = emptyPiece()
	for i := range slices.Backward(t.bytes) {
		here := term.Int(64, int64(i))
		from[i] = piece{bytes: t.bytes[i:], len: term.Ite(term.Slt(here, end), term.Sub(end, here), term.Int(64, 0))}
		for w := 1; w <= min(3, len(t.bytes)-i); w++ {
			from[i] = itePiece(term.And(t.reaches(i+w), t.spaceAt(i, w)), from[i+w], from[i])
		}
	}
	return from[0].value()
}

// spaceAt is whether a space that takes w bytes is at byte i, for w up to 3.
func (t runeText) spaceAt(i, w int) *term.Term {
	is := term.False()
	for _, space := range spaces() {
		if len(space) != w {
			continue
		}
		same := term.True()
		for j, b := range []byte(space) {
			same = term.And(same, term.Eq(t.bytes[i+j], term.Const(term.BV(8), uint64(b))))
		}
		is = term.Or(is, same)
	}
	return is
}

// spaces is every space that strings.TrimSpace trims.
var spaces = sync.OnceValue(func() []string {
	var all []string
	for r := range rune(unicode.MaxRune + 1) {
		if unicode.IsSpace(r) {
			all = append(all, string(r))
		}
	}
	return all
})

// equalFold is strings.EqualFold(a, b).
func equalFold(a, b runeText) *term.Term {
	as, bs := a.folded(), b.folded()
	// same[i][j] is whether a from byte i on equals b from byte j on.
	same := make([][]*term.Term, len(as)+1)
	for i := len(as); i >= 0; i-- {
		same[i] = make([]*term.Term, len(bs)+1)
		for j := len(bs); j >= 0; j-- {
			same[i][j] = term.And(term.Eq(a.len, term.Int(64, int64(i))), term.Eq(b.len, term.Int(64, int64(j))))
			if i == len(as) || j == len(bs) {
				continue
			}
			rest := term.False()
			for v := 1; v <= min(4, len(as)-i); v++ {
				for w := 1; w <= min(4, len(bs)-j); w++ {
					rest = term.Or(rest, all(a.at[i].size[v], b.at[j].size[w], same[i+v][j+w]))
				}
			}
			both := term.And(a.reaches(i+1), b.reaches(j+1))
			same[i][j] = term.Or(same[i][j], all(both, term.Eq(as[i], bs[j]), rest))
		}
	}
	// Saying that a text equals itself saves working it out rune by rune.
	return term.Or(identical(a, b), same[0][0])
}

func identical(a, b runeText) *term.Term {
	same := term.Eq(a.len, b.len)
	for i := range min(len(a.bytes), len(b.bytes)) {
		same = term.And(same, term.Or(term.Not(a.reaches(i+1)), term.Eq(a.bytes[i], b.bytes[i])))
	}
	return term.And(same, term.Sle(a.len, term.Int(64, int64(min(len(a.bytes), len(b.bytes))))))
}

// folded returns the same rune for all that differ only in case.
func (t runeText) folded() []*term.Term {
	var runes []*term.Term
	for _, at := range t.at {
		runes = append(runes, toFolded().of(at.r))
	}
	return runes
}

// runeMap says how much a function adds to each rune, choosing by one bit of the
// rune at a time from the highest down. Runes that it treats alike share a part,
// so it is far quicker to reason about than the ranges that package unicode
// keeps.
type runeMap struct {
	bit       int      // which bit to choose by, from 0
	low, high *runeMap // what to do if the bit is 0 or 1, or nil if there is nothing to choose
	adds      rune     // how much to add then
}

// runeBits is enough bits for any rune.
const runeBits = 21

var (
	toLower  = sync.OnceValue(func() *runeMap { return newRuneMap(unicode.ToLower) })
	toUpper  = sync.OnceValue(func() *runeMap { return newRuneMap(unicode.ToUpper) })
	toFolded = sync.OnceValue(func() *runeMap { return newRuneMap(leastFolded) })
)

// newRuneMap returns what f does to each rune.
func newRuneMap(f func(rune) rune) *runeMap {
	parts := map[runeMap]*runeMap{} // so that equal ones are the same
	the := func(m runeMap) *runeMap {
		if parts[m] == nil {
			parts[m] = &m
		}
		return parts[m]
	}
	// from is what f does to the runes that have the bits of first above the
	// lowest few.
	var from func(first rune, bits int) *runeMap
	from = func(first rune, bits int) *runeMap {
		if bits == 0 {
			return the(runeMap{adds: f(first) - first})
		}
		bit := bits - 1
		low, high := from(first, bit), from(first|1<<bit, bit)
		if low == high {
			return low
		}
		return the(runeMap{bit: bit, low: low, high: high})
	}
	return from(0, runeBits)
}

// leastFolded returns the least of the runes that differ from r only in case.
func leastFolded(r rune) rune {
	least := r
	for other := unicode.SimpleFold(r); other != r; other = unicode.SimpleFold(other) {
		least = min(least, other)
	}
	return least
}

// of is the function that m is of, applied to r.
func (m *runeMap) of(r *term.Term) *term.Term {
	var isZero [runeBits]*term.Term // each bit of r
	for i := range isZero {
		isZero[i] = term.Eq(term.BvAnd(r, term.Int(32, 1<<i)), term.Int(32, 0))
	}
	valid := term.Ult(r, term.Int(32, 1<<runeBits))
	return term.Add(r, term.Ite(valid, m.added(&isZero, map[*runeMap]*term.Term{}), term.Int(32, 0)))
}

// added is how much m adds to a rune with those bits. Parts already worked out
// for it are in done, so that they are the same term.
func (m *runeMap) added(isZero *[runeBits]*term.Term, done map[*runeMap]*term.Term) *term.Term {
	if t := done[m]; t != nil {
		return t
	}
	var t *term.Term
	switch {
	case m.low == nil:
		t = term.Int(32, int64(m.adds))
	case isZero[m.bit].IsTrue():
		t = m.low.added(isZero, done)
	case isZero[m.bit].IsFalse():
		t = m.high.added(isZero, done)
	default:
		t = term.Ite(isZero[m.bit], m.low.added(isZero, done), m.high.added(isZero, done))
	}
	done[m] = t
	return t
}
