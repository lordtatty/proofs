package symex

import (
	"go/token"
	"strconv"

	"github.com/lordtatty/proofs/internal/term"
)

// firstUnsure is from where quoted doesn't work out which characters can be printed.
// Those before it cover English and most of Europe, and take a few comparisons.
const firstUnsure = 0x370

// quoted is s as strconv.Quote writes it: between double quotes, with an escape
// for each character that can't be printed.
func (ex *exec) quoted(n *node, s *sliceVal, pos token.Pos) *sliceVal {
	from := ex.elements(n, s, byteType, pos)
	text := zeroArray(ex.fn, byteType, 4*len(from)+2, pos).parts // no byte takes more than \xff
	quote := term.Int(8, '"')
	text[0] = quote
	size := term.Int(64, 1)
	starts := make([]*term.Term, len(from)+4) // by index, whether a character starts there
	for i := range starts {
		starts[i] = term.False()
	}
	starts[0] = term.True()
	for i, b := range from {
		exists, r, width := ex.runeAt(n, s, term.Int(64, int64(i)), pos)
		exists = term.And(starts[i], exists)
		for w := 1; w <= 4; w++ {
			starts[i+w] = term.Or(starts[i+w], term.And(exists, term.Eq(width, term.Int(64, int64(w)))))
		}
		isValid := term.Not(term.And(term.Eq(r, term.Int(32, 0xFFFD)), term.Eq(width, term.Int(64, 1))))
		mayPrint := ex.isPrintable(n.when(exists), r, pos)
		piece, needs := quotedRune(b.(*term.Term), r, width, isValid, mayPrint)
		writeAt(text, piece, size, exists, i+1, 4*i+1)
		size = term.Ite(exists, term.Add(size, needs), size)
	}
	writeAt(text, []value{quote}, size, term.True(), 1, 4*len(from)+1)
	return newString(text, term.Add(size, term.Int(64, 1)))
}

// writeAt writes piece into text from at on, where cond holds. at is between least and
// most. What it writes past the end of piece's own text is overwritten or left out later.
func writeAt(text, piece []value, at, cond *term.Term, least, most int) {
	for k := least; k < len(text); k++ {
		for j := max(0, k-most); j <= min(k-least, len(piece)-1); j++ {
			here := term.Eq(term.Add(at, term.Int(64, int64(j))), term.Int(64, int64(k)))
			text[k] = ite(term.And(cond, here), piece[j], text[k])
		}
	}
}

// isPrintable is strconv.IsPrint(r). Past firstUnsure it may be either.
func (ex *exec) isPrintable(n *node, r *term.Term, pos token.Pos) *term.Term {
	result := term.False()
	for first := rune(0); first < firstUnsure; first++ {
		last := first
		for strconv.IsPrint(last) && last < firstUnsure {
			last++
		}
		if last > first {
			result = term.Or(result, term.And(term.Uge(r, term.Int(32, int64(first))), term.Ult(r, term.Int(32, int64(last)))))
			first = last
		}
	}
	isUnsure := term.Uge(r, term.Int(32, firstUnsure))
	if isUnsure.IsFalse() {
		return result
	}
	which := ex.t.dates.exact.of(r)
	if ex.t.printable[which] == nil {
		ex.t.printable[which] = ex.t.unknown("printable") // the same each time that it is asked
	}
	ex.out.guesses = append(ex.out.guesses, Site{
		When:   term.And(n.reach, isUnsure),
		Pos:    position(ex.fn, pos),
		Reason: "the result depends on whether a character past U+036F can be printed, which proofs don't work out",
		Remedy: "limit the text to other characters with prove.Given",
	})
	return term.Ite(isUnsure, ex.t.printable[which], result)
}

// quotedRune returns what strconv.Quote writes for r, which takes up width bytes from b
// on, and its size. If r isn't valid it is only the byte b. The rest of what it
// returns is meaningless.
func quotedRune(b, r, width, isValid, isPrintable *term.Term) (piece []value, size *term.Term) {
	piece, size = escapedRune('U', r, 8), term.Int(64, 10)
	choose := func(when *term.Term, instead []value, needs *term.Term) {
		for i, v := range instead {
			piece[i] = ite(when, v, piece[i])
		}
		size = term.Ite(when, needs, size)
	}
	choose(term.Ult(r, term.Int(32, 0x10000)), escapedRune('u', r, 4), term.Int(64, 6))
	choose(term.Ult(r, term.Int(32, 0x80)), escapedRune('x', r, 2), term.Int(64, 4))
	encoded, _ := encodedRune(term.ZeroExt(r, 64))
	choose(isPrintable, encoded[:], width)
	escapes := "\aa\bb\ff\nn\rr\tt\vv\"\"\\\\" // each character, then its letter
	for i := 0; i < len(escapes); i += 2 {
		choose(term.Eq(r, term.Int(32, int64(escapes[i]))), []value{term.Int(8, '\\'), term.Int(8, int64(escapes[i+1]))}, term.Int(64, 2))
	}
	choose(term.Not(isValid), escapedRune('x', term.ZeroExt(b, 32), 2), term.Int(64, 4))
	return piece, size
}

// escapedRune is a backslash, letter and then r in base 16, in so many digits.
func escapedRune(letter int64, r *term.Term, digits int) []value {
	text := []value{term.Int(8, '\\'), term.Int(8, letter)}
	for i := digits - 1; i >= 0; i-- {
		digit := term.BvAnd(term.Lshr(r, term.Int(32, int64(4*i))), term.Int(32, 15))
		text = append(text, hexDigit(term.Trunc(digit, 8), false))
	}
	return text
}
