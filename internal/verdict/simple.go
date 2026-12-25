package verdict

import (
	"reflect"
	"slices"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// simplicity collects what would make inputs simple to read.
type simplicity struct {
	lengths [][]*term.Term // to keep short, by how many others each is inside
	sizes   []*term.Term   // to keep small: how far each number is from a plain one
	digits  []*term.Term   // to be mostly 0 at the end: the fractions of floats
	flags   []*term.Term   // to be false: bools, nils and minus signs
	spots   []*term.Term   // to be 0: which part of something else a pointer points at
}

// preferences lists what would make prop's inputs simple to read, most
// important first: short slices and strings, then small numbers. Outer slices
// come before what is in them, as two long elements are easier to read than
// three short ones. Earlier rows of tables come before later ones.
func preferences(prop reflect.Value, tr *symex.Translation) []*term.Term {
	var s simplicity
	for i, p := range tr.Params {
		s.add(prop.Type().In(i), p, 0, false)
	}
	for _, r := range tr.Rows {
		s.sizes = append(s.sizes, r.Index)
	}
	var prefer []*term.Term
	if len(tr.Elsewhere) > 0 {
		prefer = append(prefer, term.Not(anyOf(tr.Elsewhere))) // inputs that a test can make
	}
	for _, lengths := range s.lengths {
		prefer = append(prefer, clearBits(lengths)...)
	}
	prefer = append(prefer, clearBits(s.sizes)...)
	lastFirst := clearBits(s.digits)
	slices.Reverse(lastFirst)
	prefer = append(prefer, lastFirst...)
	for _, f := range s.flags {
		prefer = append(prefer, term.Not(f))
	}
	return append(prefer, clearBits(s.spots)...)
}

// add adds a value of type typ, which is inside depth others that have a length,
// and may be a field of a struct.
func (s *simplicity) add(typ reflect.Type, in symex.Input, depth int, isField bool) {
	if in.Len != nil {
		s.addLength(in.Len, depth)
		depth++
	}
	if in.IsNil != nil {
		s.addNil(typ, in.IsNil, isField)
	}
	if in.Unseen {
		return
	}
	if isMadeWhole(typ) {
		s.addWhole(typ, in)
		return
	}
	switch typ.Kind() {
	case reflect.Struct:
		for i, p := range in.Parts {
			s.add(typ.Field(i).Type, p, depth, true)
		}
	case reflect.Pointer:
		s.addSame(in)
		if in.Inside != nil {
			s.spots = append(s.spots, in.Inside.Spot)
		}
		for _, p := range in.Parts { // none if it is too far to cover
			s.add(typ.Elem(), p, depth, false)
		}
	case reflect.Interface: // an error
		s.add(reflect.TypeFor[string](), in.Parts[0], depth, false)
	case reflect.Array, reflect.Slice:
		for _, p := range in.Parts {
			s.add(typ.Elem(), p, depth, false)
		}
	case reflect.Map:
		for i := range in.Parts {
			s.add(typ.Key(), in.Keys[i], depth, false)
			s.add(typ.Elem(), in.Parts[i], depth, false)
		}
	default:
		s.addScalar(typ, in)
	}
}

// addLength adds the length of a value that is inside depth others.
func (s *simplicity) addLength(length *term.Term, depth int) {
	for len(s.lengths) <= depth {
		s.lengths = append(s.lengths, nil)
	}
	s.lengths[depth] = append(s.lengths[depth], length)
}

// addNil adds whether a value of type typ is nil. An empty slice or map is
// plainer than a nil one, except in a field, which needn't be shown if it is nil.
// So is an interface or function.
func (s *simplicity) addNil(typ reflect.Type, isNil *term.Term, isField bool) {
	switch typ.Kind() {
	case reflect.Slice, reflect.Map, reflect.Func:
	case reflect.Interface:
		isField = isField && typ != errorType
	case reflect.Pointer:
		isField = isZonePointer(typ)
	default:
		isField = false
	}
	if isField {
		isNil = term.Not(isNil)
	}
	s.flags = append(s.flags, isNil)
}

// addScalar is add for strings, bools, integers and floats.
func (s *simplicity) addScalar(typ reflect.Type, in symex.Input) {
	switch typ.Kind() {
	case reflect.String:
		for _, p := range in.Parts {
			s.sizes = append(s.sizes, plainness(p.Var))
		}
	case reflect.Bool:
		s.flags = append(s.flags, in.Var)
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		// Flipping the bits of a negative number counts up from zero as it
		// goes down from -1.
		width := in.Var.Sort().Width()
		negative := term.Ashr(in.Var, term.Int(width, int64(width-1)))
		s.sizes = append(s.sizes, term.BvXor(in.Var, negative))
		s.flags = append(s.flags, term.Slt(in.Var, term.Int(width, 0)))
	case reflect.Float32:
		s.addFloat(in.Var, 23)
	case reflect.Float64:
		s.addFloat(in.Var, 52)
	default:
		s.sizes = append(s.sizes, in.Var)
	}
}

// plainness is smaller the plainer a byte of text is to read: "a" is the
// plainest, then "b" and so on to "z", then the capital letters, and then the
// rest. It is made of few gates, as there can be thousands of bytes.
func plainness(char *term.Term) *term.Term {
	num := func(v uint64) *term.Term { return term.Const(char.Sort(), v) }
	letter := term.BvXor(char, num('`'))                      // or one of a few signs
	beforeA := term.Eq(term.BvAnd(char, num(0x5f)), num('@')) // "@" and "`" come just before "A" and "a"
	return term.Ite(term.Eq(term.BvAnd(char, num(0xc0)), num('@')),
		term.Ite(beforeA, term.BvOr(letter, num(0x3f)), letter),
		term.BvXor(char, num('a')))
}

// addFloat adds a float with the given number of bits after the leading 1. The
// plainest are 0, then 1, then others by how far their exponent is from 1's.
func (s *simplicity) addFloat(bits *term.Term, fraction int) {
	width := bits.Sort().Width()
	num := func(v uint64) *term.Term { return term.Const(bits.Sort(), v) }
	infinite := uint64(1)<<(width-1-fraction) - 1
	exponent := term.BvAnd(term.Lshr(bits, num(uint64(fraction))), num(infinite))
	above := term.Sub(exponent, num(infinite/2))
	distance := term.Ite(term.Slt(above, num(0)),
		term.Neg(term.Add(above, above)),
		term.Add(term.Add(above, above), num(1)))
	isZero := term.Eq(term.Shl(bits, num(1)), num(0))
	s.sizes = append(s.sizes, term.Ite(isZero, num(0), distance))
	s.digits = append(s.digits, term.BvAnd(bits, num(1<<fraction-1)))
	s.flags = append(s.flags, term.Slt(bits, num(0)))
}

// clearBits asks for each bit of nums to be 0. It takes the highest bit of
// them all first, so that no number is kept small by making another huge.
func clearBits(nums []*term.Term) []*term.Term {
	var prefer []*term.Term
	for bit := term.MaxWidth - 1; bit >= 0; bit-- {
		for _, n := range nums {
			if bit < n.Sort().Width() {
				only := term.BvAnd(n, term.Const(n.Sort(), 1<<bit))
				prefer = append(prefer, term.Eq(only, term.Const(n.Sort(), 0)))
			}
		}
	}
	return prefer
}
