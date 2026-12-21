package verdict

import (
	"reflect"

	"github.com/lordtatty/go-proof/internal/symex"
	"github.com/lordtatty/go-proof/internal/term"
)

// simplicity collects what would make inputs simple to read.
type simplicity struct {
	lengths []*term.Term // to keep short
	sizes   []*term.Term // to keep small: how far each number is from a plain one
	flags   []*term.Term // to be false: bools, nils and minus signs
}

// preferences lists what would make prop's inputs simple to read, most
// important first: short slices and strings, then small numbers.
func preferences(prop reflect.Value, params []symex.Input) []*term.Term {
	var s simplicity
	for i, p := range params {
		s.add(prop.Type().In(i), p)
	}
	prefer := append(clearBits(s.lengths), clearBits(s.sizes)...)
	for _, f := range s.flags {
		prefer = append(prefer, term.Not(f))
	}
	return prefer
}

func (s *simplicity) add(typ reflect.Type, in symex.Input) {
	if in.Len != nil {
		s.lengths = append(s.lengths, in.Len)
	}
	if in.IsNil != nil {
		s.flags = append(s.flags, in.IsNil)
	}
	switch typ.Kind() {
	case reflect.Struct:
		for i, p := range in.Parts {
			s.add(typ.Field(i).Type, p)
		}
	case reflect.Array, reflect.Slice:
		for _, p := range in.Parts {
			s.add(typ.Elem(), p)
		}
	case reflect.Map:
		for i := range in.Parts {
			s.add(typ.Key(), in.Keys[i])
			s.add(typ.Elem(), in.Parts[i])
		}
	case reflect.String:
		for _, p := range in.Parts {
			s.sizes = append(s.sizes, term.BvXor(p.Var, term.Const(p.Var.Sort(), 'a')))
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
	default:
		s.sizes = append(s.sizes, in.Var)
	}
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
