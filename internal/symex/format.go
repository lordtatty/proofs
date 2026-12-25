package symex

import (
	"fmt"
	"go/constant"
	"go/types"
	"math"
	"strconv"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// formatCall models the functions of package fmt that build strings.
func (ex *exec) formatCall(c modelledCall) (value, bool) {
	switch c.name {
	case "fmt.Sprintf":
		return ex.sprintf(c), true
	case "fmt.Sprint", "fmt.Sprintln":
		return ex.sprint(c, c.name == "fmt.Sprintln"), true
	}
	return nil, false
}

// printer writes a string the way package fmt does, for one call.
type printer struct {
	name string // such as fmt.Sprintf
	ex   *exec
	n    *node
	in   ssa.CallInstruction
	text *sliceVal
}

func (p *printer) constant(s string) *sliceVal { return constantString(p.ex.fn, s, p.in.Pos()) }

func (p *printer) join(a, b *sliceVal) *sliceVal { return p.ex.joined(p.n, a, b, p.in.Pos()) }

func (p *printer) write(s *sliceVal) { p.text = p.join(p.text, s) }

// unsupported says that symex can't write what this call writes, with what,
// after the name of the function.
func (p *printer) unsupported(what string) { unsupported(p.ex.fn, p.in.Pos(), p.name+" "+what) }

// sprintf is fmt.Sprintf, for a format that is a constant.
func (ex *exec) sprintf(c modelledCall) *sliceVal {
	p := &printer{name: c.name, ex: ex, n: c.n, in: c.in, text: newString(nil, term.Int(64, 0))}
	format, ok := c.in.Common().Args[0].(*ssa.Const)
	if !ok {
		p.unsupported("with a format that isn't a constant")
	}
	args := p.args(c.args[1].(*sliceVal))
	next := 0
	for _, part := range p.parts(constant.StringVal(format.Value)) {
		switch {
		case part.verb == 0:
			p.write(p.constant(part.text))
		case part.verb == '%':
			p.write(p.constant("%"))
		case next >= len(args):
			p.write(p.constant(fmt.Sprintf("%%!%c(MISSING)", part.verb)))
		default:
			p.write(p.argText(args[next], part))
			next++
		}
	}
	if next < len(args) {
		p.write(p.constant("%!(EXTRA "))
		for i, arg := range args[next:] {
			if i > 0 {
				p.write(p.constant(", "))
			}
			p.write(p.typedValue(arg))
		}
		p.write(p.constant(")"))
	}
	return p.text
}

// sprint is fmt.Sprint, or fmt.Sprintln if line.
func (ex *exec) sprint(c modelledCall, line bool) *sliceVal {
	p := &printer{name: c.name, ex: ex, n: c.n, in: c.in, text: newString(nil, term.Int(64, 0))}
	space := p.constant(" ")
	wasString := term.False()
	for i, arg := range p.args(c.args[0].(*sliceVal)) {
		printsString := term.False()
		for _, h := range arg.held {
			if isString(h.typ) {
				printsString = term.Or(printsString, h.when)
			}
		}
		switch {
		case line && i > 0:
			p.write(space)
		case i > 0:
			// Sprint puts a space between two arguments that aren't strings.
			p.write(iteSlice(term.Or(printsString, wasString), p.constant(""), space))
		}
		p.write(p.argText(arg, formatPart{verb: 'v'}))
		wasString = printsString
	}
	if line {
		p.write(p.constant("\n"))
	}
	return p.text
}

// args returns the arguments to a function such as fmt.Sprintf, which it was
// called with as the slice a.
func (p *printer) args(a *sliceVal) []*interfaceVal {
	if a.len.Kind() != term.KindConst {
		p.unsupported("with arguments from a slice whose length can vary")
	}
	return p.ex.interfacesIn(p.n, a, p.in.Pos())[:a.len.Value()]
}

// formatPart is plain text, or a verb such as %-5d with its flags.
type formatPart struct {
	text                            string
	verb                            rune // 0 for plain text
	minus, plus, zero, space, sharp bool
	width                           int  // 0 for none
	precision                       bool // whether it has one, such as %.2d
}

// formatParts splits a format into its plain text and its verbs, as fmt reads
// it. A format that ends after a % ends with the text fmt writes for that. A
// verb that takes its width or precision from an argument, or picks its
// argument, has * or [ for its verb.
func formatParts(format string) []formatPart {
	var parts []formatPart
	for format != "" {
		text, rest, found := strings.Cut(format, "%")
		if text != "" {
			parts = append(parts, formatPart{text: text})
		}
		if !found {
			break
		}
		part, rest := verbFlags(rest)
		part.width, rest = leadingNumber(rest)
		if after, ok := strings.CutPrefix(rest, "."); ok {
			part.precision = true
			_, rest = leadingNumber(after)
		}
		if rest == "" {
			parts = append(parts, formatPart{text: "%!(NOVERB)"})
			break
		}
		var size int
		part.verb, size = utf8.DecodeRuneInString(rest)
		if part.verb == 'v' {
			part.plus = false // %+v is for the names of fields
		}
		parts = append(parts, part)
		format = rest[size:]
	}
	return parts
}

// verbFlags reads the flags at the start of a verb, and returns them with
// what follows them.
func verbFlags(verb string) (formatPart, string) {
	var part formatPart
	for i := range len(verb) {
		switch verb[i] {
		case '-':
			part.minus = true
		case '+':
			part.plus = true
		case '0':
			part.zero = true
		case ' ':
			part.space = true
		case '#':
			part.sharp = true
		default:
			return part, verb[i:]
		}
	}
	return part, ""
}

// leadingNumber returns the number that s starts with, or 0, and what
// follows it. A number too long to be a width is taken as one that is.
func leadingNumber(s string) (int, string) {
	digits := len(s) - len(strings.TrimLeft(s, "0123456789"))
	n, err := strconv.Atoi(s[:digits])
	if err != nil && digits > 0 {
		n = math.MaxInt
	}
	return n, s[digits:]
}

// mostWidth is the widest a verb may print, so that what it prints can be
// kept track of byte by byte.
const mostWidth = 64

// parts is formatParts, for a format whose verbs this printer can write.
func (p *printer) parts(format string) []formatPart {
	parts := formatParts(format)
	for _, part := range parts {
		switch {
		case part.verb == '*':
			p.unsupported("with a width or precision taken from an argument")
		case part.verb == '[':
			p.unsupported("with an argument index")
		case part.precision:
			p.unsupported("with a precision")
		case part.sharp:
			p.unsupported("with the # flag")
		case part.width > mostWidth:
			p.unsupported(fmt.Sprintf("with a width of more than %d", mostWidth))
		}
	}
	return parts
}

// argText is arg, as part prints it.
func (p *printer) argText(arg *interfaceVal, part formatPart) *sliceVal {
	text := p.constant(fmt.Sprintf("%%!%c(<nil>)", part.verb))
	if part.verb == 'v' || part.verb == 'T' {
		text = p.padded(p.constant("<nil>"), part)
	}
	for _, h := range arg.held {
		text = iteSlice(h.when, p.heldText(h, part, false), text)
	}
	return text
}

// typedValue is arg as fmt writes it after a format that doesn't use it, such
// as int=1. Unlike after a mistake, fmt uses methods such as String.
func (p *printer) typedValue(arg *interfaceVal) *sliceVal {
	text := p.constant("<nil>")
	for _, h := range arg.held {
		text = iteSlice(h.when, p.heldTypedValue(h, formatPart{}, false), text)
	}
	return text
}

// heldTypedValue is h as fmt writes it when h isn't what the format asks for, such
// as int=1, with the flags of part. inMistake is as in heldText.
func (p *printer) heldTypedValue(h held, part formatPart, inMistake bool) *sliceVal {
	part.verb = 'v'
	return p.join(p.join(p.typeOf(h), p.constant("=")), p.heldText(h, part, inMistake))
}

// typeName is typ's name for a message to people.
func typeName(typ types.Type) string {
	return types.TypeString(typ, func(p *types.Package) string { return p.Name() })
}

// writtenName is typ's name as package reflect writes it, which isn't always how
// Go code does. It is false for types whose name symex can't write yet.
func writtenName(typ types.Type) (string, bool) {
	switch t := types.Unalias(typ).(type) {
	case *types.Basic:
		return types.Typ[t.Kind()].Name(), true // uint8 for byte, and int32 for rune
	case *types.Named:
		isGo := t.Obj().Pkg() != nil || types.Identical(t, errorType) // and not one of symex's own, such as modelledError
		// A type declared inside a generic function has the function's type
		// arguments in its name. Package ssa copies it for each of them, and
		// the copy has no scope.
		isGeneric := t.TypeArgs().Len() > 0 || t.Obj().Parent() == nil
		return typeName(t), isGo && !isGeneric
	case *types.Pointer:
		elem, ok := writtenName(t.Elem())
		return "*" + elem, ok
	case *types.Slice:
		elem, ok := writtenName(t.Elem())
		return "[]" + elem, ok
	case *types.Array:
		elem, ok := writtenName(t.Elem())
		return fmt.Sprintf("[%d]%s", t.Len(), elem), ok
	case *types.Map:
		key, okKey := writtenName(t.Key())
		elem, okElem := writtenName(t.Elem())
		return "map[" + key + "]" + elem, okKey && okElem
	case *types.Interface:
		return "interface {}", t.Empty()
	}
	return typeName(typ), false
}

// verbs are what fmt can print each kind of value with: those symex can
// write, then those it can't yet.
var verbs = map[types.BasicInfo]struct{ written, unwritten string }{
	types.IsBoolean: {"tv", ""},
	types.IsInteger: {"dvxX", "bcoOqU"},
	types.IsString:  {"svxX", "q"},
}

// typeOf is what %T prints for h.
func (p *printer) typeOf(h held) *sliceVal {
	name, ok := writtenName(h.typ)
	if !ok {
		p.unsupported("with the name of the type " + typeName(h.typ))
	}
	return p.constant(name)
}

// heldText is h, as part prints it. In a message about a mistake, fmt doesn't use
// methods such as String.
func (p *printer) heldText(h held, part formatPart, inMistake bool) *sliceVal {
	if part.verb == 'T' {
		return p.padded(p.typeOf(h), part)
	}
	if !inMistake {
		if part.verb == 'w' {
			return p.badVerb(h, part)
		}
		p.methodsUnused(h.typ, part.verb)
	}
	b, ok := h.typ.Underlying().(*types.Basic)
	if !ok {
		p.unsupported("of " + typeName(h.typ))
	}
	kind := b.Info() & (types.IsBoolean | types.IsInteger | types.IsString)
	v, ok := verbs[kind]
	switch {
	case !ok:
		p.unsupported("of " + typeName(h.typ))
	case strings.ContainsRune(v.unwritten, part.verb):
		p.unsupported(fmt.Sprintf("with %%%c for %s", part.verb, typeName(h.typ)))
	case !strings.ContainsRune(v.written, part.verb):
		return p.badVerb(h, part)
	}
	switch kind {
	case types.IsString:
		if part.verb == 'x' || part.verb == 'X' {
			return p.padded(p.hexBytes(h.val.(*sliceVal), part), part)
		}
		return p.padded(h.val.(*sliceVal), part)
	case types.IsInteger:
		return p.integerText(h.val.(*term.Term), isUnsigned(h.typ), part)
	}
	return p.padded(iteSlice(h.val.(*term.Term), p.constant("true"), p.constant("false")), part)
}

// methodsUnused says that symex can't print a value of type typ with verb
// if fmt would call one of its methods to do so.
func (p *printer) methodsUnused(typ types.Type, verb rune) {
	names := []string{"Format"}
	if strings.ContainsRune("vsxXq", verb) {
		names = append(names, "Error", "String")
	}
	methods := types.NewMethodSet(typ)
	for _, name := range names {
		if methods.Lookup(nil, name) != nil {
			article := "a"
			if name == "Error" {
				article = "an"
			}
			p.unsupported(fmt.Sprintf("of %s, which has %s %s method", typeName(typ), article, name))
		}
	}
}

// badVerb is what fmt prints for h with a verb that isn't for its type, such
// as %!d(string=hi).
func (p *printer) badVerb(h held, part formatPart) *sliceVal {
	text := p.join(p.constant(fmt.Sprintf("%%!%c(", part.verb)), p.heldTypedValue(h, part, true))
	return p.join(text, p.constant(")"))
}

// padded is s, padded to the width of part as fmt pads it, which counts
// runes.
func (p *printer) padded(s *sliceVal, part formatPart) *sliceVal {
	if part.width == 0 {
		return s
	}
	runes := p.ex.runesOf(p.n, s, p.in.Pos()).len
	fill := int64(' ')
	if part.zero && !part.minus {
		fill = '0'
	}
	padding := make([]value, part.width)
	for i := range padding {
		padding[i] = term.Int(8, fill)
	}
	width := term.Int(64, int64(part.width))
	pad := newString(padding, term.Ite(term.Slt(runes, width), term.Sub(width, runes), term.Int(64, 0)))
	if part.minus {
		return p.join(s, pad)
	}
	return p.join(pad, s)
}

// integerText is x, an integer of its own width, as part prints it.
func (p *printer) integerText(x *term.Term, unsigned bool, part formatPart) *sliceVal {
	bits := x.Sort().Width()
	magnitude, negative := x, term.False() // magnitude is unsigned
	if !unsigned {
		negative = term.Slt(x, term.Int(bits, 0))
		magnitude = term.Ite(negative, term.Neg(x), x)
	}
	var digits []*term.Term
	var count *term.Term
	switch part.verb {
	case 'x', 'X':
		digits, count = hexDigits(magnitude, part.verb == 'X')
	default:
		digits, count = p.ex.decimalDigits(p.n, magnitude)
	}
	sign, signed := term.Int(8, '-'), negative
	switch {
	case part.plus:
		sign, signed = term.Ite(negative, sign, term.Int(8, '+')), term.True()
	case part.space:
		sign, signed = term.Ite(negative, sign, term.Int(8, ' ')), term.True()
	}
	if part.zero && !part.minus && part.width > 0 {
		// fmt pads with zeros between the sign and the digits.
		for len(digits) < part.width {
			digits = append(digits, term.Int(8, '0'))
		}
		width := term.Int(64, int64(part.width))
		least := term.Ite(signed, term.Sub(width, term.Int(64, 1)), width)
		count = term.Ite(term.Slt(count, least), least, count)
	}
	part.zero = false
	return p.padded(numberText(sign, signed, digits, count), part)
}

// numberText is the first count of digits, the last first, after sign if
// signed.
func numberText(sign, signed *term.Term, digits []*term.Term, count *term.Term) *sliceVal {
	length := term.Add(count, term.Ite(signed, term.Int(64, 1), term.Int(64, 0)))
	bytes := make([]value, len(digits)+1)
	for j := range bytes {
		b := sign
		for k := 1; k <= len(digits); k++ {
			for s := range 2 {
				i := k - 1 - (j - s) // byte j is digits[i] when there are k of them and s signs
				if j < s || i < 0 {
					continue
				}
				here := term.And(term.Eq(count, term.Int(64, int64(k))), signed)
				if s == 0 {
					here = term.And(term.Eq(count, term.Int(64, int64(k))), term.Not(signed))
				}
				b = term.Ite(here, digits[i], b)
			}
		}
		bytes[j] = b
	}
	return newString(bytes, length)
}

// hexDigits returns the digits of magnitude, an unsigned integer, in base 16,
// the last first, and how many it has.
func hexDigits(magnitude *term.Term, upper bool) ([]*term.Term, *term.Term) {
	bits := magnitude.Sort().Width()
	count := term.Int(64, 1)
	var digits []*term.Term
	for i := 0; i*4 < bits; i++ {
		d := term.BvAnd(term.Lshr(magnitude, term.Int(bits, int64(i*4))), term.Int(bits, 15))
		if i > 0 {
			count = term.Ite(term.Eq(d, term.Int(bits, 0)), count, term.Int(64, int64(i+1)))
		}
		digits = append(digits, hexDigit(term.Resize(d, 8, false), upper))
	}
	return digits, count
}

// hexDigit is the character for d, a number from 0 to 15.
func hexDigit(d *term.Term, upper bool) *term.Term {
	letters := int64('a' - 10)
	if upper {
		letters = 'A' - 10
	}
	return term.Add(d, term.Ite(term.Ult(d, term.Int(8, 10)), term.Int(8, '0'), term.Int(8, letters)))
}

// hexBytes is s with each byte written as two digits in base 16, as part
// prints it.
func (p *printer) hexBytes(s *sliceVal, part formatPart) *sliceVal {
	if part.space {
		p.unsupported(fmt.Sprintf("with %% %c for a string", part.verb))
	}
	var digits []value
	for _, b := range p.ex.elements(p.n, s, byteType, p.in.Pos()) {
		b := b.(*term.Term)
		digits = append(digits, hexDigit(term.Lshr(b, term.Int(8, 4)), part.verb == 'X'), hexDigit(term.BvAnd(b, term.Int(8, 15)), part.verb == 'X'))
	}
	return newString(digits, term.Add(s.len, s.len))
}

// decimalDigits returns the digits of magnitude, an unsigned integer, in base
// 10, the last first, and how many it has. The digits are unknowns that the
// assumptions tie to magnitude, which a solver finds far easier than dividing
// by 10.
func (ex *exec) decimalDigits(n *node, magnitude *term.Term) ([]*term.Term, *term.Term) {
	bits := magnitude.Sort().Width()
	largest := ^uint64(0) >> (64 - bits)
	digits := make([]*term.Term, len(strconv.FormatUint(largest, 10)))
	for i := range digits {
		digits[i] = term.ZeroExt(ex.t.unknownOf("digit", term.BV(4)), bits)
	}
	ex.out.assume = term.And(ex.out.assume, term.Implies(ex.arrivesAt(n), spelledBy(magnitude, digits, largest)))
	count := term.Int(64, 1)
	chars := make([]*term.Term, len(digits))
	for i, d := range digits {
		if i > 0 {
			count = term.Ite(term.Eq(d, term.Int(bits, 0)), count, term.Int(64, int64(i+1)))
		}
		chars[i] = term.Add(term.Resize(d, 8, false), term.Int(8, '0'))
	}
	return chars, count
}

// spelledBy is true when digits, the last first, are those of magnitude in
// base 10, read without overflowing largest.
func spelledBy(magnitude *term.Term, digits []*term.Term, largest uint64) *term.Term {
	bits := magnitude.Sort().Width()
	nine := term.Int(bits, 9)
	read := digits[len(digits)-1]
	cond := term.Ule(read, nine)
	for i := len(digits) - 2; i >= 0; i-- {
		d := digits[i]
		cond = term.And(cond, term.And(term.Ule(d, nine), fitsAfter(read, d, largest)))
		read = term.Add(term.Add(term.Shl(read, term.Int(bits, 3)), term.Shl(read, term.Int(bits, 1))), d)
	}
	return term.And(cond, term.Eq(read, magnitude))
}

// fitsAfter is true when read*10 + d is at most largest, worked out without
// overflowing.
func fitsAfter(read, d *term.Term, largest uint64) *term.Term {
	bits := read.Sort().Width()
	most, spare := term.Const(term.BV(bits), largest/10), term.Const(term.BV(bits), largest%10)
	return term.Or(term.Ult(read, most), term.And(term.Eq(read, most), term.Ule(d, spare)))
}
