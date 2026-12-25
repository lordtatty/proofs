package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"math"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/float"
	"github.com/lordtatty/proofs/internal/term"
)

// formatCall models functions that write values as text.
func (ex *exec) formatCall(c modelledCall) (value, bool) {
	switch c.name {
	case "fmt.Sprintf":
		return ex.sprintf(c), true
	case "fmt.Fprintf", "fmt.Fprint", "fmt.Fprintln":
		return ex.fprint(c), true
	case "fmt.Appendf", "fmt.Append", "fmt.Appendln", "strconv.AppendInt", "strconv.AppendUint":
		return ex.appendedText(c)
	case "strconv.Itoa", "strconv.FormatInt", "strconv.FormatUint":
		return ex.formatInt(c)
	case "strconv.Quote":
		return ex.quoted(c.n, c.args[0].(*sliceVal), c.pos()), true
	case "strconv.FormatFloat":
		return ex.formatFloat(c), true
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
	format, ok := ex.fixedText(c.n, c.args[0].(*sliceVal), c.pos())
	if !ok {
		p.unsupported("with a format that isn't a constant")
	}
	args := p.args(c.args[1].(*sliceVal))
	next := 0
	for _, part := range p.parts(format) {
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

// fixedText returns s if it is the same text for every input.
func (ex *exec) fixedText(n *node, s *sliceVal, pos token.Pos) (string, bool) {
	if s.len.Kind() != term.KindConst {
		return "", false
	}
	var text []byte
	for _, v := range ex.elements(n, s, byteType, pos)[:s.len.Value()] {
		b := v.(*term.Term)
		if b.Kind() != term.KindConst {
			return "", false
		}
		text = append(text, byte(b.Value()))
	}
	return string(text), true
}

// appendedText handles the functions that append to a slice of bytes what another
// one returns, such as fmt.Appendf, which appends what fmt.Sprintf returns.
func (ex *exec) appendedText(c modelledCall) (value, bool) {
	in, ok := c.in.(*ssa.Call)
	if !ok {
		return nil, false
	}
	to := c.args[0].(*sliceVal)
	c.args = c.args[1:]
	var text value
	switch c.name {
	case "fmt.Appendf":
		text = ex.sprintf(c)
	case "fmt.Append", "fmt.Appendln":
		text = ex.sprint(c, c.name == "fmt.Appendln")
	default:
		c.name = strings.Replace(c.name, "Append", "Format", 1)
		if text, ok = ex.formatInt(c); !ok {
			return nil, false
		}
	}
	return ex.appended(c.n, in, to, text.(*sliceVal), byteType), true
}

// fprint is fmt.Fprintf, Fprint or Fprintln: it gives the text to the Write method
// of the first argument, in a slice that package fmt then uses for something
// else.
func (ex *exec) fprint(c modelledCall) value {
	to := c.args[0].(*interfaceVal)
	c.args = c.args[1:]
	var text *sliceVal
	if c.name == "fmt.Fprintf" {
		text = ex.sprintf(c)
	} else {
		text = ex.sprint(c, c.name == "fmt.Fprintln")
	}
	given := ex.asBytes(c.n, text, c.pos())
	given.array.targets[0].obj.lent = true
	write := c.callee.Signature.Params().At(0).Type().Underlying().(*types.Interface).Method(0)
	result := ex.invoked(c.n, c.in, to, write, []value{ex.maybeNil(c, given)})
	if keeps(c.n.mem, result, given.array) {
		unsupported(ex.fn, c.pos(), c.name+" to something whose Write method keeps the slice it is given")
	}
	c.n.mem.store(given.array, c.n.mem.peek(given.array.targets[0])) // so that no goroutine may still be using it
	return result
}

// maybeNil returns text, or nil if it is empty and package fmt has no slice left over
// from before, which nothing says.
func (ex *exec) maybeNil(c modelledCall, text *sliceVal) *sliceVal {
	isEmpty := term.Eq(text.len, term.Int(64, 0))
	if isEmpty.IsFalse() {
		return text
	}
	given := *text
	given.array = nilWhen(term.And(isEmpty, ex.t.unknown("no text")), text.array.targets[0].obj)
	given.capIsMin = term.Not(given.array.isNil)
	ex.out.guesses = append(ex.out.guesses, Site{
		When:   term.And(c.n.reach, isEmpty),
		Pos:    position(ex.fn, c.pos()),
		Reason: "the result depends on whether " + c.name + " gives Write a nil slice when there is no text, which Go doesn't promise",
		Remedy: "use the length of the slice",
	})
	return &given
}

// keeps reports whether a variable in mem, or result, may lead to the new
// variable that p points at.
func keeps(mem memory, result value, p *pointerVal) bool {
	var leads func(v value) bool
	leads = func(v value) bool {
		if to, ok := v.(*pointerVal); ok {
			return slices.ContainsFunc(to.targets, func(tg target) bool { return tg.obj == p.targets[0].obj })
		}
		return slices.ContainsFunc(inside(v), leads)
	}
	for _, v := range mem {
		if leads(v) {
			return true
		}
	}
	return leads(result)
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
		p.write(p.argText(arg, formatPart{verb: 'v', precision: -1}))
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
	width                           int // 0 for none
	precision                       int // such as 2 for %.2f, or -1 for none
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
			part.precision, rest = leadingNumber(after)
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
	part := formatPart{precision: -1}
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
	for _, h := range p.seen(arg) {
		text = iteSlice(h.when, p.heldText(h, part, false), text)
	}
	return text
}

// seen returns what arg holds that can be printed.
func (p *printer) seen(arg *interfaceVal) []held {
	p.ex.looksInside(p.n, arg, term.True(), p.in.Pos())
	return slices.DeleteFunc(slices.Clone(arg.held), func(h held) bool { return h.typ == unseenHeld })
}

// typedValue is arg as fmt writes it after a format that doesn't use it, such
// as int=1. Unlike after a mistake, fmt uses methods such as String.
func (p *printer) typedValue(arg *interfaceVal) *sliceVal {
	text := p.constant("<nil>")
	for _, h := range p.seen(arg) {
		text = iteSlice(h.when, p.heldTypedValue(h, formatPart{precision: -1}, false), text)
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
		if t.Kind() == types.UnsafePointer {
			return "unsafe.Pointer", true // which package types calls just Pointer
		}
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
	types.IsString:  {"svxXq", ""},
	types.IsFloat:   {"fF", "vbeEgGxX"},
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
	p.precisionIsForFloat(h.typ, part)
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
	kind := b.Info() & (types.IsBoolean | types.IsInteger | types.IsFloat | types.IsString)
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
		if part.verb == 'q' {
			return p.padded(p.quoted(h.val.(*sliceVal), part), part)
		}
		return p.padded(h.val.(*sliceVal), part)
	case types.IsInteger:
		return p.integerText(h.val.(*term.Term), isUnsigned(h.typ), part)
	case types.IsFloat:
		return p.floatText(h, part)
	}
	return p.padded(iteSlice(h.val.(*term.Term), p.constant("true"), p.constant("false")), part)
}

// precisionIsForFloat says that symex can't write a typ with part if it has a
// precision, such as %.2s, other than for a float.
func (p *printer) precisionIsForFloat(typ types.Type, part formatPart) {
	if part.precision >= 0 && (!isFloat(typ) || !strings.ContainsRune(verbs[types.IsFloat].written, part.verb)) {
		p.unsupported(fmt.Sprintf("with a precision and %%%c for %s", part.verb, typeName(typ)))
	}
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
	magnitude, negative := sizeOf(x, unsigned)
	var digits []*term.Term
	var count *term.Term
	switch part.verb {
	case 'x', 'X':
		digits, count = hexDigits(magnitude, part.verb == 'X')
	default:
		digits, count = p.ex.decimalDigits(p.n, magnitude)
	}
	return p.number(negative, digits, count, part)
}

// sizeOf returns x without its sign, as an unsigned integer that may be narrower
// than x, and when x is negative. Narrower ones have fewer digits to find.
func sizeOf(x *term.Term, unsigned bool) (size, negative *term.Term) {
	switch {
	case x.Kind() == term.KindZeroExt && x.Args()[0].Sort() != x.Sort(): // it could have a sign if they were the same
		return x.Args()[0], term.False()
	case x.Kind() == term.KindSignExt && !unsigned:
		x = x.Args()[0]
	}
	if unsigned {
		return x, term.False()
	}
	negative = term.Slt(x, term.Int(x.Sort().Width(), 0))
	return term.Ite(negative, term.Neg(x), x), negative
}

// signOf is the sign that part puts before a number, and whether it does.
func signOf(negative *term.Term, part formatPart) (sign, signed *term.Term) {
	minus := term.Int(8, '-')
	switch {
	case part.plus:
		return term.Ite(negative, minus, term.Int(8, '+')), term.True()
	case part.space:
		return term.Ite(negative, minus, term.Int(8, ' ')), term.True()
	}
	return minus, negative
}

// number is the first count of digits, the last first, as part prints them after
// a sign. Any digits after those must be 0.
func (p *printer) number(negative *term.Term, digits []*term.Term, count *term.Term, part formatPart) *sliceVal {
	sign, signed := signOf(negative, part)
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

// quoted is s as part, with the verb %q, prints it before padding it.
func (p *printer) quoted(s *sliceVal, part formatPart) *sliceVal {
	if part.plus {
		p.unsupported("with %+q")
	}
	return p.ex.quoted(p.n, s, p.in.Pos())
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

// floatText is h, a float, as part prints it with the verb %f.
func (p *printer) floatText(h held, part formatPart) *sliceVal {
	f, _ := formatOf(h.typ)
	x := h.val.(*term.Term)
	if part.precision < 0 {
		part.precision = 6
	}
	if part.precision > float.MostPlaces {
		p.unsupported(fmt.Sprintf("with a precision of more than %d", float.MostPlaces))
	}
	exact, isExact := p.shareText(h, part)
	if isExact.IsTrue() {
		return exact
	}
	digits, count := p.ex.floatDigits(p.n, f, x, part.precision, isExact, p.in.Pos())
	text := p.number(f.IsNegative(x), digits, count, part)

	part.zero = false // these aren't padded with zeros
	inf, nan := "+Inf", "NaN"
	switch {
	case part.plus:
		nan = "+NaN"
	case part.space:
		inf, nan = " Inf", " NaN"
	}
	infinite := iteSlice(f.IsNegative(x), p.constant("-Inf"), p.constant(inf))
	text = iteSlice(f.IsInfinite(x), p.padded(infinite, part), text)
	text = iteSlice(f.IsNaN(x), p.padded(p.constant(nan), part), text)
	if isExact.IsFalse() {
		return text
	}
	return iteSlice(isExact, exact, text)
}

// formatInt is strconv.Itoa, FormatInt or FormatUint in base 10 or 16. It is
// false for another base, for which Go's own code is followed.
func (ex *exec) formatInt(c modelledCall) (value, bool) {
	part := formatPart{verb: 'd', precision: -1}
	if c.name != "strconv.Itoa" {
		base := c.args[1].(*term.Term)
		switch {
		case base.Kind() != term.KindConst || base.Value() != 10 && base.Value() != 16:
			return nil, false
		case base.Value() == 16:
			part.verb = 'x'
		}
	}
	p := &printer{name: c.name, ex: ex, n: c.n, in: c.in}
	return p.integerText(c.args[0].(*term.Term), c.name == "strconv.FormatUint", part), true
}

// formatFloat is strconv.FormatFloat, for constant settings that print as %f does.
func (ex *exec) formatFloat(c modelledCall) *sliceVal {
	p := &printer{name: c.name, ex: ex, n: c.n, in: c.in}
	var settings [3]int64 // the format, precision and size
	for i := range settings {
		known, ok := c.in.Common().Args[i+1].(*ssa.Const)
		if !ok {
			p.unsupported("with a format, precision or size that isn't a constant")
		}
		settings[i] = known.Int64()
	}
	verb, precision, size := settings[0], settings[1], settings[2]
	x := held{typ: types.Typ[types.Float64], val: c.args[0]}
	switch {
	case verb != 'f':
		p.unsupported(fmt.Sprintf("with the format %q", rune(verb)))
	case precision < 0:
		p.unsupported("with as many digits as are needed")
	case size == 32:
		x = held{typ: types.Typ[types.Float32], val: float.Float64.To(float.Float32, c.args[0].(*term.Term))}
	case size != 64:
		p.unsupported(fmt.Sprintf("with a size of %d", size)) // it panics
	}
	return p.floatText(x, formatPart{verb: 'f', precision: int(min(precision, math.MaxInt32))})
}

// shareText is h as part prints it if h is an integer over a power of ten, such
// as float64(pence) / 100, and when that is so. Then the text has the digits
// of the integer, which are far easier to find than those of the float.
//
// A float with d binary digits is within 1/2^d of the number that it was rounded from,
// as a part of that number. So i/10^k is printed as if it hadn't been rounded if
// i/10^k/2^d is less than half of the last place, 1/10^places.
func (p *printer) shareText(h held, part formatPart) (*sliceVal, *term.Term) {
	of, ok := p.ex.t.shares[h.val.(*term.Term)]
	if !ok || of.places > part.precision {
		return nil, term.False()
	}
	f, _ := formatOf(h.typ)
	most := int64(1)<<(f.Digits()-1) - 1
	for range part.precision - of.places {
		most /= 10
	}
	number := term.Resize(of.number, 64, !of.unsigned)
	least := -most
	if of.unsigned {
		least = 0
	}
	isExact := term.And(term.Sle(term.Int(64, least), number), term.Sle(number, term.Int(64, most)))
	if !p.ex.t.spans.truthOf(isExact).canBeFalse {
		isExact = term.True()
	}

	size, negative := sizeOf(of.number, of.unsigned)
	unit := int64(1)
	for range of.places {
		unit *= 10
	}
	if size.Sort().Width() < 64 && unit >= 1<<size.Sort().Width() {
		size = term.ZeroExt(size, 64)
	}
	by := term.Int(size.Sort().Width(), unit)
	digits := slices.Repeat([]*term.Term{term.Int(8, '0')}, part.precision-of.places)
	if of.places > 0 {
		after, _ := p.ex.decimalDigits(p.n, term.Urem(size, by))
		digits = append(digits, after[:of.places]...)
	}
	if part.precision > 0 {
		digits = append(digits, term.Int(8, '.'))
	}
	whole, count := p.ex.decimalDigits(p.n, term.Udiv(size, by))
	count = term.Add(count, term.Int(64, int64(len(digits))))
	return p.number(negative, append(digits, whole...), count, part), isExact
}

// floatDigits returns the characters of the size of x, a float, rounded to a number
// of decimal places, the last first, and how many it has. Any after those are 0.
// They mean nothing if x is infinite or NaN, or unneeded holds.
func (ex *exec) floatDigits(n *node, f float.Format, x *term.Term, places int, unneeded *term.Term, pos token.Pos) ([]*term.Term, *term.Term) {
	whole, digits, isLost := f.Decimal(x, places)
	isFinite := term.Not(term.Or(f.IsNaN(x), f.IsInfinite(x)))
	ex.limitAt(n, term.And(isLost, term.And(isFinite, term.Not(unneeded))), Site{
		Pos:    position(ex.fn, pos),
		Reason: "code writes out a float of 2^63 or more",
		Remedy: "limit it with prove.Given",
	})
	var chars []*term.Term
	for _, d := range slices.Backward(digits) {
		chars = append(chars, term.Add(d, term.Int(8, '0')))
	}
	if places > 0 {
		chars = append(chars, term.Int(8, '.'))
	}
	most := term.Ite(isLost, term.Int(64, 0), whole)
	left, count := ex.decimalDigits(n, most)
	return append(chars, left...), term.Add(count, term.Int(64, int64(len(chars))))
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
	ex.compareSpelled(spelled{magnitude, digits, ex.arrivesAt(n)})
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

// spelled is a number and its digits in base 10, the last first, which are
// known when the code gets to where it is written.
type spelled struct {
	number *term.Term
	digits []*term.Term
	when   *term.Term
}

// maxCompared limits how many numbers written before a number are compared with it.
const maxCompared = 16

// compareSpelled assumes that s has the same digits as another number just when
// they are equal. That follows from what is assumed about their digits, but takes a
// solver very long to find out.
func (ex *exec) compareSpelled(s spelled) {
	for _, other := range ex.t.spelled[max(0, len(ex.t.spelled)-maxCompared):] {
		ex.out.assume = term.And(ex.out.assume, term.Implies(term.And(s.when, other.when), alikeIfSame(s, other)))
	}
	ex.t.spelled = append(ex.t.spelled, s)
}

// alikeIfSame is true when a and b have the same digits just if they are equal.
func alikeIfSame(a, b spelled) *term.Term {
	alike := term.True()
	for i := range max(len(a.digits), len(b.digits)) {
		alike = term.And(alike, term.Eq(digitAt(a.digits, i), digitAt(b.digits, i)))
	}
	return term.Eq(term.Eq(term.Resize(a.number, 64, false), term.Resize(b.number, 64, false)), alike)
}

// digitAt is digit i of digits, as 8 bits, or 0 if there are fewer.
func digitAt(digits []*term.Term, i int) *term.Term {
	if i >= len(digits) {
		return term.Int(8, 0)
	}
	return term.Resize(digits[i], 8, false)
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
