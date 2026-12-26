package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/float"
	"github.com/lordtatty/proofs/internal/term"
)

// modelled translates a call to one of the standard library's functions that
// symex describes by what it does, rather than by following its source. It
// returns false for any other function.
func (ex *exec) modelled(n *node, in ssa.CallInstruction, callee *ssa.Function, args []value) (value, bool) {
	if generic := callee.Origin(); generic != nil {
		callee = generic
	}
	c := modelledCall{n: n, in: in, callee: callee, name: callee.String(), args: args}
	for _, model := range []func(modelledCall) (value, bool){ex.textCall, ex.foldCall, ex.builderCall, ex.bufferCall, ex.stackCall, ex.mathCall, ex.timeCall, ex.calendarCall, ex.errorCall, ex.formatCall, ex.logCall, ex.sortCall, ex.regexpCall, ex.reflectCall, ex.threadCall, ex.mutexCall, ex.atomicCall, ex.mockCall} {
		if v, ok := model(c); ok {
			return v, true
		}
	}
	return nil, false
}

// modelledCall is a call that modelled may translate. name is the callee's,
// as ssa writes it.
type modelledCall struct {
	n      *node
	in     ssa.CallInstruction
	callee *ssa.Function
	name   string
	args   []value
}

func (c modelledCall) pos() token.Pos { return c.in.Pos() }

// textCall models functions on strings, slices of bytes and maps.
func (ex *exec) textCall(c modelledCall) (value, bool) {
	n, args := c.n, c.args
	switch c.name {
	case "crypto/internal/constanttime.boolToUint8": // behind crypto/subtle; its source only panics, as the compiler replaces it
		return term.Ite(args[0].(*term.Term), term.Const(term.BV(8), 1), term.Const(term.BV(8), 0)), true
	case "internal/abi.EscapeNonString": // behind hash/maphash and unique; the same goes for it, and it only says where to keep a value
		return nil, true
	case "maps.clone": // behind maps.Clone, and not written in Go
		return ex.clonedMap(n, args[0].(*interfaceVal), c.pos()), true
	case "internal/bytealg.IndexByteString", "internal/bytealg.IndexByte":
		return ex.indexOf(n, args[0].(*sliceVal), oneByte(args[1]), c.pos()), true
	case "internal/stringslite.Index", "bytes.Index", "internal/bytealg.IndexString", "internal/bytealg.Index": // behind strings.Index and more
		return ex.indexOf(n, args[0].(*sliceVal), args[1].(*sliceVal), c.pos()), true
	case "internal/bytealg.CompareString", "internal/bytealg.Compare": // behind strings.Compare and bytes.Compare
		return ex.order(n, args[0].(*sliceVal), args[1].(*sliceVal), c.pos()), true
	case "internal/bytealg.CountString", "internal/bytealg.Count":
		return ex.countOf(n, args[0].(*sliceVal), args[1].(*term.Term), c.pos()), true
	case "internal/stringslite.Clone": // behind strings.Clone
		return args[0], true // nothing can tell a copy of a string apart
	case "strings.IndexRune", "bytes.IndexRune":
		return ex.indexRune(n, args[0].(*sliceVal), args[1].(*term.Term), c.pos())
	case "strings.Repeat":
		return ex.repeated(n, args[0].(*sliceVal), args[1].(*term.Term), c.pos()), true
	}
	return nil, false
}

// builderCall models the methods of strings.Builder that need it.
func (ex *exec) builderCall(c modelledCall) (value, bool) {
	n, pos := c.n, c.pos()
	if !strings.HasPrefix(c.name, "(*strings.Builder).") {
		return nil, false
	}
	if b := c.args[0].(*pointerVal); len(b.targets) == 0 { // it is always nil
		ex.panicAt(n, b.isNil, pos, "nil pointer dereference")
		return zeroResult(ex.fn, c.callee.Signature, pos), true
	}
	switch c.name {
	case "(*strings.Builder).copyCheck":
		ex.builderInUse(n, c.args[0].(*pointerVal), pos)
		return nil, true
	case "(*strings.Builder).Grow":
		ex.builderInUse(n, c.args[0].(*pointerVal), pos)
		ex.growBuilder(n, c.args[0].(*pointerVal), c.args[1].(*term.Term), pos)
		return nil, true
	case "(*strings.Builder).Cap":
		b := c.args[0].(*pointerVal)
		ex.panicAt(n, b.isNil, pos, "nil pointer dereference")
		return ex.builderCap(n, ex.builderBuf(n, b, pos), pos), true
	case "(*strings.Builder).String":
		b := c.args[0].(*pointerVal)
		ex.panicAt(n, b.isNil, pos, "nil pointer dereference")
		built := ex.builderBuf(n, b, pos)
		return newString(ex.elements(n, built, byteType, pos), built.len), true
	}
	return nil, false
}

// bufferCall models how a bytes.Buffer makes room, which is all it does with its
// spare capacity. Whether it finds enough there, or makes more, can only be
// seen in another slice of the same array, or with Cap or Available. So this does what
// append does, and never needs to know. What is in the room it makes isn't
// promised: it may be left over from before a Truncate or Reset.
func (ex *exec) bufferCall(c modelledCall) (value, bool) {
	in, ok := c.in.(*ssa.Call)
	if c.name != "(*bytes.Buffer).tryGrowByReslice" || !ok {
		return nil, false
	}
	b, size := c.args[0].(*pointerVal), c.args[1].(*term.Term)
	if len(b.targets) == 0 { // it is always nil, and following Go's code finds the panic
		return nil, false
	}
	least := term.Int(64, 0)
	if !ex.isSure(c.n, term.Sle(least, size), term.Sle(size, term.Int(64, mostMade))) {
		return nil, false
	}
	at, bytesType := b.field(bufferBuf), types.NewSlice(byteType)
	buf := ex.seen(c.n, c.n.mem.load(at), bytesType, c.pos()).(*sliceVal)
	start := ex.seen(c.n, c.n.mem.load(b.field(bufferOff)), types.Typ[types.Int], c.pos()).(*term.Term)
	if start.Kind() != term.KindConst || start.Value() != 0 {
		// It may slide what is unread to the start of the array. Another slice of the
		// array sees that, and so does UnreadByte, which still works after Grow.
		if ex.fn.Name() == "grow" || ex.shared(c.n, in, buf, at, nil) {
			return nil, false
		}
	}
	most := mostMade
	if known := ex.t.spans.of(size).high; known >= 0 && known < mostMade {
		most = int(known)
	}
	more := extension{by: size, room: zeroArray(ex.fn, byteType, most, c.pos())}
	if !slices.Contains([]string{"Write", "WriteString", "WriteByte"}, ex.fn.Name()) { // which fill it all straight away
		more.keepsRoom = true
		for i := range more.room.parts {
			more.room.parts[i] = ex.t.unknownOf("spare", term.BV(8))
		}
		ex.out.guesses = append(ex.out.guesses, Site{
			When:   c.n.reach,
			Pos:    position(ex.fn, c.pos()),
			Reason: "the result depends on what is in the spare capacity of a bytes.Buffer, which Go doesn't promise",
			Remedy: "use only what was written to it",
		})
	}
	c.n.mem.store(at, ex.extended(c.n, in, buf, byteType, more, at))
	return &compositeVal{parts: []value{buf.len, term.True()}}, true
}

// stackCall models runtime.Callers, which errors that record where they were made
// use. What it finds may be anything, as a proof stands wherever the code is called
// from.
func (ex *exec) stackCall(c modelledCall) (value, bool) {
	if c.name != "runtime.Callers" {
		return nil, false
	}
	into := c.args[1].(*sliceVal)
	elem := c.callee.Signature.Params().At(1).Type().Underlying().(*types.Slice).Elem()
	callers := make([]value, len(ex.elements(c.n, into, elem, c.pos())))
	for i := range callers {
		callers[i] = ex.t.unknownOf("caller", term.BV(64))
	}
	count := ex.t.unknownOf("callers", term.BV(64))
	count = term.Ite(term.Ule(count, into.len), count, into.len)
	ex.write(c.n, into, term.Int(64, 0), callers, count)
	ex.out.guesses = append(ex.out.guesses, Site{
		When:   c.n.reach,
		Pos:    position(ex.fn, c.pos()),
		Reason: "the result depends on what called the code, which runtime.Callers finds",
		Remedy: "leave the call stack out of the rule",
	})
	return count, true
}

// mathCall models functions of package math.
func (ex *exec) mathCall(c modelledCall) (value, bool) {
	args := c.args
	switch c.name {
	case "math.Float64bits":
		return ex.floatBits(c.n, float.Float64, args[0].(*term.Term), c.pos()), true
	case "math.Float32bits":
		return ex.floatBits(c.n, float.Float32, args[0].(*term.Term), c.pos()), true
	case "math.Float64frombits", "math.Float32frombits":
		return args[0], true
	case "math.Max", "math.Min":
		return extremeOf(c.name == "math.Min", args[0].(*term.Term), args[1].(*term.Term)), true
	}
	if f, ok := roundings[c.name]; ok {
		return f(args[0].(*term.Term)), true
	}
	return nil, false
}

// roundings are the functions of package math from a float64 to another.
var roundings = map[string]func(*term.Term) *term.Term{
	"math.Abs":   float.Float64.Abs,
	"math.Floor": float.Float64.Floor,
	"math.Ceil":  float.Float64.Ceil,
	"math.Trunc": float.Float64.Trunc,
	"math.Sqrt":  float.Float64.Sqrt,
}

// errorCall models functions of packages errors and fmt that make or
// inspect errors.
func (ex *exec) errorCall(c modelledCall) (value, bool) {
	n, in, args := c.n, c.in, c.args
	switch c.name {
	case "errors.New":
		return newError(&errorVal{text: args[0].(*sliceVal)}), true
	case "fmt.Errorf":
		return ex.errorf(n, in, args[0].(*sliceVal), args[1].(*sliceVal)), true
	case "errors.Join":
		return ex.joinedErrors(n, in, args[0].(*sliceVal)), true
	case "errors.Is":
		return ex.errorIs(n, in, args[0].(*interfaceVal), args[1].(*interfaceVal)), true
	case "errors.As":
		return ex.errorAs(n, in, args[0].(*interfaceVal), args[1].(*interfaceVal)), true
	case "errors.AsType":
		results := in.Common().Signature().Results()
		target := &object{name: "target"}
		n.mem[target] = zeroValue(ex.fn, results.At(0).Type(), in.Pos())
		found := ex.assignedTo(n, in, args[0].(*interfaceVal), pointerTo(target), results.At(0).Type())
		return &compositeVal{parts: []value{n.mem[target], found}}, true
	}
	return nil, false
}

// panicSaying records that code panics with text when cond holds.
func (ex *exec) panicSaying(n *node, cond *term.Term, pos token.Pos, text string) {
	ex.panicWith(n, cond, pos, text, holding(types.Typ[types.String], constantString(ex.fn, text, pos)))
}

func oneByte(b value) *sliceVal { return newString([]value{b}, term.Int(64, 1)) }

// indexOf returns where sub first is in s, or -1. Both are strings or slices
// of bytes.
func (ex *exec) indexOf(n *node, s, sub *sliceVal, pos token.Pos) *term.Term {
	in, want := ex.elements(n, s, byteType, pos), ex.elements(n, sub, byteType, pos)
	index := term.Int(64, -1)
	for i := len(in); i >= 0; i-- {
		at := term.Int(64, int64(i))
		here := term.Sle(term.Add(at, sub.len), s.len)
		for j, b := range want {
			past := term.Uge(term.Int(64, int64(j)), sub.len)
			if i+j >= len(in) {
				here = term.And(here, past)
				break
			}
			here = term.And(here, term.Or(past, term.Eq(in[i+j].(*term.Term), b.(*term.Term))))
		}
		index = term.Ite(here, at, index)
	}
	return index
}

// indexRune returns where r first is in s, or -1. It is false if r may be U+FFFD,
// which is found where s isn't valid UTF-8 too, unless s is fixed ASCII text. Then
// Go's own code is followed.
func (ex *exec) indexRune(n *node, s *sliceVal, r *term.Term, pos token.Pos) (value, bool) {
	index := term.Int(64, -1)
	if text, ok := ex.fixedText(n, s, pos); ok && isASCII(text) {
		for i := len(text) - 1; i >= 0; i-- {
			index = term.Ite(term.Eq(r, term.Int(32, int64(text[i]))), term.Int(64, int64(i)), index)
		}
		return index, true
	}
	if r.Kind() != term.KindConst || r.Value() == utf8.RuneError {
		return nil, false
	}
	known := rune(term.Signed(r.Value(), 32))
	if !utf8.ValidRune(known) {
		return index, true
	}
	return ex.indexOf(n, s, constantString(ex.fn, string(known), pos), pos), true
}

func isASCII(text string) bool {
	return !strings.ContainsFunc(text, func(r rune) bool { return r >= utf8.RuneSelf })
}

// countOf returns how many bytes of s are b.
func (ex *exec) countOf(n *node, s *sliceVal, b *term.Term, pos token.Pos) *term.Term {
	count := term.Int(64, 0)
	for i, v := range ex.elements(n, s, byteType, pos) {
		found := term.And(term.Slt(term.Int(64, int64(i)), s.len), term.Eq(v.(*term.Term), b))
		count = term.Ite(found, term.Add(count, term.Int(64, 1)), count)
	}
	return count
}

// repeated returns s, count times over.
func (ex *exec) repeated(n *node, s *sliceVal, count *term.Term, pos token.Pos) *sliceVal {
	ex.panicSaying(n, term.Slt(count, term.Int(64, 0)), pos, "strings: negative Repeat count")
	most := int64(ex.t.opts.MaxIterations)
	if known := ex.t.spans.of(count).high; known >= 0 && known <= mostMade {
		most = known
	}
	ex.limitAt(n, term.Sgt(count, term.Int(64, most)), Site{
		Pos:    position(ex.fn, pos),
		Reason: fmt.Sprintf("strings.Repeat repeats more than %d times", most),
		Remedy: moreIterationsRemedy,
	})
	text := newString(nil, term.Int(64, 0))
	for i := range most {
		text = iteSlice(term.Slt(term.Int(64, i), count), ex.joined(n, text, s, pos), text)
	}
	return text
}

// The fields of a strings.Builder.
const builderAddr, builderBuf = 0, 1

// builderBuf returns what the strings.Builder b holds.
func (ex *exec) builderBuf(n *node, b *pointerVal, pos token.Pos) *sliceVal {
	return ex.seen(n, n.mem.load(b.field(builderBuf)), types.NewSlice(byteType), pos).(*sliceVal)
}

// The fields of bytes.Buffer.
const bufferBuf, bufferOff = 0, 1

// isBuffer reports whether typ is bytes.Buffer, or a type made from it.
func isBuffer(typ types.Type) bool {
	s, ok := typ.Underlying().(*types.Struct)
	return ok && s.NumFields() > 0 && s.Field(bufferBuf).Name() == "buf" && s.Field(bufferBuf).Pkg().Path() == "bytes"
}

// builderInUse handles writing to the strings.Builder b, which panics if it is
// a copy of one that was written to before.
func (ex *exec) builderInUse(n *node, b *pointerVal, pos token.Pos) {
	ex.panicAt(n, b.isNil, pos, "nil pointer dereference")
	addr := b.field(builderAddr)
	was := ex.seen(n, n.mem.load(addr), types.NewPointer(types.Typ[types.Int]), pos).(*pointerVal)
	ex.panicSaying(n, term.Not(term.Or(was.isNil, samePointer(was, b))), pos, "strings: illegal use of non-zero Builder copied by value")
	n.mem.store(addr, b)
}

// growBuilder handles making room for size more bytes in the strings.Builder b.
func (ex *exec) growBuilder(n *node, b *pointerVal, size *term.Term, pos token.Pos) {
	ex.panicSaying(n, term.Slt(size, term.Int(64, 0)), pos, "strings.Builder.Grow: negative count")
	ex.limitAt(n, term.Sgt(size, term.Int(64, 1<<30)), Site{
		Pos:    position(ex.fn, pos),
		Reason: "strings.Builder grows by more than 1 GB",
		Remedy: "limit the inputs with prove.Given",
	})
	grown := *ex.builderBuf(n, b, pos)
	short := term.Slt(term.Sub(grown.cap, grown.len), size)
	room := &object{name: "Builder", grows: true}
	n.mem[room] = &compositeVal{}
	grown.array = itePointer(term.And(short, grown.array.isNil), pointerTo(room), grown.array)
	grown.capIsMin = term.Or(grown.capIsMin, short)
	n.mem.store(b.field(builderBuf), &grown)
}

// builderCap returns the capacity of a strings.Builder that holds buf. It is 0
// only if buf is nil.
func (ex *exec) builderCap(n *node, buf *sliceVal, pos token.Pos) *term.Term {
	if buf.capIsMin.IsFalse() {
		return buf.cap
	}
	ex.out.guesses = append(ex.out.guesses, Site{
		When:   term.And(n.reach, term.And(buf.capIsMin, term.Not(buf.array.isNil))),
		Pos:    position(ex.fn, pos),
		Reason: "the result depends on how much spare capacity a strings.Builder has, which Go doesn't promise",
		Remedy: "use Len instead of Cap",
	})
	spare := term.ZeroExt(ex.t.unknownOf("spare", term.BV(32)), 64)
	least := term.Ite(term.Eq(buf.cap, term.Int(64, 0)), term.Int(64, 1), buf.cap)
	return term.Ite(buf.array.isNil, term.Int(64, 0), term.Ite(buf.capIsMin, term.Add(least, spare), buf.cap))
}
