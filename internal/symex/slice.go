package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// sliceVal is a window onto an array: len elements starting at off, with
// room for cap. All three are 64 bits wide.
type sliceVal struct {
	array         *pointerVal // nil for a nil slice; see nilWhen
	off, len, cap *term.Term
	// capIsMin is when the real capacity may be larger than cap, by an
	// amount the code can't rely on.
	capIsMin *term.Term
}

func nilSlice() *sliceVal {
	zero := term.Int(64, 0)
	return &sliceVal{array: &pointerVal{isNil: term.True()}, off: zero, len: zero, cap: zero, capIsMin: term.False()}
}

// nilWhen returns the array pointer of a slice that is nil when isNil holds
// and otherwise uses array. It keeps pointing at array even when nil: the
// slice is then empty, so nothing follows it.
func nilWhen(isNil *term.Term, array *object) *pointerVal {
	return &pointerVal{targets: pointerTo(array).targets, isNil: isNil}
}

func iteSlice(cond *term.Term, a, b *sliceVal) *sliceVal {
	return &sliceVal{
		array:    itePointer(cond, a.array, b.array),
		off:      term.Ite(cond, a.off, b.off),
		len:      term.Ite(cond, a.len, b.len),
		cap:      term.Ite(cond, a.cap, b.cap),
		capIsMin: term.Ite(cond, a.capIsMin, b.capIsMin),
	}
}

// slotAt returns a pointer to s[index] for the code at pos, recording that
// it panics when the index is out of range.
func (ex *exec) slotAt(n *node, s *sliceVal, index ssa.Value, pos token.Pos) *pointerVal {
	i := ex.index(n, index, s.len, pos)
	ex.reachesInto(n, s, term.Ult(i, s.len), term.Add(i, term.Int(64, 1)), pos)
	return n.mem.slot(s, i)
}

// reachesInto records that the code uses the first count elements of s when
// cond holds, which goes past a limit if they weren't all kept.
func (ex *exec) reachesInto(n *node, s *sliceVal, cond, count *term.Term, pos token.Pos) {
	for _, tg := range s.array.targets {
		if tg.obj.cutOff == nil {
			continue
		}
		past := term.Ugt(term.Add(s.off, count), term.Int(64, int64(tg.obj.kept)))
		ex.limitAt(n, all(cond, tg.when, tg.obj.cutOff, past), Site{
			Pos:    position(ex.fn, pos),
			Reason: fmt.Sprintf("slice is used past its first %d elements", tg.obj.kept),
			Remedy: maxLengthRemedy,
		})
	}
}

// sliceOf handles x[low:high:max], where x is a slice, a string or a pointer
// to an array and each bound may be missing.
func (ex *exec) sliceOf(n *node, in *ssa.Slice) *sliceVal {
	var x *sliceVal
	switch u := in.X.Type().Underlying().(type) {
	case *types.Slice, *types.Basic:
		x = ex.value(n, in.X).(*sliceVal)
	case *types.Pointer:
		size := term.Int(64, u.Elem().Underlying().(*types.Array).Len())
		array := ex.dereferenced(n, in.X, in.Pos())
		x = &sliceVal{array: array, off: term.Int(64, 0), len: size, cap: size, capIsMin: term.False()}
	default:
		unsupported(ex.fn, in.Pos(), "slicing type "+in.X.Type().String())
	}

	bound := func(v ssa.Value, missing *term.Term) *term.Term {
		if v == nil {
			return missing
		}
		return ex.widened(n, v)
	}
	low := bound(in.Low, term.Int(64, 0))
	high := bound(in.High, x.len)
	top := bound(in.Max, high)

	// Go needs low <= high <= max <= cap, all read as unsigned.
	disordered := term.Or(term.Ugt(low, high), term.Ugt(high, top))
	pastCap := term.Ugt(top, x.cap)
	ex.panicAt(n, term.Or(disordered, term.And(pastCap, term.Not(x.capIsMin))), in.Pos(), "slice bounds out of range")
	ex.limitAt(n, all(pastCap, x.capIsMin, term.Not(disordered)), Site{
		Pos:    position(ex.fn, in.Pos()),
		Reason: "slicing past the length depends on spare capacity",
		Remedy: "limit the inputs with prove.Given",
	})

	s := &sliceVal{array: x.array, off: term.Add(x.off, low), len: term.Sub(high, low)}
	if isString(in.Type()) {
		s.cap, s.capIsMin = s.len, x.capIsMin // a string can't be extended again
	} else if in.Max == nil {
		s.cap, s.capIsMin = term.Sub(x.cap, low), x.capIsMin
	} else {
		s.cap, s.capIsMin = term.Sub(top, low), term.False()
	}
	return s
}

// arrayOf handles [4]T(s), and *(*[4]T)(s), which ssa gives as a read through
// a pointer into s. It returns a pointer to a copy, so it gives up on code that
// does more with the pointer than read it straight away.
func (ex *exec) arrayOf(n *node, in *ssa.SliceToArrayPointer) *pointerVal {
	pos := sourcePos(in)
	if !isReadAtOnce(in) {
		unsupported(ex.fn, pos, "a pointer to an array inside a slice")
	}
	s := ex.value(n, in.X).(*sliceVal)
	typ := in.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Array)
	size := term.Int(64, typ.Len())
	fits := term.Not(term.Slt(s.len, size))
	ex.panicAt(n, term.Not(fits), pos, fmt.Sprintf("slice is shorter than the array of %d it is converted to", typ.Len()))

	window := *s
	window.len = size
	held := zeroValue(ex.fn, typ, pos).(*compositeVal)
	copy(held.parts, ex.elementsWhere(n, fits, &window, typ.Elem(), pos)) // fewer only where it has panicked or gone past a limit
	array := &object{name: "array"}
	n.mem[array] = held
	p := pointerTo(array)
	if typ.Len() == 0 {
		p.isNil = s.array.isNil
	}
	return p
}

// isReadAtOnce reports whether all that is done with p is to read what it
// points at, in the very next instruction.
func isReadAtOnce(p *ssa.SliceToArrayPointer) bool {
	isDebug := func(instr ssa.Instruction) bool { _, ok := instr.(*ssa.DebugRef); return ok }
	users := slices.DeleteFunc(slices.Clone(*p.Referrers()), isDebug)
	after := p.Block().Instrs[slices.Index(p.Block().Instrs, ssa.Instruction(p))+1:]
	next := slices.IndexFunc(after, func(instr ssa.Instruction) bool { return !isDebug(instr) })
	if len(users) != 1 || users[0] != after[next] {
		return false
	}
	read, ok := users[0].(*ssa.UnOp)
	return ok && read.Op == token.MUL
}

// mostMade is the most elements that make gets room for when its size isn't a
// constant but is known never to be more.
const mostMade = 64

// roomFor returns how many elements make gets room for when it is asked for capacity.
// If inputs that a proof has to cover may ask for more, that is a limit.
func (ex *exec) roomFor(n *node, capacity *term.Term) int {
	least := ex.t.opts.MaxLength
	if most := ex.t.spans.of(capacity).high; most >= 0 && most <= mostMade {
		return int(most)
	}
	for _, room := range []int{least, 4 * least, mostMade} {
		if room <= mostMade && ex.isSure(n, term.Sle(capacity, term.Int(64, int64(room)))) {
			return room
		}
	}
	return least
}

// madeSlice handles make([]T, len, cap) where len or cap isn't a constant.
func (ex *exec) madeSlice(n *node, in *ssa.MakeSlice) *sliceVal {
	length, capacity := ex.widened(n, in.Len), ex.widened(n, in.Cap)
	size := ex.roomFor(n, capacity)
	negative := term.Slt(length, term.Int(64, 0))
	short := term.Slt(capacity, length)
	ex.panicAt(n, negative, in.Pos(), "makeslice: len out of range")
	ex.panicAt(n, term.And(term.Not(negative), short), in.Pos(), "makeslice: cap out of range")
	ex.limitAt(n, all(term.Not(negative), term.Not(short), term.Sgt(capacity, term.Int(64, int64(size)))), Site{
		Pos:    position(ex.fn, in.Pos()),
		Reason: fmt.Sprintf("make needs room for more than %d elements", size),
		Remedy: maxLengthRemedy,
	})

	elem := in.Type().Underlying().(*types.Slice).Elem()
	array := &object{name: "make"}
	n.mem[array] = zeroArray(ex.fn, elem, size, in.Pos())
	return &sliceVal{array: pointerTo(array), off: term.Int(64, 0), len: length, cap: capacity, capIsMin: term.False()}
}

// builtin handles calls to built-in functions such as len.
func (ex *exec) builtin(n *node, in *ssa.Call, name string) value {
	switch name {
	case "ssa:deferstack":
		return &pointerVal{isNil: term.True()}
	case "recover":
		return ex.recovered(n, in.Pos())
	}
	arg := in.Call.Args[0]
	switch name {
	case "append", "copy":
		return ex.appendedOrCopied(n, in, name)
	case "delete":
		ex.deleteEntry(n, ex.value(n, arg).(*pointerVal), ex.hashableKey(n, in.Call.Args[1], in.Pos()), mapType(arg.Type()), in.Pos())
		return nil
	case "len", "cap":
		if size, ok := ex.size(n, in, name); ok {
			return size
		}
	case "clear":
		if ex.cleared(n, in) {
			return nil
		}
	case "ssa:wrapnilchk": // comes before copying the T that a *T points at
		return ex.value(n, arg)
	case "min", "max":
		return ex.extreme(n, in, name == "min")
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("built-in function %s on type %v", name, arg.Type()))
	return nil
}

// appendedOrCopied translates a call to append or copy.
func (ex *exec) appendedOrCopied(n *node, in *ssa.Call, name string) value {
	arg := in.Call.Args[0]
	s := ex.value(n, arg).(*sliceVal)
	if len(in.Call.Args) == 1 {
		return s // append(s) with nothing to add
	}
	t, ok := ex.value(n, in.Call.Args[1]).(*sliceVal)
	if !ok {
		unsupported(ex.fn, in.Pos(), name+" from type "+in.Call.Args[1].Type().String())
	}
	elem := arg.Type().Underlying().(*types.Slice).Elem()
	if name == "copy" {
		return ex.copyInto(n, s, t, elem, in.Pos())
	}
	return ex.appended(n, in, s, t, elem)
}

// size returns the result of a call to len or cap, if its argument is a
// map, a slice, a string or an array or pointer to one.
func (ex *exec) size(n *node, in *ssa.Call, name string) (value, bool) {
	arg := in.Call.Args[0]
	if _, ok := arg.Type().Underlying().(*types.Map); ok {
		return n.mem.mapAt(ex.value(n, arg).(*pointerVal)).size, true
	}
	if s, ok := ex.value(n, arg).(*sliceVal); ok {
		if name == "len" {
			return s.len, true
		}
		ex.limitAt(n, s.capIsMin, Site{
			Pos:    position(ex.fn, in.Pos()),
			Reason: "cap depends on spare capacity",
			Remedy: "limit the inputs with prove.Given",
		})
		return s.cap, true
	}
	if size, ok := arrayLenBehind(arg.Type()); ok {
		return term.Int(64, size), true
	}
	return nil, false
}

// cleared translates a call to clear on a map or slice, and reports whether
// its argument was one.
func (ex *exec) cleared(n *node, in *ssa.Call) bool {
	arg := in.Call.Args[0]
	if _, ok := arg.Type().Underlying().(*types.Map); ok {
		ex.clearMap(n, ex.value(n, arg).(*pointerVal))
		return true
	}
	if s, ok := ex.value(n, arg).(*sliceVal); ok {
		ex.clear(n, s, arg.Type().Underlying().(*types.Slice).Elem(), in.Pos())
		return true
	}
	return false
}

// clear handles clear(s).
func (ex *exec) clear(n *node, s *sliceVal, elem types.Type, pos token.Pos) {
	zeros := ex.elements(n, s, elem, pos)
	for i := range zeros {
		zeros[i] = zeroValue(ex.fn, elem, pos)
	}
	ex.write(n, s, term.Int(64, 0), zeros, s.len)
}

// extreme handles min(...), if least holds, and otherwise max(...).
func (ex *exec) extreme(n *node, in *ssa.Call, least bool) value {
	best := ex.value(n, in.Call.Args[0])
	f, float := formatOf(in.Type())
	for _, arg := range in.Call.Args[1:] {
		v := ex.value(n, arg)
		if float {
			best = pick(least, f.Min, f.Max)(best.(*term.Term), v.(*term.Term))
			continue
		}
		if least {
			best = ite(ex.less(n, in, v, best), v, best)
		} else {
			best = ite(ex.less(n, in, best, v), v, best)
		}
	}
	return best
}

// less is a < b, for two of the arguments of in.
func (ex *exec) less(n *node, in *ssa.Call, a, b value) *term.Term {
	if isString(in.Type()) {
		return ex.sortsBefore(n, a.(*sliceVal), b.(*sliceVal), in.Pos())
	}
	return pick(isUnsigned(in.Type()), term.Ult, term.Slt)(a.(*term.Term), b.(*term.Term))
}

// arrayLenBehind returns the length of an array type, or of the array a
// pointer type points at.
func arrayLenBehind(typ types.Type) (int64, bool) {
	if ptr, ok := typ.Underlying().(*types.Pointer); ok {
		typ = ptr.Elem()
	}
	array, ok := typ.Underlying().(*types.Array)
	if !ok {
		return 0, false
	}
	return array.Len(), true
}

// widened returns the integer v as 64 bits.
func (ex *exec) widened(n *node, v ssa.Value) *term.Term {
	return term.Resize(ex.scalar(n, v), 64, !isUnsigned(v.Type()))
}

// index returns the index v as 64 bits, recording that the code panics when
// it isn't below size. Read as unsigned, a negative index is a huge one.
func (ex *exec) index(n *node, v ssa.Value, size *term.Term, pos token.Pos) *term.Term {
	i := ex.widened(n, v)
	ex.panicAt(n, term.Uge(i, size), pos, "index out of range")
	return i
}

// all is when every one of conds holds.
func all(conds ...*term.Term) *term.Term {
	result := term.True()
	for _, c := range conds {
		result = term.And(result, c)
	}
	return result
}
