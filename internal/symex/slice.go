package symex

import (
	"fmt"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/go-proof/internal/term"
)

// sliceVal is a window onto an array: len elements starting at off, with
// room for cap. All three are 64 bits wide.
type sliceVal struct {
	array         *pointerVal // nil for a nil slice
	off, len, cap *term.Term
	// capIsMin is when the real capacity may be larger than cap, by an
	// amount the code can't rely on.
	capIsMin *term.Term
}

func nilSlice() *sliceVal {
	zero := term.Int(64, 0)
	return &sliceVal{array: &pointerVal{isNil: term.True()}, off: zero, len: zero, cap: zero, capIsMin: term.False()}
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

// sliceElementAddr handles &s[i], where s is a slice.
func (ex *exec) sliceElementAddr(n *node, in *ssa.IndexAddr) *pointerVal {
	s := ex.value(n, in.X).(*sliceVal)
	i := ex.index(n, in.Index, s.len, in.Pos())
	at := term.Add(s.off, i)

	e := &pointerVal{isNil: term.False()}
	for _, tg := range s.array.targets {
		size := len(n.mem.at(tg).(*compositeVal).parts)
		one := &pointerVal{targets: []target{tg}}
		e.targets = append(e.targets, one.element(at, size).targets...)
		if tg.obj.partial {
			ex.limitAt(n, all(tg.when, term.Ult(i, s.len), term.Uge(at, term.Int(64, int64(size)))), Site{
				Pos:    position(ex.fn, in.Pos()),
				Reason: fmt.Sprintf("slice is used past its first %d elements", size),
				Remedy: maxLengthRemedy,
			})
		}
	}
	return e
}

// sliceOf handles x[low:high:max], where x is a slice or a pointer to an
// array and each bound may be missing.
func (ex *exec) sliceOf(n *node, in *ssa.Slice) *sliceVal {
	var x *sliceVal
	switch u := in.X.Type().Underlying().(type) {
	case *types.Slice:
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
		Remedy: "limit the inputs with proof.Given",
	})

	s := &sliceVal{array: x.array, off: term.Add(x.off, low), len: term.Sub(high, low)}
	if in.Max == nil {
		s.cap, s.capIsMin = term.Sub(x.cap, low), x.capIsMin
	} else {
		s.cap, s.capIsMin = term.Sub(top, low), term.False()
	}
	return s
}

// madeSlice handles make([]T, len, cap) where len or cap isn't a constant.
func (ex *exec) madeSlice(n *node, in *ssa.MakeSlice) *sliceVal {
	size := ex.t.opts.MaxLength
	length, capacity := ex.widened(n, in.Len), ex.widened(n, in.Cap)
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
	arg := in.Call.Args[0]
	switch name {
	case "len", "cap":
		if s, ok := ex.value(n, arg).(*sliceVal); ok {
			if name == "len" {
				return s.len
			}
			ex.limitAt(n, s.capIsMin, Site{
				Pos:    position(ex.fn, in.Pos()),
				Reason: "cap depends on spare capacity",
				Remedy: "limit the inputs with proof.Given",
			})
			return s.cap
		}
		if size, ok := arrayLenBehind(arg.Type()); ok {
			return term.Int(64, size)
		}
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("built-in function %s on type %v", name, arg.Type()))
	return nil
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
