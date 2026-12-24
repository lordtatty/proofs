package verdict

import (
	"fmt"
	"reflect"
	"runtime"
	"time"

	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/symex"
)

// maxRecheckBits is the most bits of input that a proof is rechecked on every
// value of.
const maxRecheckBits = 16

// maxSmall is the most small inputs that a proof about more bits is rechecked on.
const maxSmall = 1000

// Rechecked returns proved, the verdict on prop translated as tr, unless running
// prop shows it false for some input. It tries every input until the deadline,
// and says how many it tried of how many there are: none of none if too many.
func Rechecked(prop reflect.Value, tr *symex.Translation, deadline time.Time, proved Verdict) (v Verdict, tried, of uint64) {
	known := proved.Reached
	proved.Reached = nil
	q := question{tr: tr, deadline: deadline}
	typ := prop.Type()
	widths := make([]int, typ.NumIn())
	bits := 0
	for i := range widths {
		w, ok := narrowWidth(typ.In(i))
		if !ok {
			return recheckedOnSmall(prop, tr, deadline, proved, known), 0, 0
		}
		widths[i] = w
		bits += w
	}
	if bits > maxRecheckBits {
		return recheckedOnSmall(prop, tr, deadline, proved, known), 0, 0
	}
	of = 1 << bits
	args := make([]reflect.Value, len(widths))
	for n := range of {
		if sat.Passed(q.deadline) {
			return proved, n, of
		}
		rest := n
		for i, w := range widths {
			args[i] = narrowValue(typ.In(i), rest&(1<<w-1))
			rest >>= w
		}
		returned, panicked := recheckCall(prop, args)
		switch {
		case panicked == LeftOut:
			continue
		case panicked != nil:
			return Verdict{Outcome: InternalError, Inputs: described(q.tr.Params, args, nil), Reason: fmt.Sprint("panics: ", panicked)}, n + 1, of
		case !returned:
			return Verdict{Outcome: InternalError, Inputs: described(q.tr.Params, args, nil), Reason: "returns false"}, n + 1, of
		}
	}
	return proved, of, of
}

// narrowWidth returns the width of typ in bits, if it is a bool or an
// integer small enough to try every value of.
func narrowWidth(typ reflect.Type) (int, bool) {
	switch typ.Kind() {
	case reflect.Bool:
		return 1, true
	case reflect.Int8, reflect.Uint8, reflect.Int16, reflect.Uint16:
		return typ.Bits(), true
	}
	return 0, false
}

// narrowValue returns the value of typ, a narrow type, whose bits are bits.
func narrowValue(typ reflect.Type, bits uint64) reflect.Value {
	v := reflect.New(typ).Elem()
	switch typ.Kind() {
	case reflect.Bool:
		v.SetBool(bits == 1)
	case reflect.Uint8, reflect.Uint16:
		v.SetUint(bits)
	default:
		w := typ.Bits()
		v.SetInt(int64(bits<<(64-w)) >> (64 - w))
	}
	return v
}

// LeftOut is what Given panics with, in a recheck, for an input it leaves out.
var LeftOut any = leftOut{}

type leftOut struct{}

// recheckCall is call, as a frame that Rechecking can find.
//
//go:noinline
func recheckCall(prop reflect.Value, args []reflect.Value) (result bool, panicked any) {
	return call(prop, args)
}

var recheckCallName = runtime.FuncForPC(reflect.ValueOf(recheckCall).Pointer()).Name()

// Rechecking reports whether its caller is running beneath a recheck of a
// property, on the same goroutine.
func Rechecking() bool {
	pcs := make([]uintptr, 64)
	for skip := 2; ; skip += len(pcs) {
		n := runtime.Callers(skip, pcs)
		if n == 0 {
			return false
		}
		frames := runtime.CallersFrames(pcs[:n])
		for {
			f, more := frames.Next()
			if f.Function == recheckCallName {
				return true
			}
			if !more {
				break
			}
		}
	}
}
