// Package proof proves properties of Go code from ordinary tests.
//
// A property is a plain Go function that returns true when things are
// right:
//
//	func TestAbsNeverNegative(t *testing.T) {
//		proof.ForAll(t, func(x int) bool {
//			return Abs(x) >= 0
//		})
//	}
//
// ForAll does not try sample inputs. It reads the property's source code
// (and the code it calls), turns it into a logic formula that covers every
// possible input at once, and asks a built-in solver whether any input
// makes the property false. If none does, the property is proved and the
// test passes. If one does, the test fails and shows it:
//
//	abs_test.go:10: counterexample: x = -9223372036854775808
//
// Integers behave exactly as they do in Go, overflow included, and int is
// assumed to be 64 bits.
//
// To limit which inputs a property covers, call Assume at the top of it:
//
//	proof.ForAll(t, func(qty, unitPrice int) bool {
//		proof.Assume(qty > 0 && qty <= 1_000_000)
//		proof.Assume(unitPrice > 0 && unitPrice <= 1_000_000_000)
//		return pricing.Total(qty, unitPrice) > 0
//	})
//
// A guard clause that returns true for out-of-range inputs means the same
// thing, if you prefer plain Go.
//
// Only a small part of Go can be proved so far: integer and boolean
// parameters, + - * and comparisons, if/else, && and ||, and calls to other
// such functions in the same module. Anything else (loops, division,
// slices, ...) fails the test with "cannot prove" and the reason, rather
// than passing without a proof.
package proof

import (
	"fmt"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/lordtatty/go-proof/internal/locate"
	"github.com/lordtatty/go-proof/internal/solve"
	"github.com/lordtatty/go-proof/internal/symex"
	"github.com/lordtatty/go-proof/internal/term"
)

// ForAll proves that prop returns true for every possible input.
//
// prop must be a function taking any number of integer or bool parameters
// and returning a bool, written as a function literal or a named function.
// It must not capture variables from the surrounding test.
//
// ForAll passes silently when the property is proved (go test -v shows
// "proved for all inputs"). Otherwise it marks t as failed, with either a
// counterexample or the reason the property could not be proved.
func ForAll(t testing.TB, prop any) {
	t.Helper()

	fv := reflect.ValueOf(prop)
	if err := checkSignature(fv); err != nil {
		t.Fatalf("proof.ForAll: %v", err)
		return
	}

	_, file, line, ok := runtime.Caller(1)
	if !ok {
		t.Fatalf("proof.ForAll: cannot find the calling test")
		return
	}

	fn, err := locate.Property(file, line)
	if err != nil {
		t.Errorf("cannot prove: %v", err)
		return
	}
	tr, err := symex.Translate(fn)
	if err != nil {
		t.Errorf("cannot prove: %v", err)
		return
	}

	model, found := solve.Check(tr.Assumptions, term.Not(tr.Result))
	if !found {
		// A proof that covers no inputs at all proves nothing, so say so.
		if _, covered := solve.Check(tr.Assumptions); !covered {
			t.Errorf("cannot prove: the assumptions can never all be true, so no input is covered")
			return
		}
		t.Logf("proved for all inputs")
		return
	}

	// Double-check the counterexample by running the real property on it.
	// The solver says it returns false; if Go disagrees, that's our bug.
	args := make([]reflect.Value, len(tr.Params))
	shown := make([]string, len(tr.Params))
	for i, p := range tr.Params {
		args[i] = goValue(fv.Type().In(i), model[p.Name()])
		shown[i] = fmt.Sprintf("%s = %v", p.Name(), args[i])
	}
	if fv.Call(args)[0].Bool() {
		t.Errorf("proof: internal error: the solver claims %s breaks the property, but running it returns true",
			strings.Join(shown, ", "))
		return
	}
	t.Errorf("counterexample: %s", strings.Join(shown, ", "))
}

// Assume limits a property to inputs where cond is true. Inputs that make
// cond false are left out of the proof rather than counted as failures.
//
// Call it inside the function given to ForAll, usually at the top. Outside
// a proof, and when ForAll re-runs a property to confirm a counterexample,
// it does nothing.
func Assume(cond bool) {}

func checkSignature(fv reflect.Value) error {
	if fv.Kind() != reflect.Func {
		return fmt.Errorf("property must be a function, got %T", fv.Interface())
	}
	ft := fv.Type()
	if ft.NumOut() != 1 || ft.Out(0).Kind() != reflect.Bool {
		return fmt.Errorf("property must return a single bool, got %v", ft)
	}
	if ft.IsVariadic() {
		return fmt.Errorf("property must not be variadic, got %v", ft)
	}
	for i := 0; i < ft.NumIn(); i++ {
		switch ft.In(i).Kind() {
		case reflect.Bool,
			reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
			reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		default:
			return fmt.Errorf("property parameter %d is %v; only integers and bools are supported", i+1, ft.In(i))
		}
	}
	return nil
}

// goValue turns a solver value (raw bits) into a Go value of type typ.
func goValue(typ reflect.Type, bits uint64) reflect.Value {
	v := reflect.New(typ).Elem()
	switch typ.Kind() {
	case reflect.Bool:
		v.SetBool(bits == 1)
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		v.SetInt(term.Signed(bits, typ.Bits()))
	default:
		v.SetUint(bits)
	}
	return v
}
