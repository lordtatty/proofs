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
// To limit which inputs a property covers, call Given at the top of it.
// It reads best with the validation your code already has:
//
//	func TestTotalIsPositiveForValidOrders(t *testing.T) {
//		proof.ForAll(t, func(qty, unitPrice int) bool {
//			proof.Given(pricing.ValidQty(qty))
//			proof.Given(pricing.ValidPrice(unitPrice))
//
//			return pricing.Total(qty, unitPrice) > 0
//		})
//	}
//
// ForAll reads through ValidQty and ValidPrice like any other code, so if
// someone loosens them later, the proof is checked again against the new
// rules. A guard clause that returns true for other inputs means the same
// thing as Given, if you prefer plain Go.
//
// Only part of Go can be proved so far: integers, bools, strings, structs,
// arrays, slices and pointers, and functions built from these. Anything else
// (maps, interfaces, floats, ...) fails the test with "cannot prove" and the
// reason, rather than passing without a proof.
package proof

import (
	"fmt"
	"reflect"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/lordtatty/go-proof/internal/locate"
	"github.com/lordtatty/go-proof/internal/solve"
	"github.com/lordtatty/go-proof/internal/symex"
	"github.com/lordtatty/go-proof/internal/term"
)

// ForAll proves that prop returns true for every possible input.
//
// prop must be a function returning a bool, written as a function literal or
// a named function. It can take any number of parameters, each an integer, a
// bool, a string, or a struct, array or slice of these. Struct fields must
// all be exported. Slices and strings are covered up to a maximum length (see
// MaxLength), and two slice parameters never share memory.
// It must not capture variables from the surrounding test.
//
// ForAll passes silently when the property is proved (go test -v shows
// "proved for all inputs"). Otherwise it marks t as failed, with one of:
//
//   - a counterexample: inputs for which prop returns false;
//   - a panic: inputs for which prop, or code it calls, panics, such as
//     dividing by zero, following a nil pointer or indexing out of range;
//   - "cannot prove", with the reason, such as code that isn't supported
//     yet, a loop that may run more times than ForAll unrolls it (see
//     MaxIterations), or a slice or string that may be too long
//     (see MaxLength).
func ForAll(t testing.TB, prop any, opts ...Option) {
	t.Helper()

	cfg := config{}
	for _, o := range opts {
		o(&cfg)
	}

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
	tr, err := symex.Translate(fn, symex.Options{MaxIterations: cfg.maxIterations, MaxLength: cfg.maxLength})
	if err != nil {
		t.Errorf("cannot prove: %v", err)
		return
	}

	// First: within the limits, is there an input that panics or makes the
	// property false?
	panics := anyOf(tr.Panics)
	pastLimit := anyOf(tr.Limits)
	tooLong := anyOf(tr.LongInputs)
	model, found := solution(tr, term.Not(tooLong), term.Not(pastLimit), term.Or(panics, term.Not(tr.Result)))
	if found {
		reportCounterexample(t, fv, tr, model)
		return
	}

	// Then: is there an input past the limits?
	if model, found := solution(tr, term.Not(tooLong), pastLimit); found {
		site := firing(tr.Limits, model)
		t.Errorf("cannot prove: %v: %s, for example with %s; %s", site.Pos, site.Reason, show(tr, fv, model), site.Remedy)
		return
	}
	if model, found := solution(tr, tooLong); found {
		site := firing(tr.LongInputs, model) // too long to show an example
		t.Errorf("cannot prove: %v: %s; %s", site.Pos, site.Reason, site.Remedy)
		return
	}

	// A proof that covers no inputs at all proves nothing, so say so.
	if _, covered := solution(tr); !covered {
		t.Errorf("cannot prove: the Given conditions can never all be true, so no input is covered")
		return
	}
	t.Logf("proved for all inputs")
}

// solution looks for inputs within the assumptions that make every one of
// conds true, giving a value to every variable, relevant or not.
func solution(tr *symex.Translation, conds ...*term.Term) (term.Env, bool) {
	model, found := solve.Check(append(conds, tr.Assumptions)...)
	if !found {
		return nil, false
	}
	for _, v := range tr.Vars {
		if _, set := model[v.Name()]; !set {
			model[v.Name()] = 0
		}
	}
	return model, true
}

// Option changes how ForAll works.
type Option func(*config)

type config struct {
	maxIterations int
	maxLength     int
}

// MaxLength sets how many elements ForAll gives each slice, and bytes each
// string, 8 by default. Longer ones aren't covered, and ForAll says so
// rather than passing.
func MaxLength(n int) Option {
	return func(c *config) { c.maxLength = n }
}

// MaxIterations sets how many times ForAll unrolls each loop, 16 by
// default. Inputs that would need more iterations aren't covered, and
// ForAll says so rather than passing. Larger limits cover more inputs but
// take longer to prove.
func MaxIterations(n int) Option {
	return func(c *config) { c.maxIterations = n }
}

// reportCounterexample fails t with inputs that break the property, after
// running the real property on them to confirm.
func reportCounterexample(t testing.TB, fv reflect.Value, tr *symex.Translation, model term.Env) {
	t.Helper()
	args := goArgs(tr, fv, model)
	inputs := show(tr, fv, model)
	returned, panicked := call(fv, args)

	site := firing(tr.Panics, model)
	confirmed := panicked == nil && !returned
	if site != nil {
		confirmed = panicked != nil
	}
	if guess := firing(tr.Guesses, model); !confirmed && guess != nil {
		t.Errorf("cannot prove: %v: %s, for example with %s; %s", guess.Pos, guess.Reason, inputs, guess.Remedy)
		return
	}
	if !confirmed {
		t.Errorf("proof: internal error: the solver claims %s breaks the property, but running it does not", inputs)
		return
	}
	if site != nil {
		t.Errorf("panics with %s: %s at %v", inputs, site.Reason, site.Pos)
		return
	}
	t.Errorf("counterexample: %s", inputs)
}

// call runs the property, catching any panic.
func call(fv reflect.Value, args []reflect.Value) (result bool, panicked any) {
	defer func() { panicked = recover() }()
	return fv.Call(args)[0].Bool(), nil
}

func goArgs(tr *symex.Translation, fv reflect.Value, model term.Env) []reflect.Value {
	args := make([]reflect.Value, len(tr.Params))
	for i, p := range tr.Params {
		args[i] = goValue(fv.Type().In(i), p, model)
	}
	return args
}

func show(tr *symex.Translation, fv reflect.Value, model term.Env) string {
	args := goArgs(tr, fv, model)
	parts := make([]string, len(args))
	for i, p := range tr.Params {
		parts[i] = p + " = " + shown(args[i])
	}
	return strings.Join(parts, ", ")
}

// shown formats v like %+v, but tells strings and nil slices apart from
// other text and empty slices.
func shown(v reflect.Value) string {
	var parts []string
	switch v.Kind() {
	case reflect.String:
		return strconv.Quote(v.String())
	case reflect.Struct:
		for i := range v.NumField() {
			parts = append(parts, v.Type().Field(i).Name+":"+shown(v.Field(i)))
		}
		return "{" + strings.Join(parts, " ") + "}"
	case reflect.Slice, reflect.Array:
		if v.Kind() == reflect.Slice && v.IsNil() {
			return "nil"
		}
		for i := range v.Len() {
			parts = append(parts, shown(v.Index(i)))
		}
		return "[" + strings.Join(parts, " ") + "]"
	}
	return fmt.Sprint(v)
}

// anyOf is true when any of the sites happens.
func anyOf(sites []symex.Site) *term.Term {
	result := term.False()
	for _, s := range sites {
		result = term.Or(result, s.When)
	}
	return result
}

// firing returns the first site that happens with the model's inputs.
func firing(sites []symex.Site, model term.Env) *symex.Site {
	for i := range sites {
		if term.Eval(sites[i].When, model) == 1 {
			return &sites[i]
		}
	}
	return nil
}

// Given limits a property to inputs where cond is true. Inputs that make
// cond false are left out of the proof rather than counted as failures.
//
// Call it inside the function given to ForAll, usually at the top. Outside
// a proof, and when ForAll re-runs a property to confirm a counterexample,
// it does nothing.
func Given(cond bool) {}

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
		if why := unsupportedInput(ft.In(i)); why != "" {
			return fmt.Errorf("property parameter %d is %v%s", i+1, ft.In(i), why)
		}
	}
	return nil
}

// unsupportedInput says why a property can't take a parameter of type typ,
// worded to follow the type's name, or returns "" if it can.
func unsupportedInput(typ reflect.Type) string {
	switch typ.Kind() {
	case reflect.Bool,
		reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
		reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr,
		reflect.String:
		return ""
	case reflect.Struct:
		for i := 0; i < typ.NumField(); i++ {
			f := typ.Field(i)
			if !f.IsExported() {
				return fmt.Sprintf(", whose field %s is unexported; take its fields as parameters and build it in the property", f.Name)
			}
			if why := unsupportedInput(f.Type); why != "" {
				return fmt.Sprintf(", whose field %s is %v%s", f.Name, f.Type, why)
			}
		}
		return ""
	case reflect.Array, reflect.Slice:
		if why := unsupportedInput(typ.Elem()); why != "" {
			return fmt.Sprintf(", whose elements are %v%s", typ.Elem(), why)
		}
		return ""
	}
	return "; only integers, bools, strings, and structs, arrays and slices of them are supported"
}

// goValue builds the Go value of type typ that the solver chose for the
// variable called name, or for a struct or array, for the variables of its
// parts, named as symex.Translation.Params says.
func goValue(typ reflect.Type, name string, model term.Env) reflect.Value {
	v := reflect.New(typ).Elem()
	switch typ.Kind() {
	case reflect.Struct:
		for i := 0; i < typ.NumField(); i++ {
			f := typ.Field(i)
			v.Field(i).Set(goValue(f.Type, name+"."+f.Name, model))
		}
	case reflect.Array, reflect.Slice:
		if typ.Kind() == reflect.Slice && model[name+"==nil"] == 0 {
			length := int(model["len("+name+")"])
			v.Set(reflect.MakeSlice(typ, length, length))
		}
		for i := 0; i < v.Len(); i++ {
			v.Index(i).Set(goValue(typ.Elem(), fmt.Sprintf("%s[%d]", name, i), model))
		}
	case reflect.String:
		bytes := make([]byte, model["len("+name+")"])
		for i := range bytes {
			bytes[i] = byte(model[fmt.Sprintf("%s[%d]", name, i)])
		}
		v.SetString(string(bytes))
	case reflect.Bool:
		v.SetBool(model[name] == 1)
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		v.SetInt(term.Signed(model[name], typ.Bits()))
	default:
		v.SetUint(model[name])
	}
	return v
}
