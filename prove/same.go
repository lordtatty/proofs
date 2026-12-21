package prove

import (
	"fmt"
	"math"
	"reflect"
	"runtime"
	"testing"

	"github.com/lordtatty/proofs/internal/locate"
	"github.com/lordtatty/proofs/internal/symex"
)

// Same proves that f and g return the same results for every possible input,
// such as an old version of a function and its replacement:
//
//	prove.Same(t, total, totalFaster)
//
// f and g must be functions of the same type. They can take what a property
// given to ForAll can, and must return integers, floats, bools, strings, or
// structs or arrays of these. Results are compared with ==, except that two
// NaNs count as the same. An input that makes either of them panic fails the
// test.
//
// f and g each get their own copy of the input. If they change it, those
// changes aren't compared. To compare anything else, or to leave some inputs
// out, use ForAll.
func Same(t testing.TB, f, g any, opts ...Option) {
	t.Helper()

	fv, gv := reflect.ValueOf(f), reflect.ValueOf(g)
	if err := whyNotComparable(fv, gv); err != nil {
		t.Fatalf("prove.Same: %v", err)
		return
	}
	_, file, line, ok := runtime.Caller(1)
	if !ok {
		t.Fatalf("prove.Same: cannot find the calling test")
		return
	}
	report(t, file, verdictOn(agreement(fv, gv), configured(opts), func(finder *locate.Finder) (translator, error) {
		first, second, err := finder.Pair(file, line)
		return func(limits symex.Options) (*symex.Translation, error) {
			return symex.TranslateSame(first, second, limits)
		}, err
	}))
}

// whyNotComparable returns why Same can't take f and g, or nil if it can.
func whyNotComparable(f, g reflect.Value) error {
	if f.Kind() != reflect.Func || g.Kind() != reflect.Func {
		return fmt.Errorf("needs two functions, got %v and %v", typeName(f), typeName(g))
	}
	typ := f.Type()
	if typ != g.Type() {
		return fmt.Errorf("needs functions of the same type, got %v and %v", typ, g.Type())
	}
	if typ.NumOut() == 0 {
		return fmt.Errorf("needs functions that return something, got %v", typ)
	}
	for out := range typ.Outs() {
		if !isPlainData(out) {
			return fmt.Errorf("can't compare results of type %v; use ForAll and compare them there", out)
		}
	}
	return unsupportedParameter(typ)
}

func typeName(v reflect.Value) string {
	if !v.IsValid() {
		return "<nil>"
	}
	return v.Type().String()
}

// isPlainData reports whether typ holds only integers, floats, bools and strings,
// so that == compares all there is to it.
func isPlainData(typ reflect.Type) bool {
	switch typ.Kind() {
	case reflect.Struct:
		for i := range typ.NumField() {
			if !isPlainData(typ.Field(i).Type) {
				return false
			}
		}
		return true
	case reflect.Array:
		return isPlainData(typ.Elem())
	case reflect.Slice, reflect.Map:
		return false
	}
	return unsupportedInput(typ) == ""
}

// agreement returns the property that f and g return the same results.
func agreement(f, g reflect.Value) reflect.Value {
	var in []reflect.Type
	for p := range f.Type().Ins() {
		in = append(in, p)
	}
	typ := reflect.FuncOf(in, []reflect.Type{reflect.TypeFor[bool]()}, false)
	return reflect.MakeFunc(typ, func(args []reflect.Value) []reflect.Value {
		var copied []reflect.Value
		for _, arg := range args {
			copied = append(copied, deepCopy(arg))
		}
		first, second := f.Call(args), g.Call(copied)
		same := true
		for i := range first {
			same = same && agree(first[i], second[i])
		}
		return []reflect.Value{reflect.ValueOf(same)}
	})
}

// agree reports whether a == b for two results, except that a NaN agrees with
// any other.
func agree(a, b reflect.Value) bool {
	switch a.Kind() {
	case reflect.Struct:
		for i := range a.NumField() {
			if a.Type().Field(i).Name != "_" && !agree(a.Field(i), b.Field(i)) {
				return false
			}
		}
		return true
	case reflect.Array:
		for i := range a.Len() {
			if !agree(a.Index(i), b.Index(i)) {
				return false
			}
		}
		return true
	case reflect.Float32, reflect.Float64:
		return a.Float() == b.Float() || math.IsNaN(a.Float()) && math.IsNaN(b.Float())
	}
	return a.Equal(b)
}

// deepCopy returns a copy of v, an input, that shares no memory with it.
func deepCopy(v reflect.Value) reflect.Value {
	c := reflect.New(v.Type()).Elem()
	c.Set(v)
	switch v.Kind() {
	case reflect.Struct:
		for i := range v.NumField() {
			c.Field(i).Set(deepCopy(v.Field(i)))
		}
	case reflect.Array, reflect.Slice:
		if v.Kind() == reflect.Slice && !v.IsNil() {
			c.Set(reflect.MakeSlice(v.Type(), v.Len(), v.Len()))
		}
		for i := range v.Len() {
			c.Index(i).Set(deepCopy(v.Index(i)))
		}
	case reflect.Map:
		if !v.IsNil() {
			c.Set(reflect.MakeMap(v.Type()))
			for key, val := range v.Seq2() {
				c.SetMapIndex(key, deepCopy(val))
			}
		}
	}
	return c
}
