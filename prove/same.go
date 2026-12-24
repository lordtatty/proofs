package prove

import (
	"errors"
	"fmt"
	"math"
	"reflect"
	"runtime"
	"slices"
	"testing"
	"unsafe"

	"github.com/lordtatty/proofs/internal/locate"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/verdict"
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
	pc, file, line, ok := runtime.Caller(1)
	if !ok {
		t.Fatalf("prove.Same: cannot find the calling test")
		return
	}
	if err := whyNotComparable(fv, gv, packageOf(pc)); err != nil {
		t.Fatalf("prove.Same: %v", err)
		return
	}
	report(t, file, verdictOn(agreement(fv, gv), configured(t, opts), func(finder *locate.Finder) (verdict.Translator, error) {
		first, second, err := finder.Pair(file, line)
		if err == nil {
			err = errors.Join(locate.Confirm(first, fv), locate.Confirm(second, gv))
		}
		return func(limits symex.Options) (*symex.Translation, error) {
			return symex.TranslateSame(first, second, limits)
		}, err
	}))
}

// whyNotComparable returns why Same can't take f and g, called from package
// pkg, or nil if it can.
func whyNotComparable(f, g reflect.Value, pkg string) error {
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
	return unsupportedParameter(typ, pkg)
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
		for field := range typ.Fields() {
			if !isPlainData(field.Type) {
				return false
			}
		}
		return true
	case reflect.Array:
		return isPlainData(typ.Elem())
	case reflect.Slice, reflect.Map, reflect.Pointer, reflect.Interface:
		return false
	}
	return unsupportedInput(typ, "") == ""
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
		var copies copier
		for _, arg := range args {
			copies.find(arg)
		}
		for _, arg := range args {
			copied = append(copied, copies.of(arg))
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

// copier copies inputs. Pointers that are equal, or that point inside something
// else in the inputs, do so in the copy too.
type copier struct{ blocks []block }

// block is memory that a pointer or slice in the inputs leads to: count
// variables in a row.
type block struct {
	from  unsafe.Pointer
	size  uintptr
	typ   reflect.Type // of each variable
	count int
	to    reflect.Value // a slice of the copies, once there are any
}

// find adds every block that v leads to, except those inside others.
func (c *copier) find(v reflect.Value) {
	switch v.Kind() {
	case reflect.Struct:
		for _, field := range v.Fields() {
			c.find(field)
		}
	case reflect.Array:
		for i := range v.Len() {
			c.find(v.Index(i))
		}
	case reflect.Slice:
		if v.Len() > 0 && c.add(v.Index(0), v.Len()) {
			for i := range v.Len() {
				c.find(v.Index(i))
			}
		}
	case reflect.Pointer:
		if !v.IsNil() && c.add(v.Elem(), 1) {
			c.find(v.Elem())
		}
	case reflect.Map:
		for _, val := range v.Seq2() {
			c.find(val)
		}
	}
}

// add adds the count variables that start with first, and reports whether they
// weren't all in some block already.
func (c *copier) add(first reflect.Value, count int) bool {
	b := block{from: first.Addr().UnsafePointer(), size: first.Type().Size() * uintptr(count), typ: first.Type(), count: count}
	if slices.ContainsFunc(c.blocks, func(known block) bool { return known.holds(b.from, b.size) }) {
		return false
	}
	c.blocks = slices.DeleteFunc(c.blocks, func(known block) bool { return b.holds(known.from, known.size) })
	c.blocks = append(c.blocks, b)
	return true
}

// holds reports whether b has all of the size bytes at from.
func (b block) holds(from unsafe.Pointer, size uintptr) bool {
	return uintptr(from) >= uintptr(b.from) && uintptr(from)+size <= uintptr(b.from)+b.size
}

// at returns the copy of the variable of type typ at from, which is in a block.
func (c *copier) at(from unsafe.Pointer, typ reflect.Type) reflect.Value {
	i := slices.IndexFunc(c.blocks, func(b block) bool { return b.holds(from, typ.Size()) })
	b := &c.blocks[i]
	if !b.to.IsValid() {
		b.to = reflect.MakeSlice(reflect.SliceOf(b.typ), b.count, b.count)
		of := reflect.SliceAt(b.typ, b.from, b.count)
		for i := range b.count {
			b.to.Index(i).Set(c.of(of.Index(i)))
		}
	}
	offset := uintptr(from) - uintptr(b.from)
	return reflect.NewAt(typ, unsafe.Add(b.to.UnsafePointer(), offset))
}

// of returns a copy of v that shares no memory with it.
func (c *copier) of(v reflect.Value) reflect.Value {
	copied := reflect.New(v.Type()).Elem()
	copied.Set(v)
	switch v.Kind() {
	case reflect.Struct:
		for i := range v.NumField() {
			field := verdict.Settable(copied.Field(i))
			field.Set(c.of(field))
		}
	case reflect.Array:
		for i := range v.Len() {
			copied.Index(i).Set(c.of(v.Index(i)))
		}
	case reflect.Slice:
		switch {
		case v.IsNil():
		case v.Len() == 0:
			copied.Set(reflect.MakeSlice(v.Type(), 0, 0))
		default:
			first := c.at(v.UnsafePointer(), v.Type().Elem())
			copied.Set(reflect.SliceAt(v.Type().Elem(), first.UnsafePointer(), v.Len()).Convert(v.Type()))
		}
	case reflect.Pointer:
		if !v.IsNil() {
			copied.Set(c.at(v.UnsafePointer(), v.Type().Elem()).Convert(v.Type()))
		}
	case reflect.Map:
		if !v.IsNil() {
			copied.Set(reflect.MakeMap(v.Type()))
			for key, val := range v.Seq2() {
				copied.SetMapIndex(key, c.of(val))
			}
		}
	}
	return copied
}
