package verdict

import (
	"reflect"

	"github.com/lordtatty/proofs/internal/symex"
)

var errorType = reflect.TypeFor[error]()

// junkVar is 1 in a model to fill what a proof can't see with junk, so that running
// the code shows it if the proof was wrong to think that nothing looks there.
const junkVar = "junk"

// setUnseen sets v from in, which is unseen. An interface that isn't nil holds
// something whose methods all panic, and so does a function that isn't nil.
func (b builder) setUnseen(v reflect.Value, in symex.Input) {
	switch {
	case in.IsNil == nil:
		if b.model[junkVar] == 1 {
			fillWithJunk(v, 2)
		}
	case b.is(in.IsNil):
	case v.Kind() == reflect.Func:
		v.Set(reflect.MakeFunc(v.Type(), func([]reflect.Value) []reflect.Value {
			panic("a function that is an input was called")
		}))
	case isSealed(v.Type()):
		*b.isMissing = true
	default:
		holds := reflect.StructOf([]reflect.StructField{{Name: "Unseen", Type: v.Type(), Anonymous: true}})
		v.Set(reflect.Zero(holds))
	}
}

// isSealed reports whether typ is an interface with unexported methods, so that only
// its own package can make something for it to hold.
func isSealed(typ reflect.Type) bool {
	if typ.Kind() != reflect.Interface {
		return false
	}
	for m := range typ.Methods() {
		if !m.IsExported() {
			return true
		}
	}
	return false
}

// fillWithJunk sets v, and what it leads to for depth more pointers and slices, to
// something other than zero where that can't harm the garbage collector.
func fillWithJunk(v reflect.Value, depth int) {
	switch v.Kind() {
	case reflect.Struct:
		for i := range v.NumField() { //nolint:modernize // what Fields gives can't be set
			fillWithJunk(Settable(v.Field(i)), depth)
		}
	case reflect.Array:
		for i := range v.Len() {
			fillWithJunk(v.Index(i), depth)
		}
	case reflect.Pointer:
		if depth > 0 {
			v.Set(reflect.New(v.Type().Elem()))
			fillWithJunk(v.Elem(), depth-1)
		}
	case reflect.Slice:
		if depth > 0 {
			v.Set(reflect.MakeSlice(v.Type(), 1, 2))
			fillWithJunk(v.Index(0), depth-1)
		}
	case reflect.String:
		v.SetString("junk")
	case reflect.Bool:
		v.SetBool(true)
	case reflect.Complex64, reflect.Complex128:
		v.SetComplex(7)
	default:
		if seven := reflect.ValueOf(7); seven.CanConvert(v.Type()) && v.Kind() != reflect.Interface {
			v.Set(seven.Convert(v.Type()))
		}
	}
}

// shownUnseen formats v, an interface or function that a proof doesn't look inside.
func shownUnseen(v reflect.Value) string {
	switch {
	case v.IsNil():
		return "nil"
	case v.Kind() == reflect.Interface && v.NumMethod() == 0:
		return "some value"
	case v.Type().Name() == "" && v.Kind() == reflect.Func:
		return "some func"
	}
	return "some " + v.Type().String()
}

// fillUnseen is fill for what a proof can't see.
func (s *smallInputs) fillUnseen(typ reflect.Type, in symex.Input) {
	switch {
	case in.IsNil == nil:
		s.hidesAny = true
	case isSealed(typ):
		s.env[in.IsNil.Name()] = 1
	default:
		s.isNil(in)
	}
}

// leadsTo returns typ and every type that a value of it is made up of or leads to,
// as far as a proof in package pkg sees.
func leadsTo(typ reflect.Type, pkg string) map[reflect.Type]bool {
	found := map[reflect.Type]bool{}
	var look func(typ reflect.Type)
	look = func(typ reflect.Type) {
		if found[typ] {
			return
		}
		found[typ] = true
		for _, part := range partTypes(typ, pkg) {
			look(part)
		}
	}
	look(typ)
	return found
}

// partTypes returns the types that typ is made up of or leads to directly, other than
// the keys of a map.
func partTypes(typ reflect.Type, pkg string) []reflect.Type {
	if typ == timeType || isZonePointer(typ) {
		return nil
	}
	switch typ.Kind() {
	case reflect.Pointer, reflect.Array, reflect.Slice, reflect.Map:
		return []reflect.Type{typ.Elem()}
	case reflect.Struct:
		var parts []reflect.Type
		for f := range typ.Fields() {
			if f.IsExported() || f.PkgPath == pkg {
				parts = append(parts, f.Type)
			}
		}
		return parts
	}
	return nil
}
