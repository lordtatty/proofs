package verdict

import (
	"reflect"
	"slices"
	"time"
)

// takesLength reports whether MaxLength limits any parameter of a function of
// type ft, and if text is false, whether it does when MaxTextLength is set too.
func takesLength(ft reflect.Type, text bool) bool {
	for in := range ft.Ins() {
		if hasLength(in, text) {
			return true
		}
	}
	return false
}

// hasLength is takesLength for inputs of type typ, which unsupportedInput
// allows. within has the types that typ is a part of.
func hasLength(typ reflect.Type, text bool, within ...reflect.Type) bool {
	switch {
	case typ == reflect.TypeFor[time.Time]():
		return false
	case slices.Contains(within, typ):
		return true
	}
	switch typ.Kind() {
	case reflect.String:
		return text
	case reflect.Slice, reflect.Map:
		return true
	case reflect.Pointer, reflect.Array:
		return hasLength(typ.Elem(), text, append(slices.Clone(within), typ)...)
	case reflect.Struct:
		for field := range typ.Fields() {
			if hasLength(field.Type, text, append(slices.Clone(within), typ)...) {
				return true
			}
		}
	}
	return false
}

// takesNested reports whether a function of type ft has a parameter of a type
// that contains itself by way of a slice or map.
func takesNested(ft reflect.Type) bool {
	for in := range ft.Ins() {
		if holdsNested(in) {
			return true
		}
	}
	return false
}

// holdsNested reports whether typ is or leads to a type that contains itself by
// way of a slice or map. within has the types that typ is a part of.
func holdsNested(typ reflect.Type, within ...reflect.Type) bool {
	if i := slices.Index(within, typ); i >= 0 {
		return slices.ContainsFunc(within[i:], func(t reflect.Type) bool { return t.Kind() == reflect.Slice || t.Kind() == reflect.Map })
	}
	within = append(slices.Clone(within), typ)
	switch typ.Kind() {
	case reflect.Slice, reflect.Map, reflect.Pointer, reflect.Array:
		return holdsNested(typ.Elem(), within...)
	case reflect.Struct:
		for field := range typ.Fields() {
			if holdsNested(field.Type, within...) {
				return true
			}
		}
	}
	return false
}
