package prove

import (
	"fmt"
	"reflect"
	"slices"
	"time"
)

// checkSignature returns why ForAll can't take fv, called from package pkg, or
// nil if it can.
func checkSignature(fv reflect.Value, pkg string) error {
	if fv.Kind() != reflect.Func {
		return fmt.Errorf("property must be a function, got %T", fv.Interface())
	}
	ft := fv.Type()
	if ft.NumOut() > 1 || ft.NumOut() == 1 && ft.Out(0).Kind() != reflect.Bool {
		return fmt.Errorf("property must return a single bool, or nothing, got %v", ft)
	}
	if err := unsupportedParameter(ft, pkg); err != nil {
		return fmt.Errorf("property %w", err)
	}
	return nil
}

// unsupportedParameter returns why functions of type ft can't be given every
// input by a test in package pkg, or nil if they can.
func unsupportedParameter(ft reflect.Type, pkg string) error {
	if ft.IsVariadic() {
		return fmt.Errorf("must not be variadic, got %v", ft)
	}
	for i := range ft.NumIn() {
		if why := unsupportedInput(ft.In(i), pkg); why != "" {
			return fmt.Errorf("parameter %d is %v%s", i+1, ft.In(i), why)
		}
	}
	return nil
}

// unsupportedInput says why a property in package pkg can't take a parameter of
// type typ, worded to follow the type's name, or returns "" if it can. within
// has the types that typ is a part of.
func unsupportedInput(typ reflect.Type, pkg string, within ...reflect.Type) string {
	if slices.Contains(within, typ) {
		return ""
	}
	within = append(slices.Clone(within), typ)
	if isScalar(typ) || typ == reflect.TypeFor[error]() || typ == reflect.TypeFor[time.Time]() {
		return ""
	}
	parts, why, composite := partsOf(typ, pkg)
	switch {
	case why != "":
		return why
	case !composite:
		return "; only integers, floats, bools, strings, errors, times, and structs, arrays, slices, maps and pointers of them are supported"
	}
	for _, part := range parts {
		if why := unsupportedInput(part.typ, pkg, within...); why != "" {
			return fmt.Sprintf("%s%v%s", part.called, part.typ, why)
		}
	}
	return ""
}

func isScalar(typ reflect.Type) bool {
	switch typ.Kind() {
	case reflect.Bool,
		reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
		reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr,
		reflect.Float32, reflect.Float64,
		reflect.String:
		return true
	}
	return false
}

// part is a type that makes up another, and how a message calls it, such as
// ", whose elements are ".
type part struct {
	called string
	typ    reflect.Type
}

// partsOf returns the types typ is made up of, if it is a struct, pointer,
// array, slice or map. why says what makes it unsupported, whatever its parts.
func partsOf(typ reflect.Type, pkg string) (parts []part, why string, composite bool) {
	switch typ.Kind() {
	case reflect.Struct:
		for f := range typ.Fields() {
			if !f.IsExported() && f.PkgPath != pkg { // Given couldn't rule out values the package never makes
				return nil, fmt.Sprintf(", whose field %s is unexported in another package; take simpler parameters and build it in the property", f.Name), true
			}
			parts = append(parts, part{", whose field " + f.Name + " is ", f.Type})
		}
	case reflect.Pointer:
		parts = []part{{", which points at ", typ.Elem()}}
	case reflect.Array, reflect.Slice:
		parts = []part{{", whose elements are ", typ.Elem()}}
	case reflect.Map:
		if holdsReference(typ.Key()) {
			return nil, fmt.Sprintf(", whose keys are %v; keys can't hold pointers or errors", typ.Key()), true
		}
		parts = []part{{", whose keys are ", typ.Key()}, {", whose values are ", typ.Elem()}}
	default:
		return nil, "", false
	}
	return parts, "", true
}

// holdsReference reports whether typ is a pointer or interface, or a struct or
// array with one directly in it.
func holdsReference(typ reflect.Type) bool {
	switch typ.Kind() {
	case reflect.Pointer, reflect.Interface:
		return true
	case reflect.Array:
		return holdsReference(typ.Elem())
	case reflect.Struct:
		for field := range typ.Fields() {
			if holdsReference(field.Type) {
				return true
			}
		}
	}
	return false
}
