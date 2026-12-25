package prove

import (
	"fmt"
	"reflect"
)

// checkSignature returns why ForAll can't take fv, or nil if it can.
func checkSignature(fv reflect.Value) error {
	if fv.Kind() != reflect.Func {
		return fmt.Errorf("property must be a function, got %T", fv.Interface())
	}
	ft := fv.Type()
	if ft.NumOut() > 1 || ft.NumOut() == 1 && ft.Out(0).Kind() != reflect.Bool {
		return fmt.Errorf("property must return a single bool, or nothing, got %v", ft)
	}
	if err := unsupportedParameter(ft); err != nil {
		return fmt.Errorf("property %w", err)
	}
	return nil
}

// unsupportedParameter returns why functions of type ft can't be given every
// input, or nil if they can.
func unsupportedParameter(ft reflect.Type) error {
	if ft.IsVariadic() {
		return fmt.Errorf("must not be variadic, got %v", ft)
	}
	for i := range ft.NumIn() {
		if why := unsupportedInput(ft.In(i)); why != "" {
			return fmt.Errorf("parameter %d is %v%s", i+1, ft.In(i), why)
		}
	}
	return nil
}

// unsupportedInput says why a property can't take a parameter of type typ, worded to
// follow the type's name, or returns "" if it can. As part of another input, any type
// will do: the proof only fails if the code looks at one that it doesn't cover.
func unsupportedInput(typ reflect.Type) string {
	switch typ.Kind() {
	case reflect.Chan, reflect.Complex64, reflect.Complex128, reflect.UnsafePointer:
		return "; an input can't be a channel, complex number or unsafe.Pointer by itself"
	case reflect.Map:
		if holdsReference(typ.Key()) {
			return fmt.Sprintf(", whose keys are %v; keys can't hold pointers or interfaces", typ.Key())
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
