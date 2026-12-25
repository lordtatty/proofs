package verdict

import "reflect"

// takesLength reports whether MaxLength limits any parameter of a function of
// type ft, for a proof in package pkg, and if text is false, whether it does when
// MaxTextLength is set too.
func takesLength(ft reflect.Type, pkg string, text bool) bool {
	return takesAny(ft, pkg, func(typ reflect.Type) bool {
		switch typ.Kind() {
		case reflect.String:
			return text
		case reflect.Slice, reflect.Map:
			return true
		}
		return leadsBack(typ, pkg)
	})
}

// takesNested reports whether a function of type ft has a parameter of a type
// that contains itself by way of a slice or map, for a proof in package pkg.
func takesNested(ft reflect.Type, pkg string) bool {
	return takesAny(ft, pkg, func(typ reflect.Type) bool {
		return (typ.Kind() == reflect.Slice || typ.Kind() == reflect.Map) && leadsBack(typ, pkg)
	})
}

// takesAny reports whether is holds for any type that a parameter of a function of
// type ft leads to.
func takesAny(ft reflect.Type, pkg string, is func(reflect.Type) bool) bool {
	for in := range ft.Ins() {
		for typ := range leadsTo(in, pkg) {
			if is(typ) {
				return true
			}
		}
	}
	return false
}

// leadsBack reports whether typ contains itself.
func leadsBack(typ reflect.Type, pkg string) bool {
	for _, part := range partTypes(typ, pkg) {
		if leadsTo(part, pkg)[typ] {
			return true
		}
	}
	return false
}
