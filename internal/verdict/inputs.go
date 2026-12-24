package verdict

import (
	"errors"
	"fmt"
	"math"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// goArgs builds the arguments for prop that the solver chose.
func goArgs(tr *symex.Translation, prop reflect.Value, model term.Env) []reflect.Value {
	args := make([]reflect.Value, len(tr.Params))
	b := builder{model: model, pointers: map[string]reflect.Value{}, zones: map[string]*time.Location{
		symex.UTCZone: time.UTC, symex.LocalZone: time.Local,
	}}
	for i, p := range tr.Params {
		args[i] = b.value(prop.Type().In(i), p)
	}
	return args
}

// described lists each parameter's name and value.
func described(params []symex.Input, args []reflect.Value) string {
	parts := make([]string, len(args))
	s := shower{names: map[any]string{}}
	for i, p := range params {
		parts[i] = p.Name + " = " + s.shown(p.Name, args[i])
	}
	return strings.Join(parts, ", ")
}

// shower shows values. It shows a pointer it has met before by its name, to
// make clear that the two are equal.
type shower struct{ names map[any]string }

// shown formats v like %+v, but tells strings apart from other text, and nil
// slices and maps from empty ones. It leaves out fields that are zero, as Go
// code does. name is what to call v.
func (s shower) shown(name string, v reflect.Value) string {
	if v.Type() == timeType {
		return shownTime(v)
	}
	switch v.Kind() {
	case reflect.String:
		return strconv.Quote(v.String())
	case reflect.Struct:
		var fields []string
		for i := range v.NumField() {
			if isZero(v.Field(i)) {
				continue
			}
			field := v.Type().Field(i).Name
			fields = append(fields, field+":"+s.shown(name+"."+field, v.Field(i)))
		}
		return "{" + strings.Join(fields, " ") + "}"
	case reflect.Slice, reflect.Array:
		if v.Kind() == reflect.Slice && v.IsNil() {
			return "nil"
		}
		var elems []string
		for i := range v.Len() {
			elems = append(elems, s.shown(fmt.Sprintf("%s[%d]", name, i), v.Index(i)))
		}
		return "[" + strings.Join(elems, " ") + "]"
	case reflect.Pointer:
		return s.shownPointer(name, v)
	case reflect.Interface:
		if v.IsNil() {
			return "nil"
		}
		return "errors.New(" + strconv.Quote(v.Elem().Elem().Field(0).String()) + ")"
	case reflect.Map:
		return s.shownMap(name, v)
	}
	return fmt.Sprint(v)
}

// isZero is v.IsZero(), but for -0, which that may take for 0.
func isZero(v reflect.Value) bool {
	switch v.Kind() {
	case reflect.Float32, reflect.Float64:
		return v.Float() == 0 && !math.Signbit(v.Float())
	case reflect.Struct:
		for _, field := range v.Fields() {
			if !isZero(field) {
				return false
			}
		}
		return true
	case reflect.Array:
		for i := range v.Len() {
			if !isZero(v.Index(i)) {
				return false
			}
		}
		return true
	}
	return v.IsZero()
}

// shownPointer is shown for a pointer: by the name of an earlier one equal
// to it, if there is one.
func (s shower) shownPointer(name string, v reflect.Value) string {
	if v.IsNil() {
		return "nil"
	}
	if v.Elem().Type().Size() > 0 { // others may be equal by chance
		if known, ok := s.names[v.UnsafePointer()]; ok {
			return known
		}
		s.names[v.UnsafePointer()] = name
	}
	switch v.Elem().Kind() {
	case reflect.Struct:
	case reflect.Array, reflect.Slice, reflect.Map:
		name = "(*" + name + ")" // as *name[0] is what name[0] points at
	default:
		name = "*" + name
	}
	return "&" + s.shown(name, v.Elem())
}

// shownMap is shown for a map, its entries sorted.
func (s shower) shownMap(name string, v reflect.Value) string {
	if v.IsNil() {
		return "nil"
	}
	var entries []string
	for key, val := range v.Seq2() {
		shownKey := s.shown("", key)
		entries = append(entries, shownKey+":"+s.shown(name+"["+shownKey+"]", val))
	}
	slices.Sort(entries)
	return "map[" + strings.Join(entries, " ") + "]"
}

// builder builds the Go values that the solver chose.
type builder struct {
	model    term.Env
	pointers map[string]reflect.Value  // those built so far, by name
	zones    map[string]*time.Location // likewise, and those Go has
}

// value builds the Go value of type typ that in describes.
func (b builder) value(typ reflect.Type, in symex.Input) reflect.Value {
	v := reflect.New(typ).Elem()
	if typ == timeType {
		b.setTime(v, in)
		return v
	}
	if !b.setComposite(v, in) {
		b.setScalar(v, in)
	}
	return v
}

// setComposite sets v from in if it is a struct, pointer, interface, array,
// slice or map, and reports whether it was.
func (b builder) setComposite(v reflect.Value, in symex.Input) bool {
	model, typ := b.model, v.Type()
	isNil := in.IsNil != nil && term.Eval(in.IsNil, model) == 1
	switch typ.Kind() {
	case reflect.Struct:
		for i := range v.NumField() {
			Settable(v.Field(i)).Set(b.value(typ.Field(i).Type, in.Parts[i]))
		}
	case reflect.Pointer:
		if !isNil {
			v.Set(b.pointee(typ.Elem(), in))
			b.pointers[in.Name] = v
		}
	case reflect.Interface: // an error
		if !isNil {
			text := b.value(reflect.TypeFor[string](), in.Parts[0]).String()
			v.Set(reflect.ValueOf(errors.New(text)))
		}
	case reflect.Array, reflect.Slice:
		if typ.Kind() == reflect.Slice && !isNil {
			length := int(term.Eval(in.Len, model))
			v.Set(reflect.MakeSlice(typ, length, length))
		}
		for i := range v.Len() {
			v.Index(i).Set(b.value(typ.Elem(), in.Parts[i]))
		}
	case reflect.Map:
		if !isNil {
			v.Set(reflect.MakeMap(typ))
			for i := range int(term.Eval(in.Len, model)) {
				v.SetMapIndex(b.value(typ.Key(), in.Keys[i]), b.value(typ.Elem(), in.Parts[i]))
			}
		}
	default:
		return false
	}
	return true
}

// setScalar sets v, a string, bool, integer or float, from in.
func (b builder) setScalar(v reflect.Value, in symex.Input) {
	model, typ := b.model, v.Type()
	switch typ.Kind() {
	case reflect.String:
		bytes := make([]byte, term.Eval(in.Len, model))
		for i := range bytes {
			bytes[i] = byte(term.Eval(in.Parts[i].Var, model))
		}
		v.SetString(string(bytes))
	case reflect.Bool:
		v.SetBool(term.Eval(in.Var, model) == 1)
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		v.SetInt(term.Signed(term.Eval(in.Var, model), typ.Bits()))
	case reflect.Float32:
		v.SetFloat(float64(math.Float32frombits(uint32(term.Eval(in.Var, model)))))
	case reflect.Float64:
		v.SetFloat(math.Float64frombits(term.Eval(in.Var, model)))
	default:
		v.SetUint(term.Eval(in.Var, model))
	}
}

// Settable returns field, which must be addressable, in a form that can be set
// even if it is unexported.
func Settable(field reflect.Value) reflect.Value {
	return reflect.NewAt(field.Type(), field.Addr().UnsafePointer()).Elem()
}

// pointee returns the pointer that in describes, which isn't nil, to a
// variable of type elem.
func (b builder) pointee(elem reflect.Type, in symex.Input) reflect.Value {
	for _, same := range slices.Backward(in.SameAs) {
		if term.Eval(same.When, b.model) == 1 {
			return b.pointers[same.Name].Convert(reflect.PointerTo(elem))
		}
	}
	made := reflect.New(elem)
	b.pointers[in.Name] = made // what it points at may lead back to it
	made.Elem().Set(b.value(elem, in.Parts[0]))
	return made
}
