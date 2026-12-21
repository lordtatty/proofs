package verdict

import (
	"fmt"
	"reflect"
	"strconv"
	"strings"

	"github.com/lordtatty/go-proof/internal/symex"
	"github.com/lordtatty/go-proof/internal/term"
)

// goArgs builds the arguments for prop that the solver chose.
func goArgs(tr *symex.Translation, prop reflect.Value, model term.Env) []reflect.Value {
	args := make([]reflect.Value, len(tr.Params))
	for i, p := range tr.Params {
		args[i] = goValue(prop.Type().In(i), p, model)
	}
	return args
}

// described lists each parameter's name and value.
func described(params []string, args []reflect.Value) string {
	parts := make([]string, len(args))
	for i, p := range params {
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
