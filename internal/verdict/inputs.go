package verdict

import (
	"fmt"
	"math"
	"reflect"
	"slices"
	"strconv"
	"strings"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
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
func described(params []symex.Input, args []reflect.Value) string {
	parts := make([]string, len(args))
	for i, p := range params {
		parts[i] = p.Name + " = " + shown(args[i])
	}
	return strings.Join(parts, ", ")
}

// shown formats v like %+v, but tells strings apart from other text, and nil
// slices and maps from empty ones.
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
	case reflect.Map:
		if v.IsNil() {
			return "nil"
		}
		for key, val := range v.Seq2() {
			parts = append(parts, shown(key)+":"+shown(val))
		}
		slices.Sort(parts)
		return "map[" + strings.Join(parts, " ") + "]"
	}
	return fmt.Sprint(v)
}

// goValue builds the Go value of type typ that the solver chose for in.
func goValue(typ reflect.Type, in symex.Input, model term.Env) reflect.Value {
	v := reflect.New(typ).Elem()
	switch typ.Kind() {
	case reflect.Struct:
		for i := range v.NumField() {
			v.Field(i).Set(goValue(typ.Field(i).Type, in.Parts[i], model))
		}
	case reflect.Array, reflect.Slice:
		if typ.Kind() == reflect.Slice && term.Eval(in.IsNil, model) == 0 {
			length := int(term.Eval(in.Len, model))
			v.Set(reflect.MakeSlice(typ, length, length))
		}
		for i := range v.Len() {
			v.Index(i).Set(goValue(typ.Elem(), in.Parts[i], model))
		}
	case reflect.Map:
		if term.Eval(in.IsNil, model) == 0 {
			v.Set(reflect.MakeMap(typ))
			for i := range int(term.Eval(in.Len, model)) {
				v.SetMapIndex(goValue(typ.Key(), in.Keys[i], model), goValue(typ.Elem(), in.Parts[i], model))
			}
		}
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
	return v
}
