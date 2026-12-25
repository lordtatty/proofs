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
	"unsafe"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// goArgs builds the arguments for prop that the solver chose. inside is for
// described.
func goArgs(tr *symex.Translation, prop reflect.Value, model term.Env) (args []reflect.Value, inside map[variable]string) {
	args, inside, _ = builtArgs(tr, prop, model)
	return args, inside
}

// builtArgs is goArgs, and also says whether args are all that model says. They
// aren't if an interface that is nil in args should hold something, but only its own
// package can make that. Nor are they if a map has fewer entries, as model gives it
// the same key twice, which a model from the solver never does.
func builtArgs(tr *symex.Translation, prop reflect.Value, model term.Env) (args []reflect.Value, inside map[variable]string, isWhole bool) {
	args = make([]reflect.Value, len(tr.Params))
	b := newBuilder(model)
	for i, p := range tr.Params {
		b.makeRoom(prop.Type().In(i), p)
	}
	for i, p := range tr.Params {
		args[i] = b.value(prop.Type().In(i), p)
	}
	return args, b.inside, !*b.isMissing
}

// described lists each parameter's name and value. inside says how to
// write those pointers that point inside something else.
func described(params []symex.Input, args []reflect.Value, inside map[variable]string) string {
	parts := make([]string, len(args))
	s := shower{names: map[place]string{}, inside: inside}
	for i, p := range params {
		parts[i] = p.Name + " = " + s.shown(p.Name, args[i])
	}
	return strings.Join(parts, ", ")
}

// shower shows values. It shows a pointer it has met before by its name, to
// make clear that the two are equal.
type shower struct {
	names  map[place]string
	inside map[variable]string // see described
}

// place is where a variable is. Pointers of different types may be equal, but
// not to a pointer to just the first field.
type place struct {
	at   unsafe.Pointer
	size uintptr
}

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
	case reflect.Interface, reflect.Func:
		if v.IsNil() || v.Type() != errorType {
			return shownUnseen(v)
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
	switch {
	case v.IsNil():
		return "nil"
	case isZonePointer(v.Type()):
		return shownZone((*time.Location)(v.UnsafePointer()))
	}
	if text, ok := s.inside[variableAt(v)]; ok {
		return text
	}
	if at := (place{v.UnsafePointer(), v.Elem().Type().Size()}); at.size > 0 { // others may be equal by chance
		if known, ok := s.names[at]; ok {
			return known
		}
		s.names[at] = name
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
	// room has what each pointer that isn't nil or equal to another points at,
	// and each slice, by name. Its variables are there before they are set, as
	// others may point inside them.
	room   map[string]reflect.Value
	inside map[variable]string // see described

	isMissing *bool // whether part of what model says is missing; see builtArgs
}

// variable is a variable in memory. A struct and its first field have the same
// address.
type variable struct {
	at  unsafe.Pointer
	typ reflect.Type
}

// variableAt returns the variable that p, a pointer that isn't nil, points at.
func variableAt(p reflect.Value) variable { return variable{p.UnsafePointer(), p.Type().Elem()} }

func newBuilder(model term.Env) builder {
	return builder{
		model:    model,
		pointers: map[string]reflect.Value{},
		zones:    map[string]*time.Location{symex.UTCZone: time.UTC, symex.LocalZone: time.Local},
		room:     map[string]reflect.Value{},
		inside:   map[variable]string{},

		isMissing: new(bool),
	}
}

func (b builder) is(cond *term.Term) bool { return cond != nil && term.Eval(cond, b.model) == 1 }

// makeRoom makes every variable that the value of type typ that in describes
// leads to, for b.room.
func (b builder) makeRoom(typ reflect.Type, in symex.Input) {
	if in.Unseen || isMadeWhole(typ) || b.is(in.IsNil) {
		return
	}
	switch typ.Kind() {
	case reflect.Struct:
		for i, p := range in.Parts {
			b.makeRoom(typ.Field(i).Type, p)
		}
	case reflect.Pointer:
		if !b.hasOwn(in) {
			return
		}
		b.room[in.Name] = reflect.New(typ.Elem())
		for _, p := range in.Parts {
			b.makeRoom(typ.Elem(), p)
		}
	case reflect.Array:
		for _, p := range in.Parts {
			b.makeRoom(typ.Elem(), p)
		}
	case reflect.Slice:
		length := int(term.Eval(in.Len, b.model))
		b.room[in.Name] = reflect.MakeSlice(typ, length, length)
		for _, p := range in.Parts[:min(length, len(in.Parts))] {
			b.makeRoom(typ.Elem(), p)
		}
	case reflect.Map:
		for i := range min(int(term.Eval(in.Len, b.model)), len(in.Parts)) {
			b.makeRoom(typ.Key(), in.Keys[i])
			b.makeRoom(typ.Elem(), in.Parts[i])
		}
	}
}

// hasOwn reports whether in, a pointer, points at a variable of its own: not the
// same one as an earlier pointer, or part of something else.
func (b builder) hasOwn(in symex.Input) bool {
	isEqual := slices.ContainsFunc(in.SameAs, func(same symex.SameAs) bool { return b.is(same.When) })
	return !isEqual && b.spot(in) == 0
}

// spot returns which of in.Inside.Parts the pointer in points at, counting from
// 1, or 0 if it isn't any of them.
func (b builder) spot(in symex.Input) uint64 {
	if in.Inside == nil {
		return 0
	}
	return term.Eval(in.Inside.Spot, b.model)
}

// pointInside returns a pointer to part, a variable of type elem.
func (b builder) pointInside(elem reflect.Type, part symex.Inside) reflect.Value {
	at, path := b.room[part.Of], part.Path
	switch {
	case part.Of == "": // this has no way to get at it, so any other variable will have to do
		at = reflect.New(elem).Elem()
	case at.Kind() == reflect.Slice:
		at, path = at.Index(path[0]), path[1:]
	default:
		at = at.Elem()
	}
	for _, i := range path {
		if at.Kind() == reflect.Struct {
			at = Settable(at.Field(i))
		} else {
			at = at.Index(i)
		}
	}
	p := at.Addr().Convert(reflect.PointerTo(elem))
	b.inside[variableAt(p)] = part.Text
	return p
}

// value builds the Go value of type typ that in describes.
func (b builder) value(typ reflect.Type, in symex.Input) reflect.Value {
	v := reflect.New(typ).Elem()
	switch {
	case in.Unseen:
		b.setUnseen(v, in)
	case typ == timeType:
		b.setTime(v, in)
	case isZonePointer(typ):
		v.Set(reflect.ValueOf(b.zone(in)).Convert(typ))
	case !b.setComposite(v, in):
		b.setScalar(v, in)
	}
	return v
}

// setComposite sets v from in if it is a struct, pointer, interface, array,
// slice or map, and reports whether it was.
func (b builder) setComposite(v reflect.Value, in symex.Input) bool {
	model, typ := b.model, v.Type()
	isNil := b.is(in.IsNil)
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
			v.Set(b.room[in.Name])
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
			if uint64(v.Len()) != term.Eval(in.Len, model) {
				*b.isMissing = true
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
	if spot := b.spot(in); spot > 0 {
		return b.pointInside(elem, in.Inside.Parts[spot-1])
	}
	made := b.room[in.Name]
	b.pointers[in.Name] = made // what it points at may lead back to it
	made.Elem().Set(b.value(elem, in.Parts[0]))
	return made
}
