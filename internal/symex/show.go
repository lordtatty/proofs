package symex

import (
	"fmt"
	"go/types"
	"math"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/lordtatty/proofs/internal/term"
)

// Shown is what a value is for one set of inputs, to show to the user.
type Shown struct {
	Text  string
	Parts []Part // those it is made of, if it has any

	isZero bool // for a struct to leave it out

	// key tells it apart from others without parts, or is "" if not even
	// reflect.DeepEqual finds it equal to itself, as for NaN.
	key string
}

// Part is a part of a value.
type Part struct {
	Name string // what to add to the name of the whole, such as ".IDs" or "[2]", or "*" for what a pointer points at
	Shown
}

// Differs reports whether s and o, two values of the same type, are different
// for reflect.DeepEqual.
func (s Shown) Differs(o Shown) bool {
	if !s.sameParts(o) {
		return true
	}
	if len(s.Parts) == 0 {
		return s.key == "" || s.key != o.key
	}
	for i, part := range s.Parts {
		if part.Differs(o.Parts[i].Shown) {
			return true
		}
	}
	return false
}

// FirstDifference returns the first part, or part of a part, that differs
// between s and o, by the names that lead to it, and both of its values. If they
// don't differ part by part, that is all of s and o.
func (s Shown) FirstDifference(o Shown) (names []string, a, b Shown) {
	if s.sameParts(o) {
		for i, part := range s.Parts {
			if part.Differs(o.Parts[i].Shown) {
				names, a, b = part.FirstDifference(o.Parts[i].Shown)
				return append([]string{part.Name}, names...), a, b
			}
		}
	}
	return nil, s, o
}

// sameParts reports whether s and o have parts of the same names, if any.
func (s Shown) sameParts(o Shown) bool {
	return slices.EqualFunc(s.Parts, o.Parts, func(a, b Part) bool { return a.Name == b.Name })
}

// Shown returns the operand's value for the inputs in model.
func (o Operand) Shown(model term.Env) Shown {
	s := &shower{mem: o.mem, model: model, room: mostShown}
	return s.shown(o.val, o.typ)
}

// mostShown is how many values to show, parts included, before leaving out the
// rest.
const mostShown = 1000

// leftOut is shown for what there is no room for, or no way to show.
func leftOut() Shown { return whole("...") }

func whole(text string) Shown { return Shown{Text: text, key: text} }

func shownNil() Shown { return Shown{Text: "nil", key: "nil", isZero: true} }

// shower shows values for the inputs in model, when variables hold mem.
type shower struct {
	mem   memory
	model term.Env
	room  int
	in    []target // the variables whose values are being shown, each part of the last
}

func (s *shower) shown(v value, typ types.Type) Shown {
	if s.room--; s.room < 0 {
		return leftOut()
	}
	if u, ok := v.(*unseenVal); ok {
		return s.unseen(u, typ)
	}
	if isTime(typ) {
		return s.time(v.(*compositeVal))
	}
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		return s.basic(v, u)
	case *types.Struct:
		return s.structure(v.(*compositeVal), u)
	case *types.Array:
		a := s.list(v.(*compositeVal).parts, u.Elem())
		a.isZero = !slices.ContainsFunc(a.Parts, func(p Part) bool { return !p.isZero })
		return a
	case *types.Slice:
		return s.slice(v.(*sliceVal), u.Elem())
	case *types.Map:
		return s.mapping(v.(*pointerVal), u)
	case *types.Pointer:
		return s.pointer(v.(*pointerVal), u.Elem())
	case *types.Interface:
		return s.held(v.(*interfaceVal))
	case *types.Signature:
		if s.is(v.(*funcVal).isNil) {
			return shownNil()
		}
		return Shown{Text: "a function"}
	}
	return leftOut()
}

func (s *shower) unseen(u *unseenVal, typ types.Type) Shown {
	switch {
	case u.since != nil && !s.is(u.when):
		return s.shown(u.since, typ)
	case len(u.fields) > 0:
		return shownNil() // as it is when the code is run
	}
	return leftOut()
}

func (s *shower) is(cond *term.Term) bool { return term.Eval(cond, s.model) == 1 }

func (s *shower) number(t *term.Term) int64 {
	return term.Signed(term.Eval(t, s.model), t.Sort().Width())
}

func (s *shower) basic(v value, typ *types.Basic) Shown {
	switch v := v.(type) {
	case *sliceVal:
		return s.text(v)
	case *term.Term:
		text := shownScalar(term.Eval(v, s.model), v.Sort(), typ)
		switch {
		case text == "NaN":
			return Shown{Text: text}
		case text == "-0" && isFloat(typ):
			return Shown{Text: text, key: "0"}
		}
		return Shown{Text: text, key: text, isZero: text == "0" || text == "false"}
	}
	return leftOut()
}

func shownScalar(bits uint64, sort term.Sort, typ *types.Basic) string {
	switch {
	case typ.Info()&types.IsBoolean != 0:
		return strconv.FormatBool(bits == 1)
	case typ.Info()&types.IsFloat != 0 && sort.Width() == 32:
		return strconv.FormatFloat(float64(math.Float32frombits(uint32(bits))), 'g', -1, 32)
	case typ.Info()&types.IsFloat != 0:
		return strconv.FormatFloat(math.Float64frombits(bits), 'g', -1, 64)
	case isUnsigned(typ):
		return strconv.FormatUint(bits, 10)
	}
	return strconv.FormatInt(term.Signed(bits, sort.Width()), 10)
}

func (s *shower) text(v *sliceVal) Shown {
	bytes, ok := s.elements(v)
	if !ok {
		return leftOut()
	}
	var text []byte
	for _, b := range bytes {
		text = append(text, byte(term.Eval(b.(*term.Term), s.model)))
	}
	shown := whole(strconv.Quote(string(text)))
	shown.isZero = len(text) == 0
	return shown
}

// structure leaves out fields that are zero, as package verdict does.
func (s *shower) structure(val *compositeVal, typ *types.Struct) Shown {
	var parts []Part
	var texts []string
	for i, val := range val.parts {
		field := typ.Field(i)
		part := s.shown(val, field.Type())
		parts = append(parts, Part{"." + field.Name(), part})
		if !part.isZero {
			texts = append(texts, field.Name()+":"+part.Text)
		}
	}
	v := ofParts("{", parts, texts, "}")
	v.isZero = len(texts) == 0
	return v
}

func (s *shower) list(vals []value, elem types.Type) Shown {
	var parts []Part
	var texts []string
	for i, val := range vals {
		part := s.shown(val, elem)
		parts, texts = append(parts, Part{fmt.Sprintf("[%d]", i), part}), append(texts, part.Text)
	}
	return ofParts("[", parts, texts, "]")
}

func ofParts(open string, parts []Part, texts []string, end string) Shown {
	v := whole(open + strings.Join(texts, " ") + end)
	v.Parts = parts
	return v
}

func (s *shower) slice(v *sliceVal, elem types.Type) Shown {
	if s.is(v.array.isNil) {
		return shownNil()
	}
	vals, ok := s.elements(v)
	if !ok {
		return leftOut()
	}
	return s.list(vals, elem)
}

// elements returns the elements of v, or false if they aren't all known.
func (s *shower) elements(v *sliceVal) ([]value, bool) {
	length, off := s.number(v.len), s.number(v.off)
	if length == 0 {
		return nil, true
	}
	at, ok := s.target(v.array)
	if !ok {
		return nil, false
	}
	all := s.mem.at(at).(*compositeVal).parts
	if off < 0 || length < 0 || off+length > int64(len(all)) {
		return nil, false
	}
	return all[off : off+length], true
}

func (s *shower) mapping(v *pointerVal, typ *types.Map) Shown {
	if s.is(v.isNil) {
		return shownNil()
	}
	at, ok := s.target(v)
	if !ok {
		return leftOut()
	}
	var parts []Part
	for _, e := range s.mem.at(at).(*mapVal).slots {
		if s.is(e.used) {
			parts = append(parts, Part{"[" + s.shown(e.key, typ.Key()).Text + "]", s.shown(e.val, typ.Elem())})
		}
	}
	slices.SortFunc(parts, func(a, b Part) int { return strings.Compare(a.Name, b.Name) })
	var texts []string
	for _, p := range parts {
		texts = append(texts, p.Name[1:len(p.Name)-1]+":"+p.Text)
	}
	return ofParts("map[", parts, texts, "]")
}

func (s *shower) pointer(v *pointerVal, elem types.Type) Shown {
	if s.is(v.isNil) {
		return shownNil()
	}
	at, ok := s.target(v)
	if !ok || slices.ContainsFunc(s.in, at.sameVariable) { // it leads back to itself
		return whole("&...")
	}
	if _, ok := at.obj.fixed.(zoneVal); ok {
		return whole(at.obj.name)
	}
	if re, ok := at.obj.fixed.(*regexpVal); ok {
		return whole("regexp.MustCompile(" + strconv.Quote(re.text) + ")")
	}
	s.in = append(s.in, at)
	to := s.shown(s.mem.at(at), elem)
	s.in = s.in[:len(s.in)-1]

	p := whole("&" + to.Text)
	p.Parts = to.Parts // p.X is a field of what p points at
	if _, isStruct := elem.Underlying().(*types.Struct); !isStruct {
		p.Parts = []Part{{"*", to}}
	}
	return p
}

// target returns the variable that v points at, or false if what it holds
// isn't known.
func (s *shower) target(v *pointerVal) (target, bool) {
	i := slices.IndexFunc(v.targets, func(tg target) bool { return s.is(tg.when) })
	if i < 0 || v.targets[i].obj.tooFar {
		return target{}, false
	}
	return v.targets[i], true
}

// plainTypes are those that a constant has by default, so that its text says
// which it is. A float may look like an int.
var plainTypes = []types.Type{types.Typ[types.Bool], types.Typ[types.Int], types.Typ[types.String]}

func (s *shower) held(v *interfaceVal) Shown {
	if s.is(v.isNil) {
		return shownNil()
	}
	for _, h := range v.held {
		if !s.is(h.when) {
			continue
		}
		if h.typ == modelledError || h.typ == inputError || h.typ == runtimeError {
			return s.err(h.val)
		}
		if h.typ == unseenHeld {
			return whole("what " + unseenName(h) + " holds")
		}
		part := s.shown(h.val, h.typ)
		name := types.TypeString(h.typ, (*types.Package).Name)
		text := name + "(" + part.Text + ")"
		if _, isStruct := h.typ.Underlying().(*types.Struct); isStruct {
			text = name + part.Text
		} else if slices.Contains(plainTypes, h.typ) {
			text = part.Text
		}
		return ofParts("", []Part{{".(" + name + ")", part}}, []string{text}, "")
	}
	return leftOut()
}

func (s *shower) err(v value) Shown {
	if p, ok := v.(*pointerVal); ok {
		if at, ok := s.target(p); ok {
			if e, ok := at.obj.fixed.(*errorVal); ok && e.text != nil && len(e.wrapped) == 0 {
				return whole("errors.New(" + s.text(e.text).Text + ")")
			}
		}
	}
	return whole("an error")
}

// time shows a time.Time as package verdict does those in the inputs.
func (s *shower) time(v *compositeVal) Shown {
	wall, ext := s.number(v.parts[0].(*term.Term)), s.number(v.parts[1].(*term.Term))
	seconds, nanoseconds, clock := ext, wall&(1<<nanosecondBits-1), ""
	if wall < 0 { // it has a reading of the monotonic clock
		seconds = secondsTo1885 + wall<<1>>(nanosecondBits+1)&(1<<33-1)
		clock = fmt.Sprintf(" m=%+d.%09d", ext/perSecond, max(ext%perSecond, -(ext%perSecond)))
	}
	text := time.Unix(seconds+time.Time{}.Unix(), nanoseconds).UTC().String() + clock
	if loc := v.parts[2].(*pointerVal); !s.is(loc.isNil) {
		at, ok := s.target(loc)
		switch {
		case !ok:
			return leftOut()
		case at.obj.name == UTCZone || at.obj.name == LocalZone:
			text += " in " + at.obj.name
		default:
			text += " in zone " + at.obj.name
		}
	}
	shown := whole(text)
	shown.isZero = wall == 0 && ext == 0 && s.is(v.parts[2].(*pointerVal).isNil)
	return shown
}
