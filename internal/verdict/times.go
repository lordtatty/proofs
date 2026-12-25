package verdict

import (
	"fmt"
	"reflect"
	"time"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

var timeType, zoneType = reflect.TypeFor[time.Time](), reflect.TypeFor[time.Location]()

// isZonePointer reports whether typ is a pointer to a time.Location, or to a type
// made from it.
func isZonePointer(typ reflect.Type) bool {
	return typ.Kind() == reflect.Pointer && typ.Elem().ConvertibleTo(zoneType)
}

// isMadeWhole reports whether typ is a time or a pointer to a time zone, which
// aren't made one part at a time.
func isMadeWhole(typ reflect.Type) bool { return typ == timeType || isZonePointer(typ) }

// The fields of a time.Time. symex makes no time as an input unless they are
// these.
const timeWall, timeExt, timeLoc = 0, 1, 2

// setTime sets v, a time.Time, from in.
func (b builder) setTime(v reflect.Value, in symex.Input) {
	Settable(v.Field(timeWall)).SetUint(term.Eval(in.Parts[timeWall].Var, b.model))
	Settable(v.Field(timeExt)).SetInt(term.Signed(term.Eval(in.Parts[timeExt].Var, b.model), 64))
	Settable(v.Field(timeLoc)).Set(reflect.ValueOf(b.zone(in.Parts[timeLoc])))
}

// zone returns the time zone that in describes.
func (b builder) zone(in symex.Input) *time.Location {
	if term.Eval(in.IsNil, b.model) == 1 {
		return nil
	}
	name := in.Name
	for _, same := range in.SameAs { // the last that holds
		if term.Eval(same.When, b.model) == 1 {
			name = same.Name
		}
	}
	if _, made := b.zones[name]; !made {
		b.zones[name] = time.FixedZone(name, 0)
	}
	return b.zones[name]
}

// shownTime formats v, a time.Time that may be in an unexported field. It says
// which time zone v is in unless that is nil, which means UTC.
func shownTime(v reflect.Value) string {
	inUTC := reflect.New(timeType).Elem()
	Settable(inUTC.Field(timeWall)).SetUint(v.Field(timeWall).Uint())
	Settable(inUTC.Field(timeExt)).SetInt(v.Field(timeExt).Int())
	text := inUTC.Interface().(time.Time).String()
	switch loc := (*time.Location)(v.Field(timeLoc).UnsafePointer()); loc {
	case nil:
		return text
	case time.UTC:
		return text + " in " + symex.UTCZone
	case time.Local:
		return text + " in " + symex.LocalZone
	default:
		return text + " in zone " + loc.String()
	}
}

// shownZone formats a time zone.
func shownZone(loc *time.Location) string {
	switch loc {
	case time.UTC:
		return symex.UTCZone
	case time.Local:
		return symex.LocalZone
	}
	return fmt.Sprintf("time.FixedZone(%q, 0)", loc)
}

// addWhole adds a time.Time or a pointer to a time zone. The plainest are the zero
// ones.
func (s *simplicity) addWhole(typ reflect.Type, in symex.Input) {
	if typ != timeType {
		s.addSame(in)
		return
	}
	wall, ext := in.Parts[timeWall].Var, in.Parts[timeExt].Var
	s.flags = append(s.flags, term.Slt(wall, term.Int(64, 0)))
	s.flags = append(s.flags, term.Not(in.Parts[timeLoc].IsNil))
	s.addSame(in.Parts[timeLoc])
	s.sizes = append(s.sizes, wall, ext)
}

// addSame adds whether in, a pointer, is equal to others.
func (s *simplicity) addSame(in symex.Input) {
	for _, same := range in.SameAs {
		s.flags = append(s.flags, same.When)
	}
}
