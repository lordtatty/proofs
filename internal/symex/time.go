package symex

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// A time.Time is its real three fields: wall, ext and loc. The first two are
// numbers that hold the instant. loc points at a time zone, which symex knows
// apart from others but can't look inside.

// zoneVal is what a time.Location holds.
type zoneVal struct{}

// zones are the time zones that a time may be in.
type zones struct {
	known   []zone
	lookups []zoneTime // those outside UTC
}

type zone struct {
	name string // the variable that points at it, or the input it belongs to
	obj  *object
}

// UTCZone and LocalZone name the zones that time.UTC and time.Local point at
// when a program starts, as SameAs.Name does.
const (
	UTCZone   = "time.UTC"
	LocalZone = "time.Local"
)

func newZones() *zones {
	z := &zones{}
	z.named(UTCZone)
	z.named(LocalZone)
	return z
}

// named returns the zone called name, making it if need be.
func (z *zones) named(name string) *object {
	for _, k := range z.known {
		if k.name == name {
			return k.obj
		}
	}
	obj := &object{name: name, fixed: zoneVal{}}
	z.known = append(z.known, zone{name: name, obj: obj})
	return obj
}

// ofVar returns the zone that the package-level variable g is, or nil.
func (z *zones) ofVar(g *ssa.Global) *object {
	if g.Pkg.Pkg.Path() == "time" {
		switch g.Name() {
		case "utcLoc":
			return z.named(UTCZone)
		case "localLoc":
			return z.named(LocalZone)
		}
	}
	return nil
}

// isTime reports whether typ is time.Time, laid out as symex expects.
func isTime(typ types.Type) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "time" || named.Obj().Name() != "Time" {
		return false
	}
	s := named.Underlying().(*types.Struct)
	if s.NumFields() != 3 {
		return false
	}
	for i, want := range []string{"wall uint64", "ext int64", "loc *time.Location"} {
		if s.Field(i).Name()+" "+s.Field(i).Type().String() != want {
			return false
		}
	}
	return true
}

// What the bits of a time.Time's wall mean. With the top one set, it holds the
// seconds since 1885 and the nanoseconds, and ext is a reading of the clock
// that only goes forwards. Otherwise it holds just the nanoseconds, and ext the
// seconds since year 1.
const (
	hasMonotonic   = -1 << 63
	nanosecondBits = 30
	perSecond      = 1_000_000_000
	secondsTo1885  = (1884*365 + 1884/4 - 1884/100 + 1884/400) * 86400
)

// time returns an unknown time.Time: any that a program can make.
func (in *inputs) time(name string) (value, Input) {
	wall, ext := in.variable(name+".wall", term.BV(64)), in.variable(name+".ext", term.BV(64))
	nanoseconds := term.BvAnd(wall, term.Int(64, 1<<nanosecondBits-1))
	in.assume = term.And(in.assume, term.Ult(nanoseconds, term.Int(64, perSecond)))
	in.assume = term.And(in.assume, term.Or(term.Slt(wall, term.Int(64, 0)), term.Eq(wall, nanoseconds)))

	points, loc := in.zone(name + ".loc")
	return &compositeVal{parts: []value{wall, ext, points}},
		Input{Name: name, Parts: []Input{{Name: name + ".wall", Var: wall}, {Name: name + ".ext", Var: ext}, loc}}
}

// isZonePointer reports whether typ is a pointer to a time.Location, or to a type
// made from it.
func isZonePointer(typ types.Type) bool {
	ptr, ok := typ.Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	s, ok := ptr.Elem().Underlying().(*types.Struct)
	return ok && s.NumFields() > 1 && s.Field(0).Pkg() != nil && s.Field(0).Pkg().Path() == "time" &&
		s.Field(0).Name() == "name" && s.Field(1).Name() == "zone"
}

// zone returns an unknown pointer to a time zone. It may be nil, one that Go has, or
// that of any time or pointer before it.
func (in *inputs) zone(own string) (*pointerVal, Input) {
	loc := Input{Name: own, IsNil: in.variable(own+" is nil", term.Bool)}
	others := in.zones.known
	points := pointerTo(in.zones.named(own))
	for _, other := range others {
		if other.name == own {
			break // it and any later ones were made for the other function given to prove.Same
		}
		same := in.variable(own+"=="+other.name, term.Bool)
		loc.SameAs = append(loc.SameAs, SameAs{When: same, Name: other.name})
		points = itePointer(same, pointerTo(other.obj), points)
	}
	return itePointer(loc.IsNil, &pointerVal{isNil: term.True()}, points), loc
}

// timeCall models functions of package time that read the clock, and gives up on
// those that look inside a time zone. Since and Until are Sub, from now or to it.
func (ex *exec) timeCall(c modelledCall) (value, bool) {
	switch c.name {
	case "time.Now":
		return ex.now(c), true
	case "time.Since":
		return ex.timeBetween(c, ex.now(c), c.args[0]), true
	case "(*time.Location).get":
		return ex.t.zones.orUTC(c.args[0].(*pointerVal)), true
	case "(*time.Location).lookup":
		if l := ex.t.zones.orUTC(c.args[0].(*pointerVal)); hasZone(l) {
			return ex.zoneLookup(c, l, c.args[1].(*term.Term)), true
		}
	case "(time.Time).absSec", "(time.Time).locabs":
		return ex.absolute(c)
	case "time.Until":
		return ex.timeBetween(c, c.args[0], ex.now(c)), true
	case "time.Sleep":
		ex.limitAt(c.n, term.Sgt(c.args[0].(*term.Term), term.Int(64, 0)), Site{
			Pos:    position(ex.fn, c.pos()),
			Reason: "time.Sleep would make a proof wait",
			Remedy: "take what sleeps as a parameter, so that the property can leave it out",
		})
		return nil, true
	}
	return nil, false
}

// timeBetween is t.Sub(u), as part of c.
func (ex *exec) timeBetween(c modelledCall, t, u value) value {
	typ := c.in.Common().StaticCallee().Signature.Params().At(0).Type()
	sub := ex.fn.Prog.MethodSets.MethodSet(typ).Lookup(nil, "Sub")
	return ex.result(c.n, c.in, closure{fn: ex.fn.Prog.MethodValue(sub)}, []value{t, u})
}

// now returns what time.Now does: any time from 1885 on, in any time zone, as
// a program may change time.Local. It need not be later than the last one.
func (ex *exec) now(c modelledCall) value {
	t := ex.t
	if t.guessing != "" {
		unsupported(ex.fn, c.pos(), t.guessing+" that reads the clock")
	}
	ex.out.guesses = append(ex.out.guesses, Site{
		When:   c.n.reach,
		Pos:    position(ex.fn, c.pos()),
		Reason: "the result depends on the time that " + c.name + " reads from the clock",
		Remedy: "take the time as a parameter instead",
	})
	number := func(v int64) *term.Term { return term.Int(64, v) }
	// atMost is v if that is no more than most, or else 0.
	atMost := func(most int64, v *term.Term) *term.Term {
		return term.Ite(term.Ule(v, number(most)), v, number(0))
	}
	nanoseconds := atMost(perSecond-1, term.ZeroExt(t.unknownOf("nanoseconds", term.BV(nanosecondBits+2)), 64))
	seconds, ext := t.unknownOf("seconds", term.BV(64)), t.unknownOf("ext", term.BV(64))
	packed := term.Shl(term.BvAnd(seconds, number(1<<33-1)), number(nanosecondBits))
	monotonic := t.unknown("monotonic")

	wall := term.Ite(monotonic, term.BvOr(number(hasMonotonic), term.BvOr(packed, nanoseconds)), nanoseconds)
	early := term.Slt(ext, number(secondsTo1885))
	ext = term.Ite(term.And(term.Not(monotonic), early), number(secondsTo1885), ext)
	return &compositeVal{parts: []value{wall, ext, ex.anyZone()}}
}

// anyZone returns a pointer to a time zone that Go doesn't promise. It may be
// nil, one of those known so far, or another.
func (ex *exec) anyZone() *pointerVal {
	t := ex.t
	own := &object{name: "zone", fixed: zoneVal{}}
	points := itePointer(t.unknown("no zone"), &pointerVal{isNil: term.True()}, pointerTo(own))
	for _, other := range t.zones.known {
		points = itePointer(t.unknown("zone"), pointerTo(other.obj), points)
	}
	t.zones.known = append(t.zones.known, zone{name: own.name, obj: own})
	return points
}

// orUTC returns l, or where that is nil, what stands for the same time zone.
func (z *zones) orUTC(l *pointerVal) *pointerVal {
	if l.isNil.IsFalse() {
		return l
	}
	return itePointer(l.isNil, pointerTo(z.named(UTCZone)), l)
}

// comparesZones records that the code asks whether a and b are the same where one is
// a time zone that is an input, or of one, and the other was made before the
// property starts, such as by time.FixedZone for a package-level variable. The input
// may be that one.
func (ex *exec) comparesZones(n *node, a, b *pointerVal, pos token.Pos) {
	may := term.False()
	for _, pair := range [][2]*pointerVal{{a, b}, {b, a}} {
		for _, zone := range pair[0].targets {
			for _, made := range pair[1].targets {
				_, wasThere := ex.t.seenMem[made.obj]
				wasThere = wasThere || made.obj.fixed != nil && !isZone(made.obj)
				if isZone(zone.obj) && wasThere {
					may = term.Or(may, term.And(zone.when, made.when))
				}
			}
		}
	}
	ex.limitAt(n, may, Site{
		Pos:    position(ex.fn, pos),
		Reason: "the code asks whether a time zone is one made outside the property",
		Remedy: "compare the names or times instead",
	})
}

// hasZone reports whether l may point at a zone that symex can't look inside.
// Those that code makes, such as with time.FixedZone, are like any other struct.
func hasZone(l *pointerVal) bool {
	return slices.ContainsFunc(l.targets, func(tg target) bool {
		_, ok := tg.obj.fixed.(zoneVal)
		return ok && !tg.when.IsFalse()
	})
}

// zoneTime is what looking up the time second in zone gave.
type zoneTime struct {
	zone                       *object
	second, offset, start, end *term.Term
	isDST                      *term.Term
}

// The first and last second that time.Location's lookup returns.
const (
	alpha = -1 << 63
	omega = 1<<63 - 1
)

// inZone returns what looking up second in l gives. In UTC, that is known.
// Another zone may have any offset at any time, but the same one if it is looked
// up again before it next changes. When that is may be any time too, as package
// time only says it roughly: it can be before second, or differ from what it said
// for a time just before.
func (ex *exec) inZone(n *node, l *pointerVal, second *term.Term, pos token.Pos) zoneTime {
	t := ex.t
	number := func(v int64) *term.Term { return term.Int(64, v) }
	either := func(cond *term.Term, a, b zoneTime) zoneTime {
		return zoneTime{
			offset: term.Ite(cond, a.offset, b.offset), isDST: term.Ite(cond, a.isDST, b.isDST),
			start: term.Ite(cond, a.start, b.start), end: term.Ite(cond, a.end, b.end),
		}
	}
	utc := zoneTime{offset: number(0), start: number(alpha), end: number(omega), isDST: term.False()}
	got, isKnown := utc, true
	for _, tg := range l.targets {
		if tg.obj == t.zones.named(UTCZone) {
			got = either(tg.when, utc, got)
			continue
		}
		isKnown = false
		found := zoneTime{
			zone: tg.obj, second: second, offset: t.unknownOf("zone offset", term.BV(64)), isDST: t.unknown("is DST"),
			start: t.unknownOf("zone start", term.BV(64)), end: t.unknownOf("zone end", term.BV(64)),
		}
		for _, before := range t.zones.lookups {
			if before.zone == tg.obj {
				isAgain := term.Eq(second, before.second)
				isSame := term.Or(isAgain, term.And(term.Sle(before.start, second), term.Slt(second, before.end)))
				found.offset, found.isDST = term.Ite(isSame, before.offset, found.offset), term.Ite(isSame, before.isDST, found.isDST)
				found.start, found.end = term.Ite(isAgain, before.start, found.start), term.Ite(isAgain, before.end, found.end)
			}
		}
		t.zones.lookups = append(t.zones.lookups, found)
		got = either(tg.when, found, got)
	}
	if !isKnown {
		ex.out.guesses = append(ex.out.guesses, Site{
			When:   term.And(n.reach, term.Not(zoneIs(l, t.zones.named(UTCZone)))),
			Pos:    position(ex.fn, pos),
			Reason: "the result depends on the time zone, which could be any",
			Remedy: "use UTC() first, or make the rule the same in every zone",
		})
	}
	return got
}

// zoneIs is when l points at obj.
func zoneIs(l *pointerVal, obj *object) *term.Term {
	is := term.False()
	for _, tg := range l.targets {
		if tg.obj == obj {
			is = term.Or(is, tg.when)
		}
	}
	return is
}

// zoneLookup handles the lookup method of a time.Location, l, which says what the
// time is there at second.
func (ex *exec) zoneLookup(c modelledCall, l *pointerVal, second *term.Term) value {
	z := ex.inZone(c.n, l, second, c.pos())
	return &compositeVal{parts: []value{ex.zoneName(c, l), z.offset, z.start, z.end, z.isDST}}
}

// zoneName returns the short name of the zone l, as the first of what c returns.
func (ex *exec) zoneName(c modelledCall, l *pointerVal) value {
	if zoneIs(l, ex.t.zones.named(UTCZone)).IsTrue() {
		return constantString(ex.fn, "UTC", c.pos())
	}
	for _, user := range *c.in.Value().Referrers() {
		if e, ok := user.(*ssa.Extract); !ok || e.Index == 0 && len(*e.Referrers()) > 0 {
			unsupported(ex.fn, c.pos(), "the name of a time zone other than UTC, as for writing a time as text; use UTC() first")
		}
	}
	return constantString(ex.fn, "", c.pos()) // nothing looks at it
}

// absolute handles the methods of time.Time that turn it into seconds, as a clock
// on the wall in its time zone would count them: absSec, and locabs, which also
// returns the zone's name and its offset. That is what it is in UTC, plus the
// offset.
func (ex *exec) absolute(c modelledCall) (value, bool) {
	t := c.args[0].(*compositeVal)
	l := ex.t.zones.orUTC(t.parts[2].(*pointerVal))
	if !hasZone(l) || zoneIs(l, ex.t.zones.named(UTCZone)).IsTrue() {
		return nil, false
	}
	inUTC := replaced(t, []int{2}, &pointerVal{isNil: term.True()})
	at := &object{name: "t"}
	c.n.mem[at] = inUTC
	second := ex.result(c.n, c.in, closure{fn: ex.timeMethod(c, "unixSec")}, []value{pointerTo(at)}).(*term.Term)
	z := ex.inZone(c.n, l, second, c.pos())
	abs := ex.result(c.n, c.in, closure{fn: c.callee}, []value{inUTC})
	if parts, ok := abs.(*compositeVal); ok {
		return &compositeVal{parts: []value{ex.zoneName(c, l), z.offset, term.Add(parts.parts[2].(*term.Term), z.offset)}}, true
	}
	return term.Add(abs.(*term.Term), z.offset), true
}

// timeMethod returns the method called name of time.Time, or of a pointer to one,
// given a call to another.
func (ex *exec) timeMethod(c modelledCall, name string) *ssa.Function {
	recv := c.callee.Signature.Recv().Type()
	for _, typ := range []types.Type{recv, types.NewPointer(recv)} {
		if m := ex.fn.Prog.MethodSets.MethodSet(typ).Lookup(c.callee.Pkg.Pkg, name); m != nil {
			return ex.fn.Prog.MethodValue(m)
		}
	}
	unsupported(ex.fn, c.pos(), "this version of package time")
	return nil
}

// refuseZone gives up if p may point into a time zone, before code uses what is
// there.
func (ex *exec) refuseZone(p *pointerVal, pos token.Pos) {
	for _, tg := range p.targets {
		if _, ok := tg.obj.fixed.(zoneVal); ok && !tg.when.IsFalse() {
			refuseZones(ex.fn, pos)
		}
	}
}

func refuseZones(fn *ssa.Function, pos token.Pos) {
	unsupported(fn, pos, "looking up a time zone, as for the date or hour of a time")
}
