package symex

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// A time.Time is its real three fields: wall, ext and loc. The first two are
// numbers that hold the instant. loc points at a time zone, which symex knows
// apart from others but can't look inside.

// zoneVal is what a time.Location holds.
type zoneVal struct{}

// zones are the time zones that a time may be in.
type zones struct{ known []zone }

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

	loc := Input{Name: name + ".loc", IsNil: in.variable(name+".loc is nil", term.Bool)}
	own := name + ".loc"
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
	points = itePointer(loc.IsNil, &pointerVal{isNil: term.True()}, points)
	return &compositeVal{parts: []value{wall, ext, points}},
		Input{Name: name, Parts: []Input{{Name: name + ".wall", Var: wall}, {Name: name + ".ext", Var: ext}, loc}}
}

// timeCall models functions of package time that read the clock, and gives up on
// those that look inside a time zone. Since and Until are Sub, from now or to it.
func (ex *exec) timeCall(c modelledCall) (value, bool) {
	switch c.name {
	case "time.Now":
		return ex.now(c), true
	case "time.Since":
		return ex.timeBetween(c, ex.now(c), c.args[0]), true
	case "(*time.Location).get", "(*time.Location).lookup":
		refuseZones(ex.fn, c.pos())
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
