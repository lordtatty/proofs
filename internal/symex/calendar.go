package symex

import (
	"crypto/sha256"
	"encoding/hex"
	"maps"
	"math"
	"os"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/term"
)

// Package time turns seconds into days, and days into a year and a day of that
// year, by dividing by large numbers. Those are slow to reason about, above all
// when a date is turned into seconds and back. So symex describes them by what
// they mean instead: some days times 86400, and less than a day more, are the
// seconds. A date that is already known, or is a fixed time from one that is, is
// worked out from that.
//
// As in package time, days are counted from 1 March long ago, in a year that is a
// multiple of 400, and a year starts in March.

const (
	secondsPerDay = 86400
	marchYears    = 292277022400 // from the first of these years to year 0
	maxDays       = 1 << 48      // more than there are of 86400 seconds in 64 bits
	maxYears      = 1 << 39
	maxGaps       = 4
)

// calendar is what symex has worked out about dates.
type calendar struct {
	sums  *sums
	exact *exact
	days  []daySecond
	dates []date
	weeks []weekday
	means Meanings // of the unknowns that stand for them

	source string // the hash of package time's own, once that is needed

	// What the solver has said.
	sure map[askedOf]bool
	gaps map[askedOf][]int64
}

// calendarSource is the hash of the functions of package time that symex knows by
// heart. If a later Go changes them, symex follows them like any other code, which is
// slower. So compare them by hand with what is here, and then add their new hash.
const calendarSource = "f1498488e5be294842517ae5a8f8b058c4a1201d576f9e5551085ebf4eeb2f1b"

// isKnown reports whether pkg, which is package time, works dates out in the way
// that symex knows.
func (c *calendar) isKnown(pkg *ssa.Package) bool {
	if c.source == "" {
		c.source = sourceOf(pkg,
			"norm", "dateToAbsDays", "absSeconds.days", "absSeconds.clock", "absDays.split", "absDays.weekday", "absYday.split")
	}
	return c.source == calendarSource
}

// sourceOf returns the hash of the source of functions and methods in pkg.
func sourceOf(pkg *ssa.Package, names ...string) string {
	hash := sha256.New()
	for _, name := range names {
		fn := pkg.Func(name)
		if typ, method, isMethod := strings.Cut(name, "."); isMethod {
			fn = pkg.Prog.LookupMethod(pkg.Type(typ).Type(), pkg.Pkg, method)
		}
		if fn == nil || fn.Syntax() == nil {
			return "unknown"
		}
		file := pkg.Prog.Fset.File(fn.Pos())
		src, err := os.ReadFile(file.Name())
		if err != nil {
			return "unknown"
		}
		hash.Write(src[file.Offset(fn.Syntax().Pos()):file.Offset(fn.Syntax().End())])
	}
	return hex.EncodeToString(hash.Sum(nil))
}

// askedOf is something to ask about a term where another is known to hold, by
// their numbers in exact. The answer can only be better if it is asked again later.
type askedOf struct{ of, known int }

func (c *calendar) asked(of, known *term.Term) askedOf {
	return askedOf{c.exact.of(of), c.exact.of(known)}
}

// daySecond is a time in seconds, as a day and a second of that day.
type daySecond struct {
	at, day, second linear
	when            *term.Term // when this is known to hold
}

// date is a year, and perhaps one day in it.
type date struct {
	first          linear     // the first day of the year
	century, cyear *term.Term // the year is 100*century + cyear, and that is from 0 to 99
	day            linear     // counted from first, unless isYear
	isYear         bool
	at             linear // the day itself, unless isYear
	when           *term.Term
	unknowns       []*term.Term // those in century and cyear
}

// weekday is a day, and which one of the week that is.
type weekday struct {
	day linear
	of  *term.Term
}

func newCalendar(giveUpIfLate func()) *calendar {
	return &calendar{sums: newSums(giveUpIfLate), exact: newExact(), sure: map[askedOf]bool{}, gaps: map[askedOf][]int64{}}
}

func number(v int64) *term.Term { return term.Int(64, v) }

func below(x *term.Term, limit int64) *term.Term { return term.Ult(x, number(limit)) }

// unknownNumber returns an unknown of width bits. It also returns that in 64 bits.
func (t *translator) unknownNumber(name string, width int) (unknown, wide *term.Term) {
	unknown = t.unknownOf(name, term.BV(width))
	return unknown, term.ZeroExt(unknown, 64)
}

// knownAt returns what isSure goes by at n.
func (ex *exec) knownAt(n *node) *term.Term {
	known := ex.t.covered
	for _, f := range append(slices.Clone(ex.t.callers), frame{ex: ex, n: n}) {
		known = all(known, f.ex.out.assume, f.n.reach)
	}
	return known
}

// isSure reports whether each of conds holds for every input that gets as far as
// n. It gives up soon, so false may mean that it is hard to tell.
func (ex *exec) isSure(n *node, conds ...*term.Term) bool {
	cond := all(conds...)
	if cond.IsTrue() || cond.IsFalse() {
		return cond.IsTrue()
	}
	c, never, known := ex.t.dates, term.Not(cond), ex.knownAt(n)
	asked := c.asked(cond, known)
	if sure, ok := c.sure[asked]; ok {
		return sure
	}
	sure := solve.IsImpossible(ex.t.opts.Deadline, never, c.means.Ranges()) ||
		solve.IsImpossible(ex.t.opts.Deadline, never, known, c.means.For(never, known))
	c.sure[asked] = sure
	return sure
}

// isZero is whether x is 0.
func (c *calendar) isZero(x linear) *term.Term { return term.Eq(c.sums.term(x), number(0)) }

// sum returns x as a sum. If part of it is an "if" and which way that goes is sure
// at n, only that part is in it.
func (ex *exec) sum(n *node, x *term.Term) linear {
	s := ex.t.dates.sums
	total := s.of(x)
	for _, id := range slices.Sorted(maps.Keys(total.times)) {
		part := s.terms[id]
		if part.Kind() != term.KindIte {
			continue
		}
		cond, is := part.Args()[0], part.Args()[1]
		if !ex.isSure(n, cond) {
			if !ex.isSure(n, term.Not(cond)) {
				continue
			}
			is = part.Args()[2]
		}
		times := total.times[id]
		total = total.minus(linear{times: map[int]uint64{id: times}}).plus(times, ex.sum(n, is))
	}
	return total
}

// calendarCall models the functions of package time that turn seconds into a
// date, and back.
func (ex *exec) calendarCall(c modelledCall) (value, bool) {
	n, dates := c.n, ex.t.dates
	if c.callee.Pkg == nil || c.callee.Pkg.Pkg.Path() != "time" || !dates.isKnown(c.callee.Pkg) {
		return nil, false
	}
	switch c.name {
	case "time.norm":
		return ex.inPlace(c)
	case "time.dateToAbsDays":
		return ex.dayAt(c)
	case "(time.Time).Truncate":
		return ex.truncated(c)
	case "time.unixTime":
		seconds := dates.sums.term(ex.withoutDays(n, ex.sum(n, c.args[0].(*term.Term))))
		return ex.result(n, c.in, closure{fn: c.callee}, []value{seconds, c.args[1]}), true
	case "(time.Time).Hour", "(time.Time).Minute", "(time.Time).Second":
		abs := ex.applied(n, c.in, closure{fn: ex.timeMethod(c, "absSec")}, c.args).(*term.Term)
		hour, minute, second := clock(dates.sums.term(ex.dayOf(n, abs).second))
		return map[string]*term.Term{"Hour": hour, "Minute": minute, "Second": second}[c.callee.Name()], true
	}
	if len(c.args) == 1 {
		if x, ok := c.args[0].(*term.Term); ok && x.Kind() != term.KindConst {
			return ex.split(c, x)
		}
	}
	return nil, false
}

// split models the methods of package time's own types, which take a number of
// seconds or days, x, apart.
func (ex *exec) split(c modelledCall, x *term.Term) (value, bool) {
	n, dates := c.n, ex.t.dates
	switch c.name {
	case "(time.absSeconds).days":
		return dates.sums.term(ex.dayOf(n, x).day), true
	case "(time.absSeconds).clock":
		hour, minute, second := clock(dates.sums.term(ex.dayOf(n, x).second))
		return &compositeVal{parts: []value{hour, minute, second}}, true
	case "(time.absDays).split":
		d := ex.dateOf(c, x)
		return &compositeVal{parts: []value{d.century, d.cyear, dates.sums.term(d.day)}}, true
	case "(time.absYday).split":
		m, day := month(x)
		return &compositeVal{parts: []value{m, day}}, true
	case "(time.absDays).weekday":
		return ex.weekdayOf(c, x), true
	}
	return nil, false
}

// inPlace models time.norm, which carries what is too much for one place over to
// the one above, such as 60 minutes to an hour. It does so if nothing is carried.
func (ex *exec) inPlace(c modelledCall) (value, bool) {
	low, base := c.args[1].(*term.Term), c.args[2].(*term.Term)
	if !ex.isSure(c.n, term.Ult(low, base), term.Slt(number(0), base)) {
		return nil, false
	}
	return &compositeVal{parts: []value{c.args[0], low}}, true
}

// clock splits the second of a day into hours, minutes and seconds.
func clock(ofDay *term.Term) (hour, minute, second *term.Term) {
	hour = term.Udiv(ofDay, number(3600))
	ofHour := term.Sub(ofDay, term.Mul(hour, number(3600)))
	minute = term.Udiv(ofHour, number(60))
	return hour, minute, term.Sub(ofHour, term.Mul(minute, number(60)))
}

// truncated models Truncate, for a constant that a day is a multiple of, such as
// an hour. Package time counts from the start of a day, so that starts anew each
// day.
func (ex *exec) truncated(c modelledCall) (value, bool) {
	const toYear1 = (marchYears/400*146097 + 306) * secondsPerDay // from where the days are counted from
	t, by := c.args[0].(*compositeVal), c.args[1].(*term.Term)
	if by.Kind() != term.KindConst || int64(by.Value()) <= 0 || int64(by.Value())%perSecond != 0 || secondsPerDay%(int64(by.Value())/perSecond) != 0 {
		return nil, false
	}
	inUTC := replaced(t, []int{2}, &pointerVal{isNil: term.True()})
	sums := ex.t.dates.sums
	abs := ex.sum(c.n, ex.applied(c.n, c.in, closure{fn: ex.timeMethod(c, "absSec")}, []value{inUTC}).(*term.Term))
	since := abs.plus(1, fixedSum(-toYear1))
	if !ex.isSure(c.n, term.Sle(number(-toYear1), sums.term(since))) {
		return nil, false
	}
	second := sums.term(ex.dayOf(c.n, sums.term(abs)).second)
	if seconds := int64(by.Value()) / perSecond; seconds != secondsPerDay {
		second = term.Sub(second, term.Mul(term.Udiv(second, number(seconds)), number(seconds)))
	}
	return &compositeVal{parts: []value{number(0), sums.term(since.minus(sums.of(second))), t.parts[2]}}, true
}

// withoutDays returns seconds, written as few terms as that can be if a day and
// second in it are known to be some other number of seconds.
func (ex *exec) withoutDays(n *node, seconds linear) linear {
	for _, d := range ex.t.dates.days {
		without := seconds.minus(d.inSeconds()).plus(1, d.at)
		if len(without.times) < len(seconds.times) && ex.isSure(n, d.when) {
			seconds = without
		}
	}
	return seconds
}

// inSeconds returns the seconds that the day and second of d are.
func (d daySecond) inSeconds() linear { return d.second.plus(secondsPerDay, d.day) }

// dayOf returns the day that the second at is in, and the second of that day.
func (ex *exec) dayOf(n *node, seconds *term.Term) daySecond {
	c := ex.t.dates
	at := ex.sum(n, seconds)
	if d, ok := ex.knownDay(n, at); ok {
		return d
	}
	start := daySecond{at: fixedSum(0), day: fixedSum(0), second: fixedSum(0), when: term.True()}
	for _, known := range append([]daySecond{start}, c.days...) {
		if !ex.isSure(n, known.when) {
			continue
		}
		d := daySecond{at: at, when: ex.knownAt(n)}
		d.day, d.second = at.minus(known.at).plus(1, known.inSeconds()).dividedBy(secondsPerDay)
		if ex.isSure(n, below(c.sums.term(d.second), secondsPerDay), below(c.sums.term(d.day), maxDays/2)) {
			c.days = append(c.days, d)
			return d
		}
	}
	x, day := ex.t.unknownNumber("day", 48)
	y, second := ex.t.unknownNumber("second", 17)
	whole := term.Mul(day, number(secondsPerDay))
	c.means = append(c.means, Meaning{
		Of:    []*term.Term{x, y},
		Range: term.And(below(second, secondsPerDay), term.Ule(day, term.Const(term.BV(64), math.MaxUint64/secondsPerDay))),
		Is:    term.And(term.Eq(c.sums.term(at), term.Add(whole, second)), term.Ule(whole, c.sums.term(at))),
	})
	d := daySecond{at: at, day: c.sums.of(day), second: c.sums.of(second), when: term.True()}
	c.days = append(c.days, d)
	return d
}

// gaps returns how far at can be from known, for any input that gets to n, if that
// is one of a few numbers.
func (ex *exec) gaps(n *node, at, known linear) []int64 {
	c, gap := ex.t.dates, at.minus(known)
	if len(gap.times) == 0 {
		return []int64{int64(gap.fixed)}
	}
	x, holds := c.sums.term(gap), ex.knownAt(n)
	asked := c.asked(x, holds)
	if gaps, ok := c.gaps[asked]; ok {
		return gaps
	}
	c.gaps[asked] = nil
	if found, ok := solve.Values(ex.t.opts.Deadline, maxGaps, x, holds, c.means.Ranges()); ok {
		for _, g := range found {
			c.gaps[asked] = append(c.gaps[asked], int64(g))
		}
	}
	return c.gaps[asked]
}

// byGap returns what each of gaps gives, for the one that at is from known. It
// reports false if one gives nothing.
func (c *calendar) byGap(at, known linear, gaps []int64, each func(gap int64) (*term.Term, bool)) (*term.Term, bool) {
	var result *term.Term
	for _, gap := range gaps {
		x, ok := each(gap)
		switch {
		case !ok:
			return nil, false
		case result == nil:
			result = x
		default:
			result = term.Ite(term.Eq(c.sums.term(at.minus(known)), number(gap)), x, result)
		}
	}
	return result, result != nil
}

// knownDay returns the day and second of at if that is one of a few fixed times
// from one that is known.
func (ex *exec) knownDay(n *node, at linear) (daySecond, bool) {
	c := ex.t.dates
	for _, known := range c.days {
		if !ex.isSure(n, known.when) {
			continue
		}
		gaps := ex.gaps(n, at, known.at)
		day, ok := c.byGap(at, known.at, gaps, func(gap int64) (*term.Term, bool) {
			d, ok := ex.later(n, known, gap)
			return c.sums.term(d.day), ok
		})
		if !ok {
			continue
		}
		second, _ := c.byGap(at, known.at, gaps, func(gap int64) (*term.Term, bool) {
			d, ok := ex.later(n, known, gap)
			return c.sums.term(d.second), ok
		})
		return daySecond{at: at, day: c.sums.of(day), second: c.sums.of(second), when: ex.knownAt(n)}, true
	}
	return daySecond{}, false
}

// later returns the day and second that are gap seconds after d, unless that is
// too early or too late for package time.
func (ex *exec) later(n *node, d daySecond, gap int64) (daySecond, bool) {
	if gap == 0 {
		return d, true
	}
	const most = 1 << 62
	sums := ex.t.dates.sums
	if gap < -most || gap > most || !ex.isSure(n, term.Ult(number(most/secondsPerDay), sums.term(d.day)), below(sums.term(d.day), maxDays/2)) {
		return daySecond{}, false
	}
	d.day = d.day.plus(1, fixedSum(floorDiv(gap, secondsPerDay)))
	if more := floorMod(gap, secondsPerDay); more != 0 {
		second := sums.term(d.second.plus(1, fixedSum(more)))
		isNext := term.Not(below(second, secondsPerDay))
		d.second = sums.of(term.Ite(isNext, term.Sub(second, number(secondsPerDay)), second))
		d.day = d.day.plus(1, sums.of(term.Ite(isNext, number(1), number(0))))
	}
	return d, true
}

// newYear returns an unknown year.
func (ex *exec) newYear() date {
	c, d := ex.t.dates, date{isYear: true}
	x, y := (*term.Term)(nil), (*term.Term)(nil)
	x, d.century = ex.t.unknownNumber("century", 34)
	y, d.cyear = ex.t.unknownNumber("year of century", 7)
	d.unknowns = []*term.Term{x, y}
	quarter := func(times int64, x *term.Term) *term.Term { return term.Lshr(term.Mul(number(times), x), number(2)) }
	d.first = c.sums.of(term.Add(quarter(146097, d.century), quarter(1461, d.cyear)))
	return d
}

// year returns the year that d is in, counted like marchYears.
func (d date) year() *term.Term { return term.Add(term.Mul(number(100), d.century), d.cyear) }

// has is whether the year d has a day this many after its first. It ends in
// February, which may have 29 days.
func (d date) has(day *term.Term) *term.Term {
	isBeforeMultiple := func(x *term.Term) *term.Term { return term.Eq(term.BvAnd(x, number(3)), number(3)) }
	isLeap := term.And(isBeforeMultiple(d.cyear), term.Or(term.Not(term.Eq(d.cyear, number(99))), isBeforeMultiple(d.century)))
	return term.Or(below(day, 365), term.And(term.Eq(day, number(365)), isLeap))
}

// month returns the month that is day days after the start of a year in March, and
// the day of that month, as package time works them out. March is 3 here, and the
// February after it 14.
func month(day *term.Term) (fromMarch, inMonth *term.Term) {
	d := term.Add(term.Mul(number(2141), day), number(197913))
	fromMarch = term.Lshr(d, number(16))
	return fromMarch, term.Add(number(1), term.Udiv(term.BvAnd(d, number(0xffff)), number(2141)))
}

// dateOf returns the date that day is, for the call c.
func (ex *exec) dateOf(call modelledCall, day *term.Term) date {
	c, n := ex.t.dates, call.n
	at := ex.sum(n, day)
	for _, d := range c.dates {
		if !d.isYear && at.equals(d.at) && ex.isSure(n, d.when) {
			return d
		}
	}
	for _, d := range c.dates {
		if since := at.minus(d.first); ex.isSure(n, d.when, d.has(c.sums.term(since))) {
			d.at, d.day, d.isYear, d.when = at, since, false, ex.knownAt(n)
			c.dates = append(c.dates, d)
			return d
		}
	}
	d := ex.newYear()
	x, ofYear := ex.t.unknownNumber("day of year", 9)
	d.at, d.day, d.isYear = at, c.sums.of(ofYear), false
	isFar := term.Not(below(c.sums.term(at), maxDays))
	c.means = append(c.means, Meaning{
		Of:    append(d.unknowns, x),
		Range: term.And(below(d.cyear, 100), below(ofYear, 366)),
		Is:    term.Or(isFar, term.And(c.isZero(at.minus(d.first).minus(d.day)), d.has(ofYear))),
	})
	ex.limitAt(n, isFar, ex.tooFar(call))
	d.when = term.Not(isFar)
	c.dates = append(c.dates, d)
	return d
}

func (ex *exec) tooFar(c modelledCall) Site {
	return Site{Pos: position(ex.fn, c.pos()), Reason: "a date that is too long ago, or too far ahead", Remedy: "limit the inputs with prove.Given"}
}

// dayAt handles the call c to dateToAbsDays, which returns the day of a date.
func (ex *exec) dayAt(call modelledCall) (value, bool) {
	c, n := ex.t.dates, call.n
	arg := func(i int) *term.Term { return call.args[i].(*term.Term) }
	if arg(0).Kind() == term.KindConst && arg(1).Kind() == term.KindConst {
		return nil, false
	}
	year, mon, day := ex.sum(n, arg(0)), ex.sum(n, arg(1)), ex.sum(n, arg(2))
	m := c.sums.term(mon)
	if !ex.isSure(n, term.Ule(number(1), m), term.Ule(m, number(12))) {
		return nil, false
	}
	isEarly := term.Ite(below(m, 3), number(1), number(0)) // so it is in the year from March before
	marchYear := year.plus(1, fixedSum(marchYears)).minus(c.sums.of(isEarly))
	fromMarch := c.sums.term(mon.plus(12, c.sums.of(isEarly)))
	for _, d := range c.dates {
		if d.isYear {
			continue
		}
		ofYear := c.sums.term(d.day)
		dMonth, dDay := month(ofYear)
		if ex.isSure(n, d.when, term.Eq(dMonth, fromMarch), c.isZero(marchYear.minus(c.sums.of(d.year())))) {
			return c.sums.term(d.at.plus(1, day).minus(c.sums.of(dDay))), true
		}
	}
	y := ex.yearOf(call, marchYear)
	months := term.Sub(term.Mul(number(979), fromMarch), number(2919))
	before := c.sums.of(term.Lshr(months, number(5)))
	return c.sums.term(y.first.plus(1, before).plus(1, day).plus(1, fixedSum(-1))), true
}

// yearOf returns the year that is year, counted like marchYears.
func (ex *exec) yearOf(call modelledCall, year linear) date {
	c, n := ex.t.dates, call.n
	for _, d := range c.dates {
		if ex.isSure(n, d.when, c.isZero(year.minus(c.sums.of(d.year())))) {
			return d
		}
	}
	d := ex.newYear()
	isFar := term.Not(below(c.sums.term(year), maxYears))
	c.means = append(c.means, Meaning{Of: d.unknowns, Range: below(d.cyear, 100), Is: term.Or(isFar, c.isZero(year.minus(c.sums.of(d.year()))))})
	ex.limitAt(n, isFar, ex.tooFar(call))
	d.when = term.Not(isFar)
	c.dates = append(c.dates, d)
	return d
}

// weekdayOf returns which day of the week day is, for the call c.
func (ex *exec) weekdayOf(call modelledCall, day *term.Term) *term.Term {
	c, n := ex.t.dates, call.n
	at := ex.sum(n, day)
	if w := ex.knownWeekday(n, at); w != nil {
		return w
	}
	x, of := ex.t.unknownNumber("weekday", 3)
	is := ex.result(n, call.in, closure{fn: call.callee}, []value{c.sums.term(at)}).(*term.Term)
	c.means = append(c.means, Meaning{Of: []*term.Term{x}, Range: below(of, 7), Is: term.Eq(of, is)})
	c.weeks = append(c.weeks, weekday{day: at, of: of})
	return of
}

// knownWeekday is like knownDay, for the day of the week. It returns nil if that
// isn't known.
func (ex *exec) knownWeekday(n *node, at linear) *term.Term {
	c := ex.t.dates
	for _, w := range c.weeks {
		if !ex.isSure(n, below(c.sums.term(at), maxDays), below(c.sums.term(w.day), maxDays)) {
			continue
		}
		if of, ok := c.byGap(at, w.day, ex.gaps(n, at, w.day), func(gap int64) (*term.Term, bool) {
			moved := term.Add(w.of, number(floorMod(gap, 7)))
			return term.Ite(below(moved, 7), moved, term.Sub(moved, number(7))), true
		}); ok {
			return of
		}
	}
	return nil
}
