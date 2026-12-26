package symex

import (
	"fmt"
	"go/token"
	"maps"
	"path/filepath"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// Go may run goroutines in any order, and switch between them at any point.
// The code here only follows one order: it carries out each goroutine in full
// where it starts. That stands for every order as long as no goroutine uses a
// variable at the same time as anything else, unless both only read it. Every
// step can then be moved past those of the others without changing what it
// does. So each use of a variable is compared with what the goroutines that may
// still be running did, and the code has gone past a limit where they clash.
//
// Goroutines that lock a mutex wait for each other, so what they did before
// unlocking it is over for whichever locks it next. Their order can then matter
// without any clash; see turns.go. Those that wait for each other in a way that
// isn't described here, such as with a channel, are unsupported.

// threadsVal is what is known of the goroutines at one point in the code.
type threadsVal struct {
	watch   *watch
	running []running // those that nothing has waited for
	facts   []fact
	// isSplit is when only some of those that took turns have been waited for.
	isSplit *term.Term
}

// running is a goroutine that may be running still, if when holds. What it did
// up to use number after is over.
type running struct {
	*thread
	when  *term.Term
	after int
}

// thread is a goroutine.
type thread struct {
	pos    token.Position // where it starts
	uses   []use
	usesOf map[*object][]int // which of uses are of each object, in order
	start  memory            // what was in memory when it started
	placed int               // how many of uses have their when
	depth  int               // how many calls it started inside
	turns
}

// use is something done with a variable.
type use struct {
	tg   target
	how  usage
	when *term.Term // when the code gets to it, or true if that isn't known
}

// usage is how code uses a variable. The last three are for one that goroutines
// are waited for with.
type usage int

const (
	reads  usage = iota
	writes       // or both reads and writes
	looks        // reads with package atomic
	swaps        // writes with package atomic
	bumps        // adds with package atomic, without looking at the result
	locks        // locks or unlocks it
	fails        // may set the error of a group, whose Wait reads it
	adds         // says that there is more to wait for
	ends         // says that some of it is over
	waits        // waits for all of it to be over
)

// changes reports whether u may change what goroutines have in common, other than
// how much there is to wait for.
func (u usage) changes() bool { return u == writes || u == swaps || u == bumps || u == fails }

// isAtomic reports whether u is by way of package atomic.
func (u usage) isAtomic() bool { return u == looks || u == swaps || u == bumps }

// watch is what the goroutines have in common.
type watch struct {
	inside  []*thread // the goroutine being followed, after those that it started in
	clashes []clash   // those found since the last call to exec.placeUses
	limits  map[*object]groupLimit
	// contested has each mutex, or variable that package atomic changes, where the
	// goroutine that gets to it first can matter.
	contested []target
	isTurn    bool // whether that was so for the goroutine being followed
}

// clash is when a use may happen at the same time as one by a goroutine.
type clash struct {
	when *term.Term
	with *thread
}

// fact is something that by, or the property itself if that is nil, has done to
// tg, if when holds.
type fact struct {
	what  factKind
	by    *thread
	tg    target
	when  *term.Term
	after int // how many things by had used before that
}

type factKind int

const (
	hasEnded   factKind = iota // said that it is over, to what others wait for it with
	hasSeenEnd                 // seen that a context is over
)

// threadsAt is where memory holds the threadsVal.
var threadsAt = &object{name: "goroutines"}

// threads returns what m knows of the goroutines, or nil if code there can't start
// any, such as what works out the first value of a package-level variable.
func (m memory) threads() *threadsVal {
	v, _ := m[threadsAt].(*threadsVal)
	return v
}

// allowThreads lets code that starts with m start goroutines.
func (m memory) allowThreads() {
	m[threadsAt] = &threadsVal{watch: &watch{limits: map[*object]groupLimit{}}, isSplit: term.False()}
}

// current returns the goroutine being followed, or nil for the property itself.
func (v *threadsVal) current() *thread {
	if len(v.watch.inside) == 0 {
		return nil
	}
	return v.watch.inside[len(v.watch.inside)-1]
}

// iteThreads is "if cond then a else b".
func iteThreads(cond *term.Term, a, b *threadsVal) *threadsVal {
	v := &threadsVal{watch: a.watch, isSplit: term.Ite(cond, a.isSplit, b.isSplit)}
	for _, r := range a.running {
		r.when = term.And(cond, r.when)
		v.running = append(v.running, r)
	}
	for _, r := range b.running {
		r.when = term.And(term.Not(cond), r.when)
		v.running = append(v.running, r)
	}
	v.running = joinedUp(v.running)
	for _, f := range a.facts {
		f.when = term.And(cond, f.when)
		v.facts = append(v.facts, f)
	}
	for _, f := range b.facts {
		f.when = term.And(term.Not(cond), f.when)
		v.facts = withFact(v.facts, f)
	}
	return v
}

// joinedUp returns rs with one entry for each thread and place it got to.
func joinedUp(rs []running) []running {
	var out []running
	for _, r := range rs {
		i := slices.IndexFunc(out, func(o running) bool { return o.thread == r.thread && o.after == r.after })
		if r.when.IsFalse() {
			continue
		}
		if i < 0 {
			out = append(out, r)
			continue
		}
		out[i].when = term.Or(out[i].when, r.when)
	}
	return out
}

// withFact returns facts and f. Where that is known already, whichever was so
// after fewer uses counts.
func withFact(facts []fact, f fact) []fact {
	facts = slices.Clone(facts)
	for i, g := range facts {
		if g.what == f.what && g.by == f.by && g.tg.sameVariable(f.tg) {
			facts[i].when, facts[i].after = term.Or(g.when, f.when), min(g.after, f.after)
			return facts
		}
	}
	return append(facts, f)
}

// knows returns the fact that by has done what to tg.
func (v *threadsVal) knows(what factKind, by *thread, tg target) fact {
	for _, f := range v.facts {
		if f.what == what && f.by == by && f.tg.sameVariable(tg) {
			return f
		}
	}
	return fact{what: what, by: by, tg: tg, when: term.False()}
}

// learns records that the goroutine being followed has done what to tg.
func (m memory) learns(what factKind, tg target, when *term.Term) {
	v := *m.threads()
	f := fact{what: what, by: v.current(), tg: tg, when: when}
	if f.by != nil {
		f.after = len(f.by.uses)
	}
	v.facts = withFact(v.facts, f)
	m[threadsAt] = &v
}

// used records that the code uses tg, and any clash with what goroutines that
// may still be running did.
func (m memory) used(tg target, how usage) {
	v := m.threads()
	if v == nil || len(v.watch.inside)+len(v.running) == 0 {
		return
	}
	for _, th := range v.watch.inside {
		th.usesOf[tg.obj] = append(th.usesOf[tg.obj], len(th.uses))
		th.uses = append(th.uses, use{tg, how, term.True()})
	}
	for _, r := range v.running {
		either := term.False()
		for _, run := range v.runsBefore(r) {
			for _, i := range run.usesOf[tg.obj] {
				u := run.uses[i]
				if i < r.after || !u.tg.overlaps(tg) {
					continue
				}
				if u.how == bumps && how == bumps {
					v.bothAdd(r.thread)
				}
				if clashes(u.how, how) {
					same := all(u.when, u.tg.when, tg.when)
					either = term.Or(either, term.And(same, term.Not(v.inTurn(run, i, how, same))))
				}
			}
		}
		if when := term.And(r.when, either); !when.IsFalse() {
			v.watch.clashes = append(v.watch.clashes, clash{when, r.thread})
		}
	}
}

// bothAdd records that the code being followed adds to a variable that r adds to
// at the same time.
func (v *threadsVal) bothAdd(r *thread) {
	now := v.turn()
	if now != nil {
		now = now.of
		if !slices.Contains(now.addsToo, r) {
			now.addsToo = append(now.addsToo, r)
		}
	}
	if !slices.Contains(r.addsToo, now) {
		r.addsToo = append(r.addsToo, now)
	}
}

// overlaps reports whether a and b have any of the same variable in them.
func (a target) overlaps(b target) bool {
	shared := min(len(a.path), len(b.path))
	return a.obj == b.obj && slices.Equal(a.path[:shared], b.path[:shared])
}

// clashes reports whether it may matter which of two uses of a variable comes
// first. The code did the one that is earlier first, though they may happen the
// other way round.
//
// What says that something is over may come before or after another that does,
// or that adds to a count which it isn't counted in. But if a goroutine is the
// one to say that there is more to wait for, what waits may do so too soon.
func clashes(earlier, later usage) bool {
	switch earlier {
	case reads, looks:
		return later != reads && later != looks
	case writes, swaps:
		return true
	case bumps, locks, fails:
		return later != earlier
	case adds:
		return later != adds
	case ends:
		return later != adds && later != ends && later != waits
	default: // waits, and Go panics if a count is used again before a wait is over
		return later != waits && later != ends
	}
}

// placeUses records that n is where the code used what it did since the last
// call, and a limit, for the code at pos, where that clashes with a goroutine.
func (ex *exec) placeUses(n *node, pos token.Pos) {
	v := n.mem.threads()
	if v == nil {
		return
	}
	for _, th := range v.watch.inside {
		if th.placed == len(th.uses) {
			continue
		}
		when := ex.since(th, n)
		for ; th.placed < len(th.uses); th.placed++ {
			th.uses[th.placed].when = when
		}
	}
	if len(v.watch.clashes) == 0 {
		return
	}
	found := v.watch.clashes
	v.watch.clashes = nil
	for len(found) > 0 {
		with, either := found[0].with, term.False()
		found = slices.DeleteFunc(found, func(c clash) bool {
			if c.with == with {
				either = term.Or(either, c.when)
			}
			return c.with == with
		})
		ex.limitAt(n, either, Site{
			Pos:    position(ex.fn, pos),
			Reason: fmt.Sprintf("this uses a variable that the goroutine started at %s may be using at the same time", shortPosition(with.pos)),
			Remedy: "wait for the goroutine first, or give each goroutine a variable of its own",
			IsRace: true,
		})
	}
}

// since is when th, which is being followed, gets to n.
func (ex *exec) since(th *thread, n *node) *term.Term {
	when := n.reach
	for _, f := range ex.t.callers[th.depth:] {
		when = term.And(f.n.reach, when)
	}
	return when
}

// setAside keeps what the code used since the last call to placeUses for the
// caller to place, as what comes next may only happen for some of the inputs
// that got that far. The function it returns puts it back.
func (m memory) setAside() (putBack func()) {
	v := m.threads()
	if v == nil {
		return func() {}
	}
	for _, th := range v.watch.inside {
		th.placed = len(th.uses) // for want of anything better, they always happen
	}
	kept := v.watch.clashes
	v.watch.clashes = nil
	return func() { v.watch.clashes = append(kept, v.watch.clashes...) }
}

func shortPosition(p token.Position) string {
	return fmt.Sprintf("%s:%d", filepath.Base(p.Filename), p.Line)
}

// started handles a go statement.
func (ex *exec) started(n *node, in *ssa.Go) {
	b, isBuiltin := in.Call.Value.(*ssa.Builtin)
	if isBuiltin {
		unsupported(ex.fn, in.Pos(), "go with the built-in function "+b.Name())
	}
	callee, args := ex.value(n, in.Call.Value), ex.values(n, in.Call.Args)
	ex.inGoroutine(n, in, func(ex *exec, n *node) { ex.followed(n, in, callee, args) })
}

// inGoroutine carries out what run does in a goroutine that in, at n, starts.
func (ex *exec) inGoroutine(n *node, in ssa.CallInstruction, run func(*exec, *node)) {
	outer := n.mem.threads()
	if outer == nil {
		unsupported(ex.fn, in.Pos(), "goroutines")
	}
	defer n.mem.setAside()()
	th := &thread{pos: position(ex.fn, in.Pos())}
	th.turns = turns{of: th, run: run, in: in, isInner: outer.current() != nil, before: n.mem, isOff: term.False(), waited: term.False()}
	for _, r := range outer.running {
		th.ahead = append(th.ahead, r.thread)
	}
	if !th.isInner && len(outer.running) > 0 {
		th.before, th.isOff = ex.undone(n, outer.running)
	}
	ex.carryOut(n, th)

	// What it waited for, nothing else has.
	after := *n.mem.threads()
	after.running = slices.Concat(outer.running, slices.DeleteFunc(slices.Clone(after.running), func(r running) bool {
		return slices.ContainsFunc(outer.running, func(o running) bool { return o.thread == r.thread })
	}), []running{{thread: th, when: term.True()}})
	n.mem[threadsAt] = &after
	if !th.isInner && after.watch.isTurn {
		after.watch.isTurn = false
		ex.takeTurns(n, th)
	}
}

// carryOut does all that th does, starting with what is in memory at n.
func (ex *exec) carryOut(n *node, th *thread) {
	th.start, th.usesOf, th.depth = n.mem, map[*object][]int{}, len(ex.t.callers)
	th.when = ex.since(th, n)
	watch := n.mem.threads().watch
	watch.inside = append(watch.inside, th)
	guessing, stoppable := ex.t.guessing, n.stoppable
	panics, limits := len(ex.out.panics), len(ex.out.limits)
	n.mem = maps.Clone(n.mem)
	ex.t.guessing, n.stoppable = "a goroutine", nil // it has no part in any panic outside it

	th.run(ex, n)

	ex.placeUses(n, th.in.Pos())
	ex.t.guessing, n.stoppable = guessing, stoppable
	watch.inside = watch.inside[:len(watch.inside)-1]
	ex.refusePanics(n, panics, limits)
	ex.limitAt(n, th.holds(), Site{
		Pos:    position(ex.fn, th.in.Pos()),
		Reason: "a goroutine ends without unlocking a mutex, so another may wait for it for ever",
		Remedy: "unlock it with defer",
	})
}

// refusePanics turns the panics of a goroutine, which are those from the first
// on, into limits. Nothing outside it can recover from one, and as it stops the
// whole program, running the code can't confirm it. They go before the limits from
// firstLimit on, which may only be past since deferred calls run after a panic.
func (ex *exec) refusePanics(n *node, first, firstLimit int) {
	panics, limits := slices.Clone(ex.out.panics[first:]), slices.Clone(ex.out.limits[firstLimit:])
	ex.out.panics, ex.out.limits = ex.out.panics[:first], ex.out.limits[:firstLimit]
	for _, p := range panics {
		ex.limitAt(n, p.When, Site{
			Pos:    p.Pos,
			Reason: "a goroutine panics, which stops the whole program: " + p.Reason,
			Remedy: "to see it fail, call the function outside a goroutine",
		})
	}
	ex.out.limits = append(ex.out.limits, limits...)
}

// hasWaited records that every goroutine that said to group that it is over has
// got at least that far.
func (n *node) hasWaited(group target) {
	v := *n.mem.threads()
	v.isSplit = term.Or(v.isSplit, v.splitBy(group))
	var left []running
	for _, r := range v.running {
		ended := v.knows(hasEnded, r.thread, group)
		later := r
		later.after = max(r.after, ended.after)
		later.when = all(r.when, ended.when, r.doesMoreAfter(later.after))
		left = append(left, later)
		r.when = term.And(r.when, term.Not(ended.when))
		left = append(left, r)
	}
	v.running = joinedUp(left)
	n.mem[threadsAt] = &v
}

// doesMoreAfter is when th uses anything after its first count uses.
func (th *thread) doesMoreAfter(count int) *term.Term {
	more := term.False()
	for _, u := range th.uses[min(count, len(th.uses)):] {
		more = term.Or(more, u.when)
	}
	return more
}

// leftRunning returns a limit for when fn, a property, may return before a
// goroutine that it started is over.
func (o outcome) leftRunning(fn *ssa.Function) []Site {
	v := o.mem.threads()
	var limits []Site
	for _, c := range v.watch.clashes { // no code comes after those to place them
		limits = append(limits, Site{When: c.when, Pos: position(fn, fn.Pos()), Reason: "goroutines may use a variable at the same time"})
	}
	for _, r := range v.running {
		limits = append(limits, Site{
			When:   term.And(r.when, term.Not(term.Or(anyFires(o.panics), anyFires(o.limits)))),
			Pos:    position(fn, fn.Pos()),
			Reason: fmt.Sprintf("the goroutine started at %s may still be running when the property ends", shortPosition(r.pos)),
			Remedy: "wait for it",
		})
	}
	return limits
}

// mayBeInUse reports whether another goroutine may have a slice of the array obj.
func (m memory) mayBeInUse(obj *object) bool {
	v := m.threads()
	if th := v.current(); th != nil {
		// Others may find it by way of any variable that is older than th.
		var older []value
		for known := range th.start {
			older = append(older, pointerTo(known))
		}
		if reachableFrom(m, func(value) {}, older...)[obj] {
			return true
		}
	}
	return slices.ContainsFunc(v.running, func(r running) bool {
		_, isOlder := r.start[obj]
		return isOlder
	})
}
