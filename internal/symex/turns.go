package symex

import (
	"go/token"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// Goroutines that share a variable by way of a mutex, or of package atomic, take
// turns with it, in any order. Here is why it is enough to carry out each of
// them in full, one after another, in every order of that kind.
//
// Say that each goroutine locks a mutex once. What it does before that, and
// after it unlocks it, can't clash with anything that another does at the same
// time, or the code has gone past a limit. So those steps can be moved past the
// others' until each goroutine does all that it does in one go, at the time when
// it had the mutex. (This is Lipton's reduction.) A goroutine that has more than
// one turn that matters goes past a limit.
//
// Whether a turn matters is seen while following the goroutine: something that it
// does would clash with what another did, but for the mutex. Until then, one
// order stands for all of them.

// turns is what a thread needs so that it can be carried out in other orders.
type turns struct {
	of  *thread                 // itself, or the one that this is another run of
	in  ssa.CallInstruction     // what starts it
	run func(ex *exec, n *node) // carries it out

	when    *term.Term // when the code gets to where it starts
	isInner bool       // whether another goroutine starts it
	before  memory     // what was in memory when it started, but for what those that were running then did; unset if isInner
	isOff   *term.Term // when before is wrong, as others that add to the same variable are over; see undone
	ahead   []*thread  // the goroutines that did all they do before this run
	again   []*thread  // the runs in other orders
	mates   []*thread  // the goroutines that it was put in every order with

	addsToo []*thread // those that add to the same variable at the same time, with nil for the property itself

	locked, unlocked []locking
	counted          []counted
	waited           *term.Term // when it waits for a goroutine that it didn't start
}

// locking is when a goroutine locks or unlocks a mutex.
type locking struct {
	lock     target
	isShared bool // whether others may have it at the same time, as with RLock
	at       int  // how many things the goroutine had used before that
	when     *term.Term
}

// counted is what a goroutine adds to a count that others use too.
type counted struct {
	at    target
	delta *term.Term // 0 where it doesn't get that far
}

// maxTurns is how many goroutines can take turns. The work is more than doubled
// by each.
const maxTurns = 5

// runs returns every run of the goroutine that t is.
func (t *thread) runs() []*thread { return append([]*thread{t}, t.again...) }

// turn returns the goroutine being followed, or the one that started it, or nil
// for the property itself.
func (v *threadsVal) turn() *thread {
	if len(v.watch.inside) == 0 {
		return nil
	}
	return v.watch.inside[0]
}

// runsBefore returns the runs of r that may be of the same order as the code
// being followed, and come before it there.
func (v *threadsVal) runsBefore(r running) []*thread {
	now := v.turn()
	if now == nil {
		return r.runs()
	}
	if r.isInner {
		return r.runs()
	}
	if !slices.Contains(now.ahead, r.thread) {
		return nil // its turn comes later
	}
	comesLater := func(t *thread) bool {
		// One that isn't running any more was over before now started.
		isRunning := slices.ContainsFunc(v.running, func(o running) bool { return o.thread == t })
		return t == now.of || isRunning && !slices.Contains(now.ahead, t)
	}
	return slices.DeleteFunc(r.runs(), func(run *thread) bool { return slices.ContainsFunc(run.ahead, comesLater) })
}

// inTurn is when the goroutine being followed can only use a variable as how says
// after run is over with its use i of that, even though they clash. If that and
// same can hold, the order of the two matters.
func (v *threadsVal) inTurn(run *thread, i int, how usage, same *term.Term) *term.Term {
	now := v.turn()
	if now == nil || len(v.watch.inside) > 1 || run.isInner {
		return term.False()
	}
	inTurn := term.False()
	contest := func(lock target, when *term.Term) {
		inTurn = term.Or(inTurn, when)
		if term.And(same, when).IsFalse() {
			return
		}
		v.watch.isTurn = true
		if !slices.ContainsFunc(v.watch.contested, lock.sameVariable) {
			v.watch.contested = append(v.watch.contested, lock)
		}
	}
	for _, done := range run.unlocked {
		for _, got := range now.locked {
			if done.at > i && done.lock.sameVariable(got.lock) && (!done.isShared || !got.isShared) {
				contest(done.lock, term.And(done.when, got.when))
			}
		}
	}
	if u := run.uses[i]; !inTurn.IsTrue() && u.how.isAtomic() && how.isAtomic() {
		contest(u.tg, term.True())
	}
	return inTurn
}

// holds is when t has a mutex locked, given all that it did so far.
func (t *thread) holds() *term.Term {
	holds := term.False()
	for i := range t.locked {
		holds = term.Or(holds, t.stillHas(i))
	}
	return holds
}

// stillHas is when t has yet to unlock what it locked i-th.
func (t *thread) stillHas(i int) *term.Term {
	got := t.locked[i]
	has := got.when
	for _, done := range t.unlocked {
		if done.lock.sameVariable(got.lock) && done.isShared == got.isShared && done.at >= got.at {
			has = without(has, done.when)
		}
	}
	return has
}

// without is when cond holds and part doesn't.
func without(cond, part *term.Term) *term.Term {
	if cond == part || part.IsTrue() {
		return term.False()
	}
	return term.And(cond, term.Not(part))
}

// waitsInTurn records that the code at pos waits for others that use group. If
// it has a mutex locked, they may be waiting for that.
func (ex *exec) waitsInTurn(n *node, group target, pos token.Pos) {
	now := n.mem.threads().turn()
	if now == nil {
		return
	}
	if _, isOlder := now.start[group.obj]; !isOlder {
		return
	}
	ex.limitAt(n, now.holds(), Site{
		Pos:    position(ex.fn, pos),
		Reason: "a goroutine waits for others with a mutex locked, which they may need",
		Remedy: "unlock it first",
	})
	now.waited = term.Or(now.waited, ex.since(now, n))
}

// countedInTurn records that the code at n adds delta to the count at at. It
// reports whether that has been done already, by another run of the goroutine.
func (ex *exec) countedInTurn(n *node, at target, delta *term.Term) bool {
	now := n.mem.threads().turn()
	if now == nil {
		return false
	}
	if _, isOlder := now.start[at.obj]; !isOlder {
		return false
	}
	now.counted = append(now.counted, counted{at, term.Ite(ex.since(now, n), delta, term.Int(64, 0))})
	return now.of != now
}

// counts returns all that t adds to the count at at.
func (t *thread) counts(at target) *term.Term {
	sum := term.Int(64, 0)
	for _, c := range t.counted {
		if c.at.sameVariable(at) {
			sum = term.Add(sum, c.delta)
		}
	}
	return sum
}

// recount makes mem hold what now does for each count that rs add to, which only
// the first run of each changes.
func recount(rs []running, mem, now memory) {
	for _, r := range rs {
		for _, run := range r.runs() {
			for _, c := range run.counted {
				mem[c.at.obj] = replaced(mem[c.at.obj], c.at.path, now.peek(c.at))
			}
		}
	}
}

// undone returns what memory at n would hold if rs had done nothing, and when that
// is wrong. Nothing else has written to the same variables since the last of them
// started, or it would clash, but others that are over may have added to them with
// package atomic.
func (ex *exec) undone(n *node, rs []running) (mem memory, isOff *term.Term) {
	mem, isOff = maps.Clone(n.mem), term.False()
	for _, r := range rs {
		off := r.isOff
		for _, by := range r.addsToo {
			isOver := term.True()
			for _, other := range rs {
				if other.thread == by {
					isOver = without(isOver, other.when)
				}
			}
			off = term.Or(off, isOver)
		}
		isOff = term.Or(isOff, term.And(r.when, off))
		for _, run := range r.runs() {
			for _, u := range run.uses {
				if !u.how.changes() {
					continue
				}
				was, now := heldBefore(rs, u.tg), mem.peekIfThere(u.tg)
				if was == nil || now == nil { // made by r, such as an element that append made room for
					continue
				}
				did := leftOf(all(r.when, u.when, u.tg.when), n.reach)
				mem[u.tg.obj] = replaced(mem.peek(target{obj: u.tg.obj}), u.tg.path, ite(did, was, now))
			}
		}
	}
	return mem, isOff
}

// heldBefore returns what tg held when the last of rs started, but for what those
// before it had done, or nil if it wasn't there yet. It can't be what tg held when
// one before that started, as the property may have changed it since: the others may
// only use it once they have seen what the last one did.
func heldBefore(rs []running, tg target) value {
	var held value
	for _, r := range rs {
		if v := r.before.peekIfThere(tg); v != nil {
			held = iteIfKnown(r.when, v, held)
		}
	}
	return held
}

// iteIfKnown is "if cond then a else b", or a if b is nil.
func iteIfKnown(cond *term.Term, a, b value) value {
	if b == nil || a == b {
		return a
	}
	return ite(cond, a, b)
}

// peekIfThere is peek, or nil if there is no such variable, or tg is an element
// past the end of an array.
func (m memory) peekIfThere(tg target) value {
	if _, ok := m[tg.obj]; !ok && tg.obj.fixed == nil {
		return nil
	}
	v := m.peek(target{obj: tg.obj})
	for _, i := range tg.path {
		if whole, ok := v.(*compositeVal); ok && i >= len(whole.parts) {
			return nil
		}
		v = partOf(v, i)
	}
	return v
}

// leftOf returns what is left to hold for cond where known does.
func leftOf(cond, known *term.Term) *term.Term {
	is := map[*term.Term]bool{}
	var add func(t *term.Term)
	add = func(t *term.Term) {
		if t.Kind() == term.KindAnd {
			add(t.Args()[0])
			add(t.Args()[1])
		}
		is[t] = true
	}
	add(known)
	var left func(t *term.Term) *term.Term
	left = func(t *term.Term) *term.Term {
		switch {
		case is[t]:
			return term.True()
		case t.Kind() == term.KindAnd:
			return term.And(left(t.Args()[0]), left(t.Args()[1]))
		}
		return t
	}
	return left(cond)
}

// takeTurns puts what the goroutines running at n do in every order. The last of
// them, th, has just been carried out after the others, which had been put in
// every order without it.
func (ex *exec) takeTurns(n *node, th *thread) {
	v := n.mem.threads()
	limit := func(when *term.Term, reason, remedy string) {
		ex.limitAt(n, when, Site{Pos: th.pos, Reason: reason, Remedy: remedy})
	}
	if len(v.running) > maxTurns {
		limit(term.True(), "too many goroutines take turns to cover every order", "prove it for fewer, with prove.MaxLength or prove.Given")
		return
	}
	for _, r := range v.running {
		isLate := v.isSplit
		if r.after > 0 || r.isInner {
			isLate = term.True()
		}
		limit(term.And(r.when, isLate), "a goroutine may still take turns with one that was waited for", "wait for both, or neither")
	}
	limit(th.isOff, "goroutines that take turns add to a variable that is also added to outside them", "wait for them first")

	end, isChoice := ex.everyOrder(n, th)
	al := newAlike(n.reach, ex.t.giveUpIfLate)
	for _, r := range v.running {
		for _, run := range r.runs() {
			for _, c := range slices.Concat(r.counted, run.counted) {
				isSame := al.sameTerm(run.counts(c.at), r.counts(c.at))
				limit(all(r.when, run.when, term.Not(isSame)), "how often a goroutine calls Done depends on which goroutine goes first", "call it with defer")
			}
			limit(run.goesTwice(v.watch.contested), "a goroutine locks a mutex, or uses package atomic, more than once, and others may do so in between", "do it all in one go, with the mutex locked")
			limit(run.waited, "goroutines that wait for each other take turns", "wait outside them")
		}
		for _, other := range v.running {
			if other.thread != r.thread {
				r.mates = append(r.mates, other.thread)
			}
		}
	}
	end[threadsAt] = v
	n.mem = end
	if isChoice {
		// First, as this says more than what an append in one of them depends on.
		ex.out.guesses = slices.Concat([]Site{{
			When:   n.reach,
			Pos:    th.pos,
			Reason: "the result depends on which goroutine goes first, which Go doesn't promise",
			Remedy: "make the rule the same for any order",
		}}, ex.out.guesses) // rather than slices.Insert, which could move those that markPlace keeps
	}
}

// everyOrder returns what memory may hold once the goroutines running at n are
// over, in any order. It reports whether that depends on the order. th is the last
// of them; see takeTurns.
func (ex *exec) everyOrder(n *node, th *thread) (mem memory, isChoice bool) {
	running := n.mem.threads().running
	last := len(running) - 1
	every, done := 1<<len(running)-1, 1<<last
	mems := make([]memory, every+1) // for each set of the goroutines, by bit, what is in memory once those are over
	mems[0], mems[every&^done], mems[every] = th.before, th.start, n.mem
	for set := 1; set <= every; set++ {
		if set == every&^done {
			continue
		}
		for i, r := range running {
			earlier := set &^ (1 << i)
			if set == earlier || set == every && i == last {
				continue
			}
			end := ex.runAgain(n, r, mems[earlier], running, earlier)
			if mems[set] == nil {
				mems[set] = end
				continue
			}
			if set == every {
				recount(running, end, n.mem)
			}
			either, differs := ex.eitherOrder(n, mems[set], end)
			mems[set], isChoice = either, isChoice || differs
		}
	}
	return mems[every], isChoice
}

// splitBy is when waiting for group is over for only some of the goroutines that
// took turns.
func (v *threadsVal) splitBy(group target) *term.Term {
	split := term.False()
	for _, r := range v.running {
		for _, mate := range v.running {
			if slices.Contains(r.mates, mate.thread) {
				over, left := v.knows(hasEnded, r.thread, group).when, v.knows(hasEnded, mate.thread, group).when
				split = term.Or(split, term.And(term.And(r.when, over), without(mate.when, left)))
			}
		}
	}
	return split
}

// goesTwice is when t has more than one turn with any of contested.
func (t *thread) goesTwice(contested []target) *term.Term {
	once, twice := term.False(), term.False()
	turn := func(at target, when *term.Term) {
		if slices.ContainsFunc(contested, at.sameVariable) {
			twice = term.Or(twice, term.And(once, when))
			once = term.Or(once, when)
		}
	}
	for _, l := range t.locked {
		turn(l.lock, l.when)
	}
	for _, u := range t.uses {
		if u.how.isAtomic() {
			turn(u.tg, term.And(u.when, u.tg.when))
		}
	}
	return twice
}

// runAgain carries out the goroutine r once more at n, starting with mem, and
// returns what is in memory then. earlier says which of rs come before it.
func (ex *exec) runAgain(n *node, r running, mem memory, rs []running, earlier int) memory {
	at := n.when(r.when)
	at.mem = maps.Clone(mem)
	run := &thread{pos: r.pos}
	run.turns = turns{of: r.thread, in: r.in, run: r.run, waited: term.False()}
	for i, other := range rs {
		if earlier&(1<<i) != 0 {
			run.ahead = append(run.ahead, other.thread)
		}
	}
	others := *n.mem.threads()
	others.running = slices.DeleteFunc(slices.Clone(rs), func(o running) bool { return o.thread == r.thread })
	at.mem[threadsAt] = &others
	ex.carryOut(at, run)
	r.again = append(r.again, run)

	after := at.mem.threads()
	more := term.False()
	for _, f := range after.facts {
		if f.what == hasEnded && f.by == run {
			more = term.Or(more, term.And(f.when, run.doesMoreAfter(f.after)))
		}
	}
	if len(after.running) > len(others.running) {
		more = term.True()
	}
	ex.limitAt(at, more, Site{
		Pos:    r.pos,
		Reason: "a goroutine that takes turns with others does more after it says that it is over",
		Remedy: "call Done with defer, before anything else",
	})
	if r.when.IsTrue() {
		return at.mem
	}
	return eitherMemory(r.when, at.mem, mem)
}

// eitherOrder returns what memory at n may hold where a goroutine that goes last may be
// either of two, which leave a and b. It reports whether that makes a difference.
func (ex *exec) eitherOrder(n *node, a, b memory) (mem memory, differs bool) {
	mem = maps.Clone(a)
	maps.Copy(mem, b) // each may have made some
	var first *term.Term
	al := newAlike(n.reach, ex.t.giveUpIfLate)
	for obj := range mem {
		x, y := a.peekIfThere(target{obj: obj}), b.peekIfThere(target{obj: obj})
		if x == nil || y == nil || obj == threadsAt || al.sameValue(x, y) {
			continue
		}
		if first == nil {
			first = ex.t.unknown("goes first")
		}
		mem[obj] = ite(first, x, y)
	}
	return mem, first != nil
}
