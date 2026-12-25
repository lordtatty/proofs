package symex

import (
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

const (
	mutex   = "(*sync.Mutex)."
	rwMutex = "(*sync.RWMutex)."
)

// mutexCall models the mutexes of package sync, and sync.Once.
func (ex *exec) mutexCall(c modelledCall) (value, bool) {
	switch c.name {
	case mutex + "Lock", rwMutex + "Lock", rwMutex + "RLock", mutex + "Unlock", rwMutex + "Unlock", rwMutex + "RUnlock":
		typ := c.callee.Signature.Recv().Type().(*types.Pointer).Elem()
		u := mutexUse{n: c.n, m: c.args[0].(*pointerVal), typ: typ, isShared: strings.HasPrefix(c.callee.Name(), "R"), pos: c.pos()}
		if strings.HasSuffix(c.name, "nlock") {
			ex.unlock(u)
		} else {
			ex.lock(u)
		}
		return nil, true
	case "(*sync.Once).Do":
		if ex.doneOnce(c) {
			return nil, true
		}
		if !hasSource(c.callee) {
			panic(noSource(c.callee, ex.fn, c.pos()))
		}
		// Do first looks whether it is done without locking the mutex, which
		// only makes it quicker.
		for _, slow := range calledBy(c.callee) {
			if slow.Name() == "doSlow" {
				return ex.result(c.n, c.in, closure{fn: slow}, c.args), true
			}
		}
		unsupported(ex.fn, c.pos(), "this version of sync.Once")
	}
	for _, name := range []string{"Mutex", "RWMutex", "Map", "Cond", "Pool"} {
		if strings.HasPrefix(c.name, "(*sync."+name+").") {
			unsupported(ex.fn, c.pos(), "sync."+name+"."+c.callee.Name())
		}
	}
	return nil, false
}

// mutexUse is a call to a method that locks or unlocks a mutex.
type mutexUse struct {
	n        *node
	m        *pointerVal
	typ      types.Type // sync.Mutex or sync.RWMutex
	isShared bool       // whether it is RLock or RUnlock
	pos      token.Pos
}

// method returns the name of the method that u calls, which ends in name.
func (u mutexUse) method(name string) string {
	if u.isShared {
		return "R" + name
	}
	return name
}

// mutexState is what a mutex's own fields say.
type mutexState struct {
	mutex    *pointerVal // 1 while it is locked
	readers  *pointerVal // how many have locked it with RLock, or nil if it can't be
	count    *term.Term  // what readers points at
	isLocked *term.Term
	isRead   *term.Term
}

// mutexOf returns the state of the mutex that u uses, and notes that it does.
func (ex *exec) mutexOf(u mutexUse) mutexState {
	n, m := u.n, u.m
	ex.panicAt(n, m.isNil, u.pos, "nil pointer dereference")
	ex.refuseSeveral(u)
	for _, tg := range m.targets {
		n.mem.used(tg, locks)
	}
	field := func(path ...string) (at *pointerVal, holds *term.Term) {
		p, typ := m, u.typ
		for _, name := range path {
			i := fieldCalled(typ, name)
			if i < 0 {
				unsupported(ex.fn, u.pos, "this version of sync.Mutex")
			}
			p, typ = p.field(i), typ.Underlying().(*types.Struct).Field(i).Type()
		}
		if len(p.targets) == 0 { // it is always nil
			return p, term.Int(32, 0)
		}
		ex.follow(n, p, u.pos)
		return p, ex.seen(n, n.mem.look(p), typ, u.pos).(*term.Term)
	}
	isSet := func(v *term.Term) *term.Term { return term.Not(term.Eq(v, term.Int(32, 0))) }
	h := mutexState{isRead: term.False()}
	var state *term.Term
	if u.typ.String() == "sync.Mutex" {
		h.mutex, state = field("mu", "state")
		h.isLocked = isSet(state)
		return h
	}
	h.mutex, state = field("w", "mu", "state")
	h.readers, h.count = field("readerCount", "v")
	h.isLocked, h.isRead = isSet(state), isSet(h.count)
	return h
}

// refuseSeveral gives up if the mutex that u uses may be one of several while
// there are other goroutines. It goes past a limit if one of those started the
// goroutine that uses it.
func (ex *exec) refuseSeveral(u mutexUse) {
	v := u.n.mem.threads()
	if v == nil || v.turn() == nil && len(v.running) == 0 {
		return
	}
	if len(u.m.targets) != 1 || !u.m.targets[0].when.IsTrue() {
		unsupported(ex.fn, u.pos, "a mutex that may be one of several while goroutines are running")
	}
	if len(v.watch.inside) > 1 {
		ex.limitAt(u.n, term.True(), Site{
			Pos:    position(ex.fn, u.pos),
			Reason: "a goroutine that another goroutine started uses a mutex",
			Remedy: "start them all in the property, or in a function that it calls",
		})
	}
}

// look is load for symex itself to use, as peek is to at.
func (m memory) look(p *pointerVal) value {
	var conds []*term.Term
	var vals []value
	for _, tg := range p.targets {
		conds, vals = append(conds, tg.when), append(vals, m.peek(tg))
	}
	return firstWhere(conds, vals)
}

// lock handles the Lock method of a mutex, or RLock. Where goroutines are running,
// see turns.go.
func (ex *exec) lock(u mutexUse) {
	n, h := u.n, ex.mutexOf(u)
	inTheWay := h.isLocked
	if !u.isShared {
		inTheWay = term.Or(inTheWay, h.isRead)
	}
	ex.limitAt(n, inTheWay, Site{
		Pos:    position(ex.fn, u.pos),
		Reason: u.method("Lock") + " would never return, as the " + u.typ.String() + " is locked already",
		Remedy: "unlock it first",
	})
	ex.takesTurn(n, u.pos)
	if v := n.mem.threads(); v != nil && v.turn() != nil {
		now := v.turn()
		ex.limitAt(n, now.holds(), Site{
			Pos:    position(ex.fn, u.pos),
			Reason: "a goroutine locks a mutex with another one locked, so goroutines may wait for each other for ever",
			Remedy: "unlock one before locking the other",
		})
		now.locked = append(now.locked, locking{u.m.targets[0], u.isShared, len(now.uses), ex.since(now, n)})
	}
	if u.isShared {
		n.mem.put(h.readers, term.Add(h.count, term.Int(32, 1)))
		return
	}
	n.mem.put(h.mutex, term.Int(32, 1))
}

// takesTurn records that the property itself locks a mutex, or unlocks one, at
// pos. That goes past a limit while a goroutine that locks one may be running, as
// only goroutines are put in every order.
func (ex *exec) takesTurn(n *node, pos token.Pos) {
	v := n.mem.threads()
	if v == nil || v.turn() != nil {
		return
	}
	others := term.False()
	for _, r := range v.running {
		if slices.ContainsFunc(r.runs(), func(run *thread) bool { return len(run.locked) > 0 }) {
			others = term.Or(others, r.when)
		}
	}
	ex.limitAt(n, others, Site{
		Pos:    position(ex.fn, pos),
		Reason: "this uses a mutex while goroutines that lock one may be running",
		Remedy: "wait for them first",
	})
}

// unlock handles the Unlock method of a mutex, or RUnlock.
func (ex *exec) unlock(u mutexUse) {
	n, h := u.n, ex.mutexOf(u)
	isHeld := h.isLocked
	if u.isShared {
		isHeld = h.isRead
	}
	ex.limitAt(n, term.Not(isHeld), Site{ // it can't be recovered from
		Pos:    position(ex.fn, u.pos),
		Reason: u.method("Unlock") + " stops the whole program, as the " + u.typ.String() + " isn't locked",
		Remedy: "lock it first",
	})
	ex.takesTurn(n, u.pos)
	if v := n.mem.threads(); v != nil && v.turn() != nil {
		now, tg := v.turn(), u.m.targets[0]
		done := locking{tg, u.isShared, len(now.uses), ex.since(now, n)}
		has := term.False()
		for i, got := range now.locked {
			if got.lock.sameVariable(tg) && got.isShared == u.isShared {
				has = term.Or(has, now.stillHas(i))
			}
		}
		ex.limitAt(n, term.Not(has), Site{
			Pos:    position(ex.fn, u.pos),
			Reason: "a goroutine unlocks a mutex that another may have locked",
			Remedy: "lock and unlock it in the same goroutine",
		})
		now.unlocked = append(now.unlocked, done)
	}
	if u.isShared {
		n.mem.put(h.readers, term.Sub(h.count, term.Int(32, 1)))
		return
	}
	n.mem.put(h.mutex, term.Int(32, 0))
}

// atomicCall models the functions of package sync/atomic for numbers, which the
// methods of its types call.
func (ex *exec) atomicCall(c modelledCall) (value, bool) {
	name, ok := strings.CutPrefix(c.name, "sync/atomic.")
	if !ok {
		if strings.HasPrefix(c.name, "(*sync/atomic.Value).") {
			unsupported(ex.fn, c.pos(), "atomic.Value")
		}
		return nil, false
	}
	if hasSource(c.callee) {
		return nil, false // it helps the others
	}
	n, p := c.n, c.args[0].(*pointerVal)
	ex.panicAt(n, p.isNil, c.pos(), "nil pointer dereference")
	elem := c.callee.Signature.Params().At(0).Type().(*types.Pointer).Elem()
	if _, isNumber := elem.Underlying().(*types.Basic); !isNumber || elem.Underlying() == types.Typ[types.UnsafePointer] {
		unsupported(ex.fn, c.pos(), "this function of package sync/atomic")
	}
	was := zeroValue(ex.fn, elem, c.pos()).(*term.Term)
	if len(p.targets) > 0 {
		ex.follow(n, p, c.pos())
		for _, tg := range p.targets {
			tg.obj.touched.reads(tg)
		}
		was = ex.seen(n, n.mem.look(p), elem, c.pos()).(*term.Term)
	}
	did, ok := atomicOp(strings.TrimRight(name, "0123456789"), was, c.args)
	if !ok {
		unsupported(ex.fn, c.pos(), "this function of package sync/atomic")
	}
	if did.how == bumps && ex.usesResult(c.in) {
		did.how = swaps
	}
	for _, tg := range p.targets {
		n.mem.used(tg, did.how)
	}
	if did.how != looks {
		n.mem.put(p, did.now)
	}
	return did.result, true
}

// atomicUse is what a function of package sync/atomic does to a number.
type atomicUse struct {
	how    usage
	now    *term.Term
	result value
}

// atomicOp returns what the function called name, but for the size at its end, does
// to a number that was was, given the arguments of the call. It reports whether
// there is one for numbers called that.
func atomicOp(name string, was *term.Term, args []value) (atomicUse, bool) {
	arg := func(i int) *term.Term { return args[i].(*term.Term) }
	name = strings.TrimSuffix(strings.TrimSuffix(strings.TrimSuffix(name, "ptr"), "Int"), "Uint")
	switch name {
	case "Load":
		return atomicUse{looks, was, was}, true
	case "Store":
		return atomicUse{swaps, arg(1), nil}, true
	case "Add":
		sum := term.Add(was, arg(1))
		return atomicUse{bumps, sum, sum}, true
	case "Swap":
		return atomicUse{swaps, arg(1), was}, true
	case "And":
		return atomicUse{swaps, term.BvAnd(was, arg(1)), was}, true
	case "Or":
		return atomicUse{swaps, term.BvOr(was, arg(1)), was}, true
	case "CompareAndSwap":
		isSame := term.Eq(was, arg(1))
		return atomicUse{swaps, term.Ite(isSame, arg(2), was), isSame}, true
	}
	return atomicUse{}, false
}

// usesResult reports whether anything may use the result of the call in, which
// may be inside a method that only passes it on.
func (ex *exec) usesResult(in ssa.CallInstruction) bool {
	for i := len(ex.t.callers); ; i-- {
		call, ok := in.(*ssa.Call)
		if !ok {
			return false // with go or defer
		}
		isPassedOn := false
		for _, user := range *call.Referrers() {
			switch user.(type) {
			case *ssa.DebugRef:
			case *ssa.Return:
				isPassedOn = true
			default:
				return true
			}
		}
		if !isPassedOn {
			return false
		}
		if i == 0 || call.Parent().Pkg == nil || call.Parent().Pkg.Pkg.Path() != "sync/atomic" {
			return true
		}
		in, ok = ex.t.callers[i-1].instr.(ssa.CallInstruction)
		if !ok {
			return true
		}
	}
}
