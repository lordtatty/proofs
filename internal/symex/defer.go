package symex

import (
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// deferVal is the calls that a function has deferred so far, in order.
type deferVal struct {
	calls []deferredCall
}

// deferredCall is a call made by in, if it got that far, with the function and
// arguments as they were then.
type deferredCall struct {
	when   *term.Term
	in     *ssa.Defer
	callee value // nil for a built-in function
	args   []value
	id     *object // the same in every copy of this call
}

// iteDefers is "if cond then a else b".
func iteDefers(cond *term.Term, a, b *deferVal) *deferVal {
	v := &deferVal{}
	shared := 0
	for shared < min(len(a.calls), len(b.calls)) && a.calls[shared].id == b.calls[shared].id {
		d := a.calls[shared]
		d.when = term.Ite(cond, d.when, b.calls[shared].when)
		v.calls = append(v.calls, d)
		shared++
	}
	for _, d := range a.calls[shared:] {
		d.when = term.And(cond, d.when)
		v.calls = append(v.calls, d)
	}
	for _, d := range b.calls[shared:] {
		d.when = term.And(term.Not(cond), d.when)
		v.calls = append(v.calls, d)
	}
	return v
}

// usesDefer reports whether fn has a defer statement.
func usesDefer(fn *ssa.Function) bool {
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if _, ok := instr.(*ssa.Defer); ok {
				return true
			}
		}
	}
	return false
}

// isLoopBody reports whether fn is the body of a range over a function, which
// is part of the function around it as far as defer and recover go.
func isLoopBody(fn *ssa.Function) bool { return fn.Synthetic == "range-over-func yield" }

// postpone handles a defer statement.
func (ex *exec) postpone(n *node, in *ssa.Defer) {
	if isLoopBody(ex.fn) {
		unsupported(ex.fn, in.Pos(), "defer inside a range over a function")
	}
	d := deferredCall{when: term.True(), in: in, args: ex.values(n, in.Call.Args), id: &object{name: "defer"}}
	if _, ok := in.Call.Value.(*ssa.Builtin); !ok {
		d.callee = ex.value(n, in.Call.Value)
	}
	if in.Call.IsInvoke() {
		ex.panicAt(n, d.callee.(*interfaceVal).isNil, in.Pos(), "nil pointer dereference")
	}
	calls := n.mem[ex.deferred].(*deferVal).calls
	n.mem[ex.deferred] = &deferVal{calls: append(slices.Clip(calls), d)}
}

// runDeferred makes the deferred calls as the function returns, last first.
func (ex *exec) runDeferred(n *node) {
	calls := n.mem[ex.deferred].(*deferVal).calls
	for i, call := range slices.Backward(calls) {
		n.mem[ex.deferred] = &deferVal{calls: calls[:i]}
		if call.when.IsFalse() {
			continue
		}
		path := n.when(call.when)
		ex.callDeferred(path, call, term.False(), &interfaceVal{isNil: term.True()})
		n.mem = eitherMemory(call.when, path.mem, n.mem)
	}
}

// callDeferred makes the deferred call d, while the function that deferred it
// may be panicking, with a value. It returns when that panic goes on, given
// what is in memory after the call.
func (ex *exec) callDeferred(n *node, d deferredCall, panicking *term.Term, with *interfaceVal) (goesOn func(memory) *term.Term) {
	n.stoppable = &object{name: "panic"}
	n.mem[n.stoppable] = &compositeVal{parts: []value{panicking, with}}
	defer n.mem.setAside()()
	defer func() { ex.placeUses(n, d.in.Pos()) }()
	goesOn = func(mem memory) *term.Term { return mem[n.stoppable].(*compositeVal).parts[0].(*term.Term) }

	b, ok := d.in.Call.Value.(*ssa.Builtin)
	if !ok {
		ex.followed(n, d.in, d.callee, d.args)
		return goesOn
	}
	switch arg := d.in.Call.Args; b.Name() {
	case "delete":
		if !compares(arg[1].Type(), types.IsInterface) {
			ex.deleteEntry(n, d.args[0].(*pointerVal), d.args[1], mapType(arg[0].Type()), d.in.Pos())
			return goesOn
		}
	case "clear":
		if m, ok := d.args[0].(*pointerVal); ok {
			ex.clearMap(n, m)
			return goesOn
		}
	}
	unsupported(ex.fn, d.in.Pos(), "defer with the built-in function "+b.Name())
	return nil
}

// afterPanics makes the deferred calls once the function has panicked, from
// what was in memory then. If one of them stops the panic, the function
// returns with whatever its results are by then.
func (ex *exec) afterPanics(entry *node) {
	goingOn := ex.out.panics
	if anyFires(goingOn).IsFalse() {
		return
	}
	with, mem := firstPanic(goingOn, nil, nil)
	n := &node{block: entry.block, env: entry.env, reach: anyFires(goingOn), mem: mem}

	calls := n.mem[ex.deferred].(*deferVal).calls
	for i, d := range slices.Backward(calls) {
		n.mem[ex.deferred] = &deferVal{calls: calls[:i]}

		if d.when.IsFalse() {
			continue
		}
		// The code goes on after the panics so far, so they aren't in out.
		ex.out.panics = nil
		path := n.when(d.when)
		goesOn := ex.callDeferred(path, d, anyFires(goingOn), with)
		again := ex.out.panics

		var newer *interfaceVal
		newer, mem = firstPanic(again, with, path.mem)
		stopped := term.And(term.And(path.reach, anyFires(goingOn)), term.Not(goesOn(mem)))
		ex.refuseUnordered(goingOn, stopped)
		for i := range goingOn {
			goingOn[i].When = term.And(goingOn[i].When, term.Not(stopped))
		}
		goingOn = append(goingOn, again...)
		with = iteInterface(d.when, newer, with)
		n.mem = eitherMemory(d.when, mem, n.mem)
	}
	for i := range goingOn { // whoever called this function sees what they did
		goingOn[i].with, goingOn[i].mem = with, n.mem
	}
	ex.out.panics = goingOn

	n.reach = term.And(n.reach, term.Not(anyFires(goingOn)))
	if n.reach.IsFalse() {
		return
	}
	n.block, n.env = ex.fn.Recover, maps.Clone(entry.env)
	for _, instr := range n.block.Instrs {
		ex.instruction(n, instr)
		ex.placeUses(n, instrPos(instr))
	}
	// It comes first, as what the other returns say isn't so after a panic.
	last := len(ex.returns) - 1
	ex.returns = slices.Concat(ex.returns[last:], ex.returns[:last])
}

// refuseUnordered records a limit for when the first of panics is recovered
// from, if a call in the same statement may have come before it and changed
// something.
func (ex *exec) refuseUnordered(panics []Site, recovered *term.Term) {
	isFirst := term.True()
	for _, p := range panics {
		when := term.And(term.And(p.When, isFirst), recovered)
		if p.BeforeACall && !when.IsFalse() {
			unordered := p.Unordered()
			unordered.When = when
			ex.out.limits = append(ex.out.limits, unordered)
		}
		isFirst = term.And(isFirst, term.Not(p.When))
	}
}

// firstPanic returns the value and memory that the first of panics to happen
// left, or with and mem if none does.
func firstPanic(panics []Site, with *interfaceVal, mem memory) (*interfaceVal, memory) {
	var conds []*term.Term
	var vals []value
	var mems []memory
	for _, p := range panics {
		if !p.When.IsFalse() {
			conds, vals, mems = append(conds, p.When), append(vals, p.with), append(mems, p.mem)
		}
	}
	if with != nil {
		conds, vals, mems = append(conds, term.True()), append(vals, with), append(mems, mem)
	}
	return firstWhere(conds, vals).(*interfaceVal), mergedMemory(conds, mems)
}

// anyFires is when any of sites does.
func anyFires(sites []Site) *term.Term {
	fires := term.False()
	for _, s := range sites {
		fires = term.Or(fires, s.When)
	}
	return fires
}

// recovered handles recover().
func (ex *exec) recovered(n *node, pos token.Pos) value {
	if isLoopBody(ex.fn) {
		unsupported(ex.fn, pos, "recover inside a range over a function")
	}
	none := &interfaceVal{isNil: term.True()}
	if ex.stoppable == nil {
		return none
	}
	state := n.mem[ex.stoppable].(*compositeVal).parts
	n.mem[ex.stoppable] = &compositeVal{parts: []value{term.False(), state[1]}}
	return iteInterface(state[0].(*term.Term), state[1].(*interfaceVal), none)
}

// isWrapper reports whether fn only calls a method, for a value that needs
// changing first. In Go, recover works as if such calls weren't there.
func isWrapper(fn *ssa.Function) bool {
	return strings.HasPrefix(fn.Synthetic, "wrapper for ") ||
		strings.HasPrefix(fn.Synthetic, "bound method wrapper for ") ||
		strings.HasPrefix(fn.Synthetic, "thunk for ")
}

// runtimeError is the type of what a panic that Go itself starts holds, such
// as one for an index out of range.
var runtimeError types.Type = types.NewNamed(types.NewTypeName(token.NoPos, nil, "runtime error", nil),
	types.NewSignatureType(nil, nil, nil, nil, nil, false), nil)

// refuseRuntimeType gives up if x may hold a mockFailure and typ is string. It
// also does if x may hold a runtimeError and typ is one of
// package runtime's own types, as symex doesn't know which of them x holds.
func (ex *exec) refuseRuntimeType(x *interfaceVal, typ types.Type, pos token.Pos) {
	if _, ok := x.of(runtimeError); ok && strings.Contains(typ.String(), "runtime.") {
		unsupported(ex.fn, pos, "asking whether a runtime error is a "+typ.String())
	}
	if _, ok := x.of(mockFailure); ok && types.Identical(typ, types.Typ[types.String]) {
		unsupported(ex.fn, pos, "the text of a mock's failure")
	}
}
