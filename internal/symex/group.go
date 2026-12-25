package symex

import (
	"go/token"
	"go/types"
	"strings"

	"github.com/lordtatty/proofs/internal/term"
)

const (
	waitGroup = "(*sync.WaitGroup)."
	errGroup  = "(*golang.org/x/sync/errgroup.Group)."
)

// threadCall models what starts goroutines and waits for them, and contexts that
// end when one of them fails.
func (ex *exec) threadCall(c modelledCall) (value, bool) {
	n, pos := c.n, c.pos()
	switch c.name {
	case waitGroup + "Add":
		ex.count(c, ex.counter(c), c.args[1].(*term.Term))
	case waitGroup + "Done":
		ex.count(c, ex.counter(c), term.Int(64, -1))
	case waitGroup + "Go":
		at := ex.counter(c)
		ex.count(c, at, term.Int(64, 1))
		ex.inGoroutine(n, c.in, func(ex *exec, n *node) {
			ex.calledValue(n, c.in, c.args[1].(*funcVal), nil)
			c.n = n
			ex.count(c, at, term.Int(64, -1))
		})
	case waitGroup + "Wait":
		ex.waitForCount(c, ex.counter(c))
	case errGroup + "Go":
		ex.goInErrGroup(c, ex.group(c))
	case errGroup + "Wait":
		ex.waitForCount(c, ex.counter(c))
		return n.mem.peek(ex.fieldOf(c, ex.group(c), "err")), true
	case errGroup + "SetLimit":
		ex.setLimit(c, ex.group(c))
	case errGroup + "TryGo":
		unsupported(ex.fn, pos, "TryGo, which may or may not start a goroutine")
	case "golang.org/x/sync/errgroup.WithContext":
		return ex.groupWithContext(c), true
	case "(*context.cancelCtx).Err":
		return ex.contextErr(c), true
	case "(*context.cancelCtx).Done":
		unsupported(ex.fn, pos, "channels, such as what a context's Done returns; use its Err")
	default:
		return nil, false
	}
	return nil, true
}

// group returns the WaitGroup or errgroup.Group that c is a method call on.
func (ex *exec) group(c modelledCall) target {
	p := c.args[0].(*pointerVal)
	if c.n.mem.threads() == nil {
		unsupported(ex.fn, c.pos(), "goroutines")
	}
	if len(p.targets) != 1 || !p.targets[0].when.IsTrue() || !p.isNil.IsFalse() || p.targets[0].obj.fixed != nil {
		unsupported(ex.fn, c.pos(), "a group of goroutines that may be one of several, or nil")
	}
	reachableFrom(memory{}, func(v value) {
		if isUnseenVal(v) {
			unsupported(ex.fn, c.pos(), "a group of goroutines that is in an input")
		}
	}, c.n.mem.peek(p.targets[0]))
	return p.targets[0]
}

// fieldOf returns the field at path inside group, which c is a method call on.
func (ex *exec) fieldOf(c modelledCall, group target, path ...string) target {
	typ := c.callee.Signature.Recv().Type().(*types.Pointer).Elem()
	for _, name := range path {
		i := fieldCalled(typ, name)
		if i < 0 {
			unsupported(ex.fn, c.pos(), "this version of "+typ.String())
		}
		group, typ = group.part(i, term.True()), typ.Underlying().(*types.Struct).Field(i).Type()
	}
	return group
}

// fieldCalled returns the index of the field called name in the struct typ, or
// -1.
func fieldCalled(typ types.Type, name string) int {
	s, ok := typ.Underlying().(*types.Struct)
	if !ok {
		return -1
	}
	for i := range s.NumFields() {
		if s.Field(i).Name() == name {
			return i
		}
	}
	return -1
}

// counter returns the count of those yet to end in the WaitGroup that c is a method
// call on, or in the one inside an errgroup.Group.
func (ex *exec) counter(c modelledCall) target {
	path := []string{"state", "v"}
	if strings.HasPrefix(c.name, errGroup) {
		path = []string{"wg", "state", "v"}
	}
	return ex.fieldOf(c, ex.group(c), path...)
}

// count adds delta to the count at at.
func (ex *exec) count(c modelledCall, at target, delta *term.Term) {
	n := c.n
	if ex.t.spans.of(delta).high > 0 {
		n.mem.used(at, adds)
	}
	if ex.t.spans.of(delta).low < 0 {
		n.mem.used(at, ends)
		n.mem.learns(hasEnded, at, term.Slt(delta, term.Int(64, 0)))
	}
	if ex.countedInTurn(n, at, delta) {
		return
	}
	sum := term.Add(n.mem.peek(at).(*term.Term), delta)
	n.mem[at.obj] = replaced(n.mem[at.obj], at.path, sum)
	ex.limitAt(n, term.Not(term.Eq(sum, term.SignExt(term.Trunc(sum, 32), 64))), Site{
		Pos:    position(ex.fn, c.pos()),
		Reason: "the count is too large for a WaitGroup",
		Remedy: "limit the inputs with prove.Given",
	})
	tooLow, text := term.Slt(sum, term.Int(64, 0)), "sync: negative WaitGroup counter"
	if v := n.mem.threads(); v.current() == nil && len(v.running) == 0 {
		ex.panicSaying(n, tooLow, c.pos(), text)
		return
	}
	ex.limitAt(n, tooLow, Site{ // which goroutine panics depends on the order
		Pos:    position(ex.fn, c.pos()),
		Reason: "code panics, or may in another order: " + text,
		Remedy: "call Add before starting the goroutine",
	})
}

// waitForCount waits for the count at at to be 0. When it is 0 here, every
// goroutine that it counted is over in any other order too, as none of them has
// added to it. When it isn't, that may be since the goroutine that waits is one
// of those counted, which would wait for ever.
func (ex *exec) waitForCount(c modelledCall, at target) {
	c.n.mem.used(at, waits)
	ex.waitsInTurn(c.n, at, c.pos())
	ex.limitAt(c.n, term.Not(term.Eq(c.n.mem.peek(at).(*term.Term), term.Int(64, 0))), Site{
		Pos:    position(ex.fn, c.pos()),
		Reason: "Wait may never return, as some of what it waits for isn't done here",
		Remedy: "call Done once for each that Add asked for, and don't wait for a goroutine inside it",
	})
	c.n.hasWaited(at)
}

// goInErrGroup handles the Go method of the errgroup.Group at group. If several
// goroutines fail, Wait gives the error of whichever does first, which can be any
// of them.
func (ex *exec) goInErrGroup(c modelledCall, group target) {
	n, count, at := c.n, ex.counter(c), ex.fieldOf(c, group, "err")
	ex.waitForRoom(c, group)
	ex.count(c, count, term.Int(64, 1))
	ex.inGoroutine(n, c.in, func(ex *exec, n *node) {
		c.n = n
		none := &interfaceVal{isNil: term.True()}
		err := none
		if v, ok := ex.calledValue(n, c.in, c.args[1].(*funcVal), nil).(*interfaceVal); ok { // it may always panic
			err = v
		}
		n.mem.used(at, fails)
		ex.count(c, count, term.Int(64, -1))
		first := n.mem.peek(at).(*interfaceVal)
		both := term.And(term.Not(err.isNil), term.Not(first.isNil))
		replaces := first.isNil
		if !both.IsFalse() {
			replaces = term.Or(replaces, ex.t.unknown("fails first"))
			ex.out.guesses = append(ex.out.guesses, Site{
				When:   term.And(n.reach, both),
				Pos:    position(ex.fn, c.pos()),
				Reason: "the result depends on which goroutine fails first, which Go doesn't promise",
				Remedy: "check only that there is an error, or make the rule the same for each",
			})
		}
		replaces = term.And(replaces, term.Not(err.isNil))
		n.mem[at.obj] = replaced(n.mem[at.obj], at.path, iteInterface(replaces, err, first))
	})
}

// groupLimit is a limit on how many goroutines of an errgroup.Group may run at
// the same time.
type groupLimit struct {
	by    *thread // the goroutine that set it, or nil for the property itself
	group target
}

// setLimit handles the SetLimit method of the errgroup.Group at group. The group's
// channel, which is what limits it, points at an object that stands for the limit,
// so that a copy of the group has it too.
func (ex *exec) setLimit(c modelledCall, group target) {
	c.n.mem.used(group, writes) // it panics if a goroutine of the group is running
	ex.limitAt(c.n, term.Eq(c.args[1].(*term.Term), term.Int(64, 0)), Site{
		Pos:    position(ex.fn, c.pos()),
		Reason: "with a limit of 0, Go never returns",
		Remedy: "limit the inputs with prove.Given",
	})
	ex.refuseCopies(c, group)
	set, watch := &object{name: "limit"}, c.n.mem.threads().watch
	watch.limits[set] = groupLimit{c.n.mem.threads().current(), group}
	at, isNone := ex.fieldOf(c, group, "sem"), term.Slt(c.args[1].(*term.Term), term.Int(64, 0))
	c.n.mem[at.obj] = replaced(c.n.mem[at.obj], at.path, nilWhen(isNone, set))
}

// waitForRoom handles how Go waits until there are fewer goroutines in group than
// its limit. If the goroutine that set the limit makes every call to Go, each only
// waits for some that are over here already. So the limit does no more than rule out
// some orders. But one that another starts may take the room that those before it
// need, and then none of them may ever go on.
func (ex *exec) waitForRoom(c modelledCall, group target) {
	ex.refuseCopies(c, group)
	v := c.n.mem.threads()
	ex.waitsInTurn(c.n, group, c.pos())
	sem := c.n.mem.peek(ex.fieldOf(c, group, "sem")).(*pointerVal)
	for _, tg := range sem.targets {
		if v.watch.limits[tg.obj].by != v.current() {
			ex.limitAt(c.n, term.And(tg.when, term.Not(sem.isNil)), Site{
				Pos:    position(ex.fn, c.pos()),
				Reason: "Go may never return, as another goroutine set a limit on the group",
				Remedy: "call Go only where SetLimit is called, or set no limit",
			})
		}
	}
}

// refuseCopies goes past a limit where group is a copy of one with a limit, or the
// other way round, as the two then share it.
func (ex *exec) refuseCopies(c modelledCall, group target) {
	sem := c.n.mem.peek(ex.fieldOf(c, group, "sem")).(*pointerVal)
	for _, tg := range sem.targets {
		if !c.n.mem.threads().watch.limits[tg.obj].group.sameVariable(group) {
			ex.limitAt(c.n, term.And(tg.when, term.Not(sem.isNil)), Site{
				Pos:    position(ex.fn, c.pos()),
				Reason: "this errgroup.Group is a copy of one with a limit, and shares it",
				Remedy: "use a pointer to the group",
			})
		}
	}
}

// groupWithContext returns a new errgroup.Group, and a context that ends when one
// of its goroutines fails or once it has been waited for.
func (ex *exec) groupWithContext(c modelledCall) value {
	parent := c.args[0].(*interfaceVal)
	ex.panicSaying(c.n, parent.isNil, c.pos(), "cannot create context from nil parent")
	ctxType := ex.contextType(parent, c.pos())
	made := &object{name: "group"}
	c.n.mem[made] = zeroValue(ex.fn, c.callee.Signature.Results().At(0).Type().(*types.Pointer).Elem(), c.pos())
	ctx := zeroValue(ex.fn, ctxType, c.pos()).(*compositeVal)
	at := &object{name: "context"}
	c.n.mem[at] = replaced(ctx, []int{fieldCalled(ctxType, "Context")}, parent)
	return &compositeVal{parts: []value{pointerTo(made), holding(types.NewPointer(ctxType), pointerTo(at))}}
}

// contextType returns the type cancelCtx of package context. It gives up if
// parent may be a context that can end for a reason that symex doesn't know of.
func (ex *exec) contextType(parent *interfaceVal, pos token.Pos) types.Type {
	for _, h := range parent.held {
		if h.typ == unseenHeld {
			unsupported(ex.fn, pos, "errgroup.WithContext with a context that is an input")
		}
		switch h.typ.String() {
		case "context.backgroundCtx", "context.todoCtx", "*context.cancelCtx":
		default:
			unsupported(ex.fn, pos, "errgroup.WithContext with a "+h.typ.String())
		}
	}
	pkg := ex.fn.Prog.ImportedPackage("context")
	if pkg == nil || pkg.Type("cancelCtx") == nil {
		unsupported(ex.fn, pos, "errgroup.WithContext with this version of package context")
	}
	return pkg.Type("cancelCtx").Type()
}

// contextErr handles the Err method of a context from groupWithContext. It may
// have ended whenever it is asked, but if so, whoever saw that sees it again.
func (ex *exec) contextErr(c modelledCall) value {
	p := c.args[0].(*pointerVal)
	ex.panicAt(c.n, p.isNil, c.pos(), "nil pointer dereference")
	if len(p.targets) != 1 || c.n.mem.threads() == nil {
		unsupported(ex.fn, c.pos(), "a context that may be one of several")
	}
	ctx := p.targets[0]
	v := c.n.mem.threads()
	over := v.knows(hasSeenEnd, v.current(), ctx).when
	if !over.IsTrue() {
		over = term.Or(over, ex.t.unknown("is over"))
		ex.out.guesses = append(ex.out.guesses, Site{
			When:   c.n.reach,
			Pos:    position(ex.fn, c.pos()),
			Reason: "the result depends on when the context ends, which Go doesn't promise",
			Remedy: "make the rule the same whether or not it has",
		})
		c.n.mem.learns(hasSeenEnd, ctx, over)
	}
	canceled := ex.fn.Prog.ImportedPackage("context").Var("Canceled")
	err := c.n.mem.load(ex.sharedVar(canceled, c.pos())).(*interfaceVal)
	return iteInterface(over, err, &interfaceVal{isNil: term.True()})
}
