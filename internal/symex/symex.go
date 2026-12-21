// Package symex turns Go functions into formulas by symbolic execution.
//
// Instead of running a function on real numbers, symex steps through its
// code with unknowns. Given
//
//	func Abs(x int) int {
//		if x < 0 {
//			return -x
//		}
//		return x
//	}
//
// it does not pick a value for x. It records that the first return happens
// when x < 0 and gives -x, and the second happens otherwise and gives x, and
// builds the formula "if x < 0 then -x else x". That formula covers every
// possible x at once, which is what lets the solver reason about all inputs.
//
// symex reads the function in SSA form (from golang.org/x/tools/go/ssa),
// where Go code is broken into simple steps, each value is assigned exactly
// once, and control flow is explicit blocks joined by jumps and branches.
//
// Besides the result, symex records when the code would panic (dividing by
// zero, a negative shift, an explicit panic call), the conditions given to
// proof.Given, and, for loops, when the code would need more iterations
// than it was allowed to unroll.
//
// Code outside the supported subset is reported as an *UnsupportedError
// rather than guessed at.
package symex

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/go-proof/internal/term"
)

// DefaultMaxIterations is how many times each loop is unrolled unless
// Options says otherwise.
const DefaultMaxIterations = 16

// Options tunes a translation.
type Options struct {
	// MaxIterations is how many times each loop may go round before the
	// translation gives up on that path. Zero means DefaultMaxIterations.
	MaxIterations int
}

// Translation is a function turned into a formula.
type Translation struct {
	// Params holds the parameters' names. An integer or bool parameter is
	// the variable of that name; a struct has one variable per field, named
	// like "o.Addr.Zip".
	Params []string
	// Result is the function's return value in terms of those variables. It is
	// meaningless for inputs where the function panics or a loop runs too
	// long.
	Result *term.Term
	// Assumptions holds when every proof.Given the code reached was
	// given true. Inputs that break an assumption are not counted.
	Assumptions *term.Term
	// Panics lists every place the code can panic, each with the formula
	// for when it does.
	Panics []Site
	// LoopLimits lists loops that, for some inputs, need more iterations
	// than were unrolled. For those inputs the translation says nothing.
	LoopLimits []Site
}

// Site is a place in the code where something can happen, and when.
type Site struct {
	When   *term.Term
	Pos    token.Position
	Reason string
}

// The proof.Given function, recognised by name so this package needn't
// import package proof.
const (
	assumePkg  = "github.com/lordtatty/go-proof/proof"
	assumeName = "Given"
)

// UnsupportedError reports Go code that symex can't translate yet.
type UnsupportedError struct {
	Pos  token.Position // where in the source, if known
	What string         // what was found, such as "operator /"
}

func (e *UnsupportedError) Error() string {
	if e.Pos.IsValid() {
		return fmt.Sprintf("%v: unsupported: %s", e.Pos, e.What)
	}
	return "unsupported: " + e.What
}

// Translate turns fn into a formula. fn must return exactly one value.
func Translate(fn *ssa.Function, opts Options) (tr *Translation, err error) {
	// Unsupported code deep inside an inlined call is easiest to report by
	// unwinding straight out; only *UnsupportedError is recovered.
	defer func() {
		if r := recover(); r != nil {
			u, ok := r.(*UnsupportedError)
			if !ok {
				panic(r)
			}
			tr, err = nil, u
		}
	}()
	if opts.MaxIterations <= 0 {
		opts.MaxIterations = DefaultMaxIterations
	}

	var names []string
	var args []value
	for _, p := range fn.Params {
		names = append(names, p.Name())
		args = append(args, inputValue(fn, p.Name(), p.Type(), p.Pos()))
	}
	t := &translator{opts: opts}
	if fn.Signature.Results().Len() != 1 {
		unsupported(fn, fn.Pos(), "function must return exactly one value: "+fn.Name())
	}
	out := t.call(fn, args, memory{})
	result, ok := out.result.(*term.Term)
	if !ok {
		unsupported(fn, fn.Pos(), "function must return an integer or bool: "+fn.Name())
	}
	return &Translation{
		Params:      names,
		Result:      result,
		Assumptions: out.assume,
		Panics:      out.panics,
		LoopLimits:  out.loopLimits,
	}, nil
}

// translator holds state shared across one Translate, including inlined calls.
type translator struct {
	opts  Options
	stack []*ssa.Function // functions being translated, to spot recursion
}

// outcome is everything a function call can lead to.
type outcome struct {
	result     value  // nil if the function returns nothing
	mem        memory // what each variable holds afterwards
	assume     *term.Term
	panics     []Site
	loopLimits []Site
}

// call translates fn applied to args, starting with mem. Conditions in the
// outcome are relative to the call happening at all; the caller adds its own.
func (t *translator) call(fn *ssa.Function, args []value, mem memory) outcome {
	for _, f := range t.stack {
		if f == fn {
			unsupported(fn, fn.Pos(), "recursive call to "+fn.Name())
		}
	}
	t.stack = append(t.stack, fn)
	defer func() { t.stack = t.stack[:len(t.stack)-1] }()

	if len(fn.Blocks) == 0 {
		unsupported(fn, fn.Pos(), "function without a body: "+fn.Name())
	}
	if fn.Signature.Results().Len() > 1 {
		unsupported(fn, fn.Pos(), "function returning several values: "+fn.Name())
	}
	if len(fn.FreeVars) > 0 {
		unsupported(fn, fn.Pos(), "closure capturing variables")
	}

	g := unfold(fn, t.opts.MaxIterations)
	ex := &exec{t: t, fn: fn, out: outcome{assume: term.True()}}

	entryEnv := env{}
	for i, p := range fn.Params {
		entryEnv[p] = args[i]
	}
	for _, n := range g.order {
		ex.run(n, entryEnv, mem)
	}
	ex.leave(mem)
	for _, e := range g.exits {
		ex.out.loopLimits = append(ex.out.loopLimits, Site{
			When:   e.cond(),
			Pos:    position(fn, loopPos(e.to)),
			Reason: fmt.Sprintf("loop runs more than %d times", t.opts.MaxIterations),
		})
	}
	return ex.out
}

// env maps SSA values to their formulas at one point in the code.
type env map[ssa.Value]value

// exec runs one call of a function over its unfolded graph.
type exec struct {
	t   *translator
	fn  *ssa.Function
	out outcome

	returns []*node // nodes ending in a return, in order
}

// leave works out the call's result and final memory by combining those of
// every return. mem is the memory the call started with.
func (ex *exec) leave(mem memory) {
	results := ex.fn.Signature.Results()
	if len(ex.returns) == 0 {
		// It always panics or loops too long, so any result will do.
		ex.out.mem = mem
		if results.Len() == 1 {
			ex.out.result = zeroValue(ex.fn, results.At(0).Type(), ex.fn.Pos())
		}
		return
	}
	var conds []*term.Term
	var mems []memory
	var vals []value
	for _, n := range ex.returns {
		conds = append(conds, n.reach)
		mems = append(mems, n.mem)
		if results.Len() == 1 {
			ret := n.block.Instrs[len(n.block.Instrs)-1].(*ssa.Return)
			vals = append(vals, ex.value(n, ret.Results[0]))
		}
	}
	ex.out.mem = mergedMemory(conds, mems)
	if results.Len() == 1 {
		ex.out.result = firstWhere(conds, vals)
	}
}

// run handles one node: works out when it is reached and with which
// values, then steps through its instructions.
func (ex *exec) run(n *node, entryEnv env, entryMem memory) {
	if len(n.in) == 0 {
		n.reach = term.True()
		n.env = entryEnv
		n.mem = maps.Clone(entryMem)
	} else {
		ex.merge(n)
	}

	for _, instr := range n.block.Instrs {
		if _, ok := instr.(*ssa.Phi); ok {
			continue // handled by merge
		}
		ex.instruction(n, instr)
	}
}

// merge combines the values arriving along each incoming edge. Where
// they differ, the result is an if-then-else on which edge was taken.
// Phi nodes pick the value for the edge they arrived on.
func (ex *exec) merge(n *node) {
	conds := make([]*term.Term, len(n.in))
	for i, e := range n.in {
		conds[i] = e.cond()
	}
	reach := conds[0]
	for _, c := range conds[1:] {
		reach = term.Or(reach, c)
	}
	n.reach = reach

	n.env = env{}
	first := n.in[0].from.env
	for k := range first {
		vals := make([]value, len(n.in))
		ok := true
		for i, e := range n.in {
			v, found := e.from.env[k]
			if !found {
				ok = false
				break
			}
			vals[i] = v
		}
		if ok {
			n.env[k] = firstWhere(conds, vals)
		}
	}

	mems := make([]memory, len(n.in))
	for i, e := range n.in {
		mems[i] = e.from.mem
	}
	n.mem = mergedMemory(conds, mems)

	for _, instr := range n.block.Instrs {
		phi, isPhi := instr.(*ssa.Phi)
		if !isPhi {
			break
		}
		vals := make([]value, len(n.in))
		for i, e := range n.in {
			vals[i] = ex.valueIn(e.from.env, phi.Edges[predIndex(n.block, e.from.block)])
		}
		n.env[phi] = firstWhere(conds, vals)
	}
}

// instruction translates one SSA instruction.
func (ex *exec) instruction(n *node, instr ssa.Instruction) {
	switch in := instr.(type) {
	case *ssa.Jump, *ssa.If, *ssa.DebugRef:
		// Control flow is handled by the unfolded graph's edges.
	case *ssa.Return:
		ex.returns = append(ex.returns, n)
	case *ssa.Panic:
		ex.panicAt(n, term.True(), in.Pos(), panicReason(in))
	case *ssa.MakeInterface:
		if !onlyPanics(in) {
			unsupported(ex.fn, in.Pos(), "conversion to an interface")
		}
	case *ssa.BinOp:
		n.env[in] = ex.binOp(n, in)
	case *ssa.UnOp:
		n.env[in] = ex.unOp(n, in)
	case *ssa.Convert:
		n.env[in] = ex.convert(n, in)
	case *ssa.ChangeType:
		n.env[in] = ex.value(n, in.X) // same bits, different named type
	case *ssa.Call:
		ex.call(n, in)
	case *ssa.Alloc:
		obj := &object{name: in.Comment}
		n.mem[obj] = zeroValue(ex.fn, in.Type().Underlying().(*types.Pointer).Elem(), in.Pos())
		n.env[in] = pointerTo(obj)
	case *ssa.Store:
		n.mem.store(ex.dereferenced(n, in.Addr, in.Pos()), ex.value(n, in.Val))
	case *ssa.FieldAddr:
		n.env[in] = ex.dereferenced(n, in.X, in.Pos()).field(in.Field)
	case *ssa.Field:
		n.env[in] = ex.value(n, in.X).(*structVal).fields[in.Field]
	default:
		unsupported(ex.fn, instr.Pos(), fmt.Sprintf("instruction %q", instr))
	}
}

func (ex *exec) value(n *node, v ssa.Value) value { return ex.valueIn(n.env, v) }

// scalar is value for a v known to be an integer or bool.
func (ex *exec) scalar(n *node, v ssa.Value) *term.Term {
	tm, ok := ex.value(n, v).(*term.Term)
	if !ok {
		unsupported(ex.fn, v.Pos(), "type "+v.Type().String())
	}
	return tm
}

// dereferenced returns the pointer v about to be followed by the code at
// pos, recording that the code panics when it is nil.
func (ex *exec) dereferenced(n *node, v ssa.Value, pos token.Pos) *pointerVal {
	p := ex.value(n, v).(*pointerVal)
	ex.panicAt(n, p.isNil, pos, "nil pointer dereference")
	return p
}

// loadPos picks a source position for a read through a pointer. A read with
// no star in the source, as in p.ValueMethod(), takes that of its first use.
func loadPos(load *ssa.UnOp) token.Pos {
	if load.Pos().IsValid() {
		return load.Pos()
	}
	for _, user := range *load.Referrers() {
		if user.Pos().IsValid() {
			return user.Pos()
		}
	}
	return load.Parent().Pos()
}

func (ex *exec) valueIn(e env, v ssa.Value) value {
	if c, ok := v.(*ssa.Const); ok {
		return ex.constant(c)
	}
	val, ok := e[v]
	if !ok {
		unsupported(ex.fn, v.Pos(), fmt.Sprintf("value %s (%T)", v.Name(), v))
	}
	return val
}

func (ex *exec) constant(c *ssa.Const) value {
	if c.Value == nil {
		return zeroValue(ex.fn, c.Type(), c.Pos())
	}
	s := sortOf(ex.fn, c.Type(), c.Pos())
	if s.IsBool() {
		return term.Const(term.Bool, boolBit(constant.BoolVal(c.Value)))
	}
	if v, ok := constant.Int64Val(c.Value); ok {
		return term.Int(s.Width(), v)
	}
	v, _ := constant.Uint64Val(c.Value)
	return term.Const(s, v)
}

// panicAt records that the code panics when n is reached and cond holds.
// A cond that is plainly false, such as "4 == 0" for a constant divisor,
// is skipped to keep formulas small.
func (ex *exec) panicAt(n *node, cond *term.Term, pos token.Pos, reason string) {
	if plainlyFalse(cond) {
		return
	}
	ex.out.panics = append(ex.out.panics, Site{
		When:   term.And(n.reach, cond),
		Pos:    position(ex.fn, pos),
		Reason: reason,
	})
}

// arrivesAt is when the code gets as far as the current instruction in n
// without having panicked or run a loop too long. Values computed after
// either are made up, so a proof.Given must not rule inputs out by them.
func (ex *exec) arrivesAt(n *node) *term.Term {
	arrives := n.reach
	for _, stops := range [][]Site{ex.out.panics, ex.out.loopLimits} {
		for _, s := range stops {
			arrives = term.And(arrives, term.Not(s.When))
		}
	}
	return arrives
}

func (ex *exec) binOp(n *node, in *ssa.BinOp) *term.Term {
	switch in.Op {
	case token.EQL:
		return equal(ex.fn, in.Pos(), in.X.Type(), ex.value(n, in.X), ex.value(n, in.Y))
	case token.NEQ:
		return term.Not(equal(ex.fn, in.Pos(), in.X.Type(), ex.value(n, in.X), ex.value(n, in.Y)))
	}
	x, y := ex.scalar(n, in.X), ex.scalar(n, in.Y)
	unsigned := isUnsigned(in.X.Type())
	switch in.Op {
	case token.ADD:
		return term.Add(x, y)
	case token.SUB:
		return term.Sub(x, y)
	case token.MUL:
		return term.Mul(x, y)
	case token.QUO, token.REM:
		ex.panicAt(n, term.Eq(y, term.Const(y.Sort(), 0)), in.Pos(), "integer divide by zero")
		switch {
		case in.Op == token.QUO && unsigned:
			return term.Udiv(x, y)
		case in.Op == token.QUO:
			return term.Sdiv(x, y)
		case unsigned:
			return term.Urem(x, y)
		default:
			return term.Srem(x, y)
		}
	case token.AND:
		return term.BvAnd(x, y)
	case token.OR:
		return term.BvOr(x, y)
	case token.XOR:
		return term.BvXor(x, y)
	case token.AND_NOT:
		return term.BvAnd(x, term.BvNot(y))
	case token.SHL, token.SHR:
		return ex.shift(n, in, x, y, unsigned)
	case token.LSS:
		return pick(unsigned, term.Ult, term.Slt)(x, y)
	case token.LEQ:
		return pick(unsigned, term.Ule, term.Sle)(x, y)
	case token.GTR:
		return pick(unsigned, term.Ugt, term.Sgt)(x, y)
	case token.GEQ:
		return pick(unsigned, term.Uge, term.Sge)(x, y)
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("operator %v", in.Op))
	return nil
}

// shift handles x << y and x >> y, where y may be any integer type. A
// negative y panics, as in Go; a y at least x's width shifts everything out.
func (ex *exec) shift(n *node, in *ssa.BinOp, x, y *term.Term, unsigned bool) *term.Term {
	wx, wy := x.Sort().Width(), y.Sort().Width()
	if !isUnsigned(in.Y.Type()) {
		ex.panicAt(n, term.Slt(y, term.Int(wy, 0)), in.Pos(), "negative shift amount")
	}
	var count *term.Term
	switch {
	case wy == wx:
		count = y
	case wy < wx:
		count = term.ZeroExt(y, wx)
	default:
		tooFar := term.Uge(y, term.Const(y.Sort(), uint64(wx)))
		count = term.Ite(tooFar, term.Const(x.Sort(), uint64(wx)), term.Trunc(y, wx))
	}
	switch {
	case in.Op == token.SHL:
		return term.Shl(x, count)
	case unsigned:
		return term.Lshr(x, count)
	default:
		return term.Ashr(x, count)
	}
}

func (ex *exec) unOp(n *node, in *ssa.UnOp) value {
	if in.Op == token.MUL {
		p := ex.dereferenced(n, in.X, loadPos(in))
		if len(p.targets) == 0 { // always nil
			return zeroValue(ex.fn, in.Type(), in.Pos())
		}
		return n.mem.load(p)
	}
	x := ex.scalar(n, in.X)
	switch in.Op {
	case token.SUB:
		return term.Neg(x)
	case token.NOT:
		return term.Not(x)
	case token.XOR:
		return term.BvNot(x)
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("operator %v", in.Op))
	return nil
}

// convert handles conversions between integer types, such as int8(x).
func (ex *exec) convert(n *node, in *ssa.Convert) *term.Term {
	from := sortOf(ex.fn, in.X.Type(), in.Pos())
	to := sortOf(ex.fn, in.Type(), in.Pos())
	if from.IsBool() || to.IsBool() {
		unsupported(ex.fn, in.Pos(), "conversion "+in.String())
	}
	return term.Resize(ex.scalar(n, in.X), to.Width(), !isUnsigned(in.X.Type()))
}

// call inlines a call to another function: its formula is built with the
// arguments' formulas in place of its parameters, and its panics,
// assumptions and loop limits count only when this call is reached.
//
// A call to proof.Given adds its condition to the assumptions instead.
func (ex *exec) call(n *node, in *ssa.Call) {
	callee := in.Call.StaticCallee()
	if callee == nil || in.Call.IsInvoke() {
		unsupported(ex.fn, in.Pos(), "call through a function value or interface")
	}
	args := make([]value, len(in.Call.Args))
	for i, a := range in.Call.Args {
		args[i] = ex.value(n, a)
	}

	if callee.Pkg != nil && callee.Pkg.Pkg.Path() == assumePkg && callee.Name() == assumeName {
		ex.out.assume = term.And(ex.out.assume, term.Implies(ex.arrivesAt(n), args[0].(*term.Term)))
		return
	}

	sub := ex.t.call(callee, args, n.mem)
	n.mem = sub.mem
	if sub.result != nil {
		n.env[in] = sub.result
	}
	ex.out.assume = term.And(ex.out.assume, term.Implies(ex.arrivesAt(n), sub.assume))
	for _, s := range sub.panics {
		s.When = term.And(n.reach, s.When)
		ex.out.panics = append(ex.out.panics, s)
	}
	for _, s := range sub.loopLimits {
		s.When = term.And(n.reach, s.When)
		ex.out.loopLimits = append(ex.out.loopLimits, s)
	}
}

// plainlyFalse spots conditions that are false whatever the inputs,
// just by looking at constants.
func plainlyFalse(c *term.Term) bool {
	if c.Kind() == term.KindConst {
		return c.Value() == 0
	}
	args := c.Args()
	switch c.Kind() {
	case term.KindEq:
		return args[0].Kind() == term.KindConst && args[1].Kind() == term.KindConst &&
			args[0].Value() != args[1].Value()
	case term.KindSlt:
		return args[0].Kind() == term.KindConst && args[1].Kind() == term.KindConst &&
			term.Eval(c, nil) == 0
	}
	return false
}

// panicReason describes an explicit panic, showing its message when it is
// a constant string.
func panicReason(in *ssa.Panic) string {
	if mi, ok := in.X.(*ssa.MakeInterface); ok {
		if c, ok := mi.X.(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.String {
			return "panic: " + constant.StringVal(c.Value)
		}
	}
	return "panic"
}

// onlyPanics reports whether v is only used as the argument to panic.
func onlyPanics(v ssa.Value) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, r := range *refs {
		if _, ok := r.(*ssa.Panic); !ok {
			if _, ok := r.(*ssa.DebugRef); !ok {
				return false
			}
		}
	}
	return true
}

// sortOf maps a Go type to a formula sort.
func sortOf(fn *ssa.Function, typ types.Type, pos token.Pos) term.Sort {
	b, ok := typ.Underlying().(*types.Basic)
	if !ok {
		unsupported(fn, pos, "type "+typ.String())
	}
	switch b.Kind() {
	case types.Bool, types.UntypedBool:
		return term.Bool
	case types.Int8, types.Uint8:
		return term.BV(8)
	case types.Int16, types.Uint16:
		return term.BV(16)
	case types.Int32, types.Uint32:
		return term.BV(32)
	case types.Int, types.Uint, types.Int64, types.Uint64, types.Uintptr:
		return term.BV(64) // int and uint are assumed to be 64 bits
	}
	unsupported(fn, pos, "type "+typ.String())
	return term.Sort{}
}

func isUnsigned(typ types.Type) bool {
	b, ok := typ.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsUnsigned != 0
}

func pick(unsigned bool, u, s func(a, b *term.Term) *term.Term) func(a, b *term.Term) *term.Term {
	if unsigned {
		return u
	}
	return s
}

func boolBit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func position(fn *ssa.Function, pos token.Pos) token.Position {
	if pos.IsValid() && fn.Prog != nil {
		return fn.Prog.Fset.Position(pos)
	}
	return token.Position{}
}

func unsupported(fn *ssa.Function, pos token.Pos, what string) {
	panic(&UnsupportedError{Pos: position(fn, pos), What: what})
}
