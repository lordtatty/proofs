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
// proof.Assume, and, for loops, when the code would need more iterations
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
	"sort"
	"strings"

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
	// Params holds one variable per parameter, named after it.
	Params []*term.Term
	// Result is the function's return value in terms of Params. It is
	// meaningless for inputs where the function panics or a loop runs too
	// long.
	Result *term.Term
	// Assumptions holds when every proof.Assume the code reached was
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

// The proof.Assume function, recognised by name so this package needn't
// import package proof.
const (
	assumePkg  = "github.com/lordtatty/go-proof/proof"
	assumeName = "Assume"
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

	var params []*term.Term
	for _, p := range fn.Params {
		params = append(params, term.Var(p.Name(), sortOf(fn, p.Type(), p.Pos())))
	}
	t := &translator{opts: opts}
	out := t.call(fn, params)
	return &Translation{
		Params:      params,
		Result:      out.result,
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
	result     *term.Term
	assume     *term.Term
	panics     []Site
	loopLimits []Site
}

// call translates fn applied to args. Conditions in the outcome are
// relative to the call happening at all; the caller adds its own.
func (t *translator) call(fn *ssa.Function, args []*term.Term) outcome {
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
	if fn.Signature.Results().Len() != 1 {
		unsupported(fn, fn.Pos(), "function must return exactly one value: "+fn.Name())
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
		ex.run(n, entryEnv)
	}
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
type env map[ssa.Value]*term.Term

// exec runs one call of a function over its unfolded graph.
type exec struct {
	t   *translator
	fn  *ssa.Function
	out outcome
}

// run handles one node: works out when it is reached and with which
// values, then steps through its instructions.
func (ex *exec) run(n *node, entryEnv env) {
	if len(n.in) == 0 {
		n.reach = term.True()
		n.env = entryEnv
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

	pick := func(vals []*term.Term) *term.Term {
		v := vals[len(vals)-1]
		for i := len(vals) - 2; i >= 0; i-- {
			if vals[i] != v {
				v = term.Ite(conds[i], vals[i], v)
			}
		}
		return v
	}

	n.env = env{}
	first := n.in[0].from.env
	for k := range first {
		vals := make([]*term.Term, len(n.in))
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
			n.env[k] = pick(vals)
		}
	}

	for _, instr := range n.block.Instrs {
		phi, isPhi := instr.(*ssa.Phi)
		if !isPhi {
			break
		}
		vals := make([]*term.Term, len(n.in))
		for i, e := range n.in {
			vals[i] = ex.valueIn(e.from.env, phi.Edges[predIndex(n.block, e.from.block)])
		}
		n.env[phi] = pick(vals)
	}
}

// instruction translates one SSA instruction.
func (ex *exec) instruction(n *node, instr ssa.Instruction) {
	switch in := instr.(type) {
	case *ssa.Jump, *ssa.If, *ssa.DebugRef:
		// Control flow is handled by the unfolded graph's edges.
	case *ssa.Return:
		v := ex.value(n, in.Results[0])
		if ex.out.result == nil {
			ex.out.result = v
		} else {
			ex.out.result = term.Ite(n.reach, v, ex.out.result)
		}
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
	default:
		unsupported(ex.fn, instr.Pos(), fmt.Sprintf("instruction %q", instr))
	}
}

func (ex *exec) value(n *node, v ssa.Value) *term.Term { return ex.valueIn(n.env, v) }

func (ex *exec) valueIn(e env, v ssa.Value) *term.Term {
	if c, ok := v.(*ssa.Const); ok {
		return ex.constant(c)
	}
	tm, ok := e[v]
	if !ok {
		unsupported(ex.fn, v.Pos(), fmt.Sprintf("value %s (%T)", v.Name(), v))
	}
	return tm
}

func (ex *exec) constant(c *ssa.Const) *term.Term {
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

func (ex *exec) binOp(n *node, in *ssa.BinOp) *term.Term {
	x, y := ex.value(n, in.X), ex.value(n, in.Y)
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
	case token.EQL:
		return term.Eq(x, y)
	case token.NEQ:
		return term.Not(term.Eq(x, y))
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

func (ex *exec) unOp(n *node, in *ssa.UnOp) *term.Term {
	x := ex.value(n, in.X)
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
	return term.Resize(ex.value(n, in.X), to.Width(), !isUnsigned(in.X.Type()))
}

// call inlines a call to another function: its formula is built with the
// arguments' formulas in place of its parameters, and its panics,
// assumptions and loop limits count only when this call is reached.
//
// A call to proof.Assume adds its condition to the assumptions instead.
func (ex *exec) call(n *node, in *ssa.Call) {
	callee := in.Call.StaticCallee()
	if callee == nil || in.Call.IsInvoke() {
		unsupported(ex.fn, in.Pos(), "call through a function value or interface")
	}
	args := make([]*term.Term, len(in.Call.Args))
	for i, a := range in.Call.Args {
		args[i] = ex.value(n, a)
	}

	if callee.Pkg != nil && callee.Pkg.Pkg.Path() == assumePkg && callee.Name() == assumeName {
		ex.out.assume = term.And(ex.out.assume, term.Implies(n.reach, args[0]))
		return
	}

	sub := ex.t.call(callee, args)
	n.env[in] = sub.result
	ex.out.assume = term.And(ex.out.assume, term.Implies(n.reach, sub.assume))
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

// unfolded is a function's control flow with every loop unrolled, so it
// has no cycles and can be stepped through in one pass.
type unfolded struct {
	order []*node // each node after every node with an edge to it
	exits []*edge // edges that would go round a loop once too often
}

// node is one copy of a block: the block, and how many times each loop
// around it has gone round.
type node struct {
	block *ssa.BasicBlock
	iters map[*ssa.BasicBlock]int // loop header -> iteration, for loops containing block
	in    []*edge

	reach *term.Term // when control reaches this node
	env   env        // values when it does
}

// edge is control flowing from one node to the next block.
type edge struct {
	from *node
	to   *ssa.BasicBlock
}

// cond is when control takes this edge: the source is reached, and if it
// ends in a branch, the branch goes this way.
func (e *edge) cond() *term.Term {
	b := e.from.block
	ifInstr, isIf := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	if !isIf || b.Succs[0] == b.Succs[1] {
		return e.from.reach
	}
	c := e.from.env[ifInstr.Cond]
	if k, ok := ifInstr.Cond.(*ssa.Const); ok {
		c = term.Const(term.Bool, boolBit(constant.BoolVal(k.Value)))
	}
	if b.Succs[0] == e.to {
		return term.And(e.from.reach, c)
	}
	return term.And(e.from.reach, term.Not(c))
}

// unfold unrolls fn's loops up to max iterations each.
func unfold(fn *ssa.Function, max int) *unfolded {
	loops := findLoops(fn)
	nodes := map[string]*node{}
	u := &unfolded{}

	var visit func(n *node)
	visit = func(n *node) {
		for _, succ := range n.block.Succs {
			iters := map[*ssa.BasicBlock]int{}
			for h, c := range n.iters {
				if loops[h][succ] {
					iters[h] = c
				}
			}
			e := &edge{from: n, to: succ}
			if _, isHeader := loops[succ]; isHeader {
				if _, inside := n.iters[succ]; inside {
					iters[succ] = n.iters[succ] + 1 // going round again
					if iters[succ] >= max {
						u.exits = append(u.exits, e)
						continue
					}
				} else {
					iters[succ] = 0 // entering the loop
				}
			}
			key := nodeKey(succ, iters)
			next, seen := nodes[key]
			if !seen {
				next = &node{block: succ, iters: iters}
				nodes[key] = next
			}
			next.in = append(next.in, e)
			if !seen {
				visit(next)
			}
		}
	}
	entry := &node{block: fn.Blocks[0], iters: map[*ssa.BasicBlock]int{}}
	if _, isHeader := loops[entry.block]; isHeader {
		entry.iters[entry.block] = 0
	}
	nodes[nodeKey(entry.block, entry.iters)] = entry
	visit(entry)

	// Order nodes so each comes after all its predecessors.
	waiting := map[*node]int{}
	out := map[*node][]*node{}
	for _, n := range nodes {
		waiting[n] = len(n.in)
		for _, e := range n.in {
			out[e.from] = append(out[e.from], n)
		}
	}
	ready := []*node{entry}
	for len(ready) > 0 {
		n := ready[0]
		ready = ready[1:]
		u.order = append(u.order, n)
		for _, m := range out[n] {
			waiting[m]--
			if waiting[m] == 0 {
				ready = append(ready, m)
			}
		}
	}
	return u
}

func nodeKey(b *ssa.BasicBlock, iters map[*ssa.BasicBlock]int) string {
	parts := []string{fmt.Sprint(b.Index)}
	for h, c := range iters {
		parts = append(parts, fmt.Sprintf("%d:%d", h.Index, c))
	}
	sort.Strings(parts[1:])
	return strings.Join(parts, ",")
}

// findLoops returns, for each loop header, the set of blocks in its loop.
// A loop is found from a back edge: a jump to a block that dominates the
// jumping block, so every path to the jump went through the header.
func findLoops(fn *ssa.Function) map[*ssa.BasicBlock]map[*ssa.BasicBlock]bool {
	loops := map[*ssa.BasicBlock]map[*ssa.BasicBlock]bool{}
	for _, b := range fn.Blocks {
		for _, s := range b.Succs {
			if !s.Dominates(b) {
				continue
			}
			body := loops[s]
			if body == nil {
				body = map[*ssa.BasicBlock]bool{s: true}
				loops[s] = body
			}
			// Everything that reaches b without passing the header is in the loop.
			stack := []*ssa.BasicBlock{b}
			for len(stack) > 0 {
				x := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				if body[x] {
					continue
				}
				body[x] = true
				stack = append(stack, x.Preds...)
			}
		}
	}
	return loops
}

func predIndex(b, pred *ssa.BasicBlock) int {
	for i, p := range b.Preds {
		if p == pred {
			return i
		}
	}
	panic("symex: not a predecessor")
}

// loopPos picks a source position for a loop whose header block is b: its
// first real instruction, such as the loop condition, rather than the phi
// nodes that carry values around the loop.
func loopPos(b *ssa.BasicBlock) token.Pos {
	for _, in := range b.Instrs {
		if _, isPhi := in.(*ssa.Phi); !isPhi && in.Pos().IsValid() {
			return in.Pos()
		}
	}
	return token.NoPos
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
