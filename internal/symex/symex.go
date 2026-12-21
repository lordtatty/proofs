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
// Only a small part of Go is supported so far: integers and booleans,
// arithmetic without division, comparisons, if/else, && and ||, and calls
// to other such functions without loops or recursion. Anything else is
// reported as an *UnsupportedError rather than guessed at.
package symex

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/go-proof/internal/term"
)

// Translation is a function turned into a formula.
type Translation struct {
	// Params holds one variable per parameter, named after it.
	Params []*term.Term
	// Result is the function's return value in terms of Params.
	Result *term.Term
	// Assumptions holds when every proof.Assume the code reached was
	// given true. Inputs that break an assumption are not counted.
	Assumptions *term.Term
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
	What string         // what was found, such as "loop" or "division"
}

func (e *UnsupportedError) Error() string {
	if e.Pos.IsValid() {
		return fmt.Sprintf("%v: unsupported: %s", e.Pos, e.What)
	}
	return "unsupported: " + e.What
}

// Translate turns fn into a formula. fn must return exactly one value.
func Translate(fn *ssa.Function) (tr *Translation, err error) {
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

	var params []*term.Term
	for _, p := range fn.Params {
		params = append(params, term.Var(p.Name(), sortOf(fn, p.Type(), p.Pos())))
	}
	result, assume := (&translator{}).call(fn, params)
	return &Translation{Params: params, Result: result, Assumptions: assume}, nil
}

// translator holds state shared across one Translate, including inlined calls.
type translator struct {
	stack []*ssa.Function // functions being translated, to spot recursion
}

// frame is one function being translated: like a stack frame when running
// code, but holding formulas instead of values.
type frame struct {
	fn     *ssa.Function
	assume *term.Term // all assumptions so far, each guarded by its block being reached
	values map[ssa.Value]*term.Term
	reach  map[*ssa.BasicBlock]*term.Term // when control reaches each block
}

// call translates fn applied to args and returns its result formula.
func (t *translator) call(fn *ssa.Function, args []*term.Term) (result, assumptions *term.Term) {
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

	f := &frame{
		fn:     fn,
		assume: term.True(),
		values: map[ssa.Value]*term.Term{},
		reach:  map[*ssa.BasicBlock]*term.Term{},
	}
	for i, p := range fn.Params {
		f.values[p] = args[i]
	}

	// Blocks are handled in an order where every block comes after all the
	// blocks that can jump to it, so its reach condition and incoming
	// values are always ready.
	for _, b := range topoOrder(fn) {
		f.reach[b] = f.reachCondition(b)
		for _, instr := range b.Instrs {
			if ret, ok := instr.(*ssa.Return); ok {
				// Every return so far, in the form: if this return is reached
				// then its value, else whatever the later returns give.
				v := f.value(ret.Results[0])
				if result == nil {
					result = v
				} else {
					result = term.Ite(f.reach[b], v, result)
				}
				continue
			}
			t.instruction(f, instr)
		}
	}
	return result, f.assume
}

// reachCondition is when control arrives at b: entering the function, or
// along any edge from a block that jumps or branches to b.
func (f *frame) reachCondition(b *ssa.BasicBlock) *term.Term {
	if len(b.Preds) == 0 {
		return term.True()
	}
	var cond *term.Term
	for _, p := range b.Preds {
		e := f.edge(p, b)
		if cond == nil {
			cond = e
		} else {
			cond = term.Or(cond, e)
		}
	}
	return cond
}

// edge is when control flows from block `from` directly to block `to`.
func (f *frame) edge(from, to *ssa.BasicBlock) *term.Term {
	reach, ok := f.reach[from]
	if !ok {
		return term.False() // from is unreachable
	}
	ifInstr, isIf := from.Instrs[len(from.Instrs)-1].(*ssa.If)
	if !isIf || from.Succs[0] == from.Succs[1] {
		return reach // a plain jump
	}
	cond := f.values[ifInstr.Cond]
	if from.Succs[0] == to {
		return term.And(reach, cond)
	}
	return term.And(reach, term.Not(cond))
}

// instruction translates one SSA instruction, recording the formula for any
// value it defines.
func (t *translator) instruction(f *frame, instr ssa.Instruction) {
	switch in := instr.(type) {
	case *ssa.Jump, *ssa.If, *ssa.DebugRef:
		// Control flow is handled by reachCondition and edge.
	case *ssa.BinOp:
		f.values[in] = f.binOp(in)
	case *ssa.UnOp:
		f.values[in] = f.unOp(in)
	case *ssa.Phi:
		f.values[in] = f.phi(in)
	case *ssa.Call:
		f.call(t, in)
	default:
		unsupported(f.fn, instr.Pos(), fmt.Sprintf("instruction %q", instr))
	}
}

// value returns the formula for an SSA value.
func (f *frame) value(v ssa.Value) *term.Term {
	if c, ok := v.(*ssa.Const); ok {
		return f.constant(c)
	}
	tm, ok := f.values[v]
	if !ok {
		unsupported(f.fn, v.Pos(), fmt.Sprintf("value %s (%T)", v.Name(), v))
	}
	return tm
}

func (f *frame) constant(c *ssa.Const) *term.Term {
	s := sortOf(f.fn, c.Type(), c.Pos())
	if s.IsBool() {
		return term.Const(term.Bool, boolBit(constant.BoolVal(c.Value)))
	}
	if v, ok := constant.Int64Val(c.Value); ok {
		return term.Int(s.Width(), v)
	}
	v, _ := constant.Uint64Val(c.Value)
	return term.Const(s, v)
}

func (f *frame) binOp(in *ssa.BinOp) *term.Term {
	x, y := f.value(in.X), f.value(in.Y)
	unsigned := isUnsigned(in.X.Type())
	switch in.Op {
	case token.ADD:
		return term.Add(x, y)
	case token.SUB:
		return term.Sub(x, y)
	case token.MUL:
		return term.Mul(x, y)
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
	unsupported(f.fn, in.Pos(), fmt.Sprintf("operator %v", in.Op))
	return nil
}

func (f *frame) unOp(in *ssa.UnOp) *term.Term {
	x := f.value(in.X)
	switch in.Op {
	case token.SUB:
		return term.Neg(x)
	case token.NOT:
		return term.Not(x)
	}
	unsupported(f.fn, in.Pos(), fmt.Sprintf("operator %v", in.Op))
	return nil
}

// phi is where control paths merge, as after an if/else or in a && b. Its
// value depends on which block control arrived from.
func (f *frame) phi(in *ssa.Phi) *term.Term {
	b := in.Block()
	var result *term.Term
	for i, p := range b.Preds {
		v := f.value(in.Edges[i])
		if result == nil {
			result = v
		} else {
			result = term.Ite(f.edge(p, b), v, result)
		}
	}
	return result
}

// call inlines a call to another function: its formula is built with the
// arguments' formulas in place of its parameters.
//
// A call to proof.Assume adds its condition to the assumptions instead.
// Either way, assumptions only count when the call is actually reached.
func (f *frame) call(t *translator, in *ssa.Call) {
	callee := in.Call.StaticCallee()
	if callee == nil || in.Call.IsInvoke() {
		unsupported(f.fn, in.Pos(), "call through a function value or interface")
	}
	args := make([]*term.Term, len(in.Call.Args))
	for i, a := range in.Call.Args {
		args[i] = f.value(a)
	}
	reached := f.reach[in.Block()]

	if callee.Pkg != nil && callee.Pkg.Pkg.Path() == assumePkg && callee.Name() == assumeName {
		f.assume = term.And(f.assume, term.Implies(reached, args[0]))
		return
	}
	result, assume := t.call(callee, args)
	f.values[in] = result
	f.assume = term.And(f.assume, term.Implies(reached, assume))
}

// topoOrder returns fn's reachable blocks so that each block comes after
// every block that jumps to it. A cycle means a loop, which is unsupported.
func topoOrder(fn *ssa.Function) []*ssa.BasicBlock {
	const (
		unvisited = iota
		visiting
		done
	)
	state := map[*ssa.BasicBlock]int{}
	var post []*ssa.BasicBlock
	var visit func(b *ssa.BasicBlock)
	visit = func(b *ssa.BasicBlock) {
		state[b] = visiting
		for _, s := range b.Succs {
			switch state[s] {
			case visiting:
				unsupported(fn, loopPos(s), "loop")
			case unvisited:
				visit(s)
			}
		}
		state[b] = done
		post = append(post, b)
	}
	visit(fn.Blocks[0])

	order := make([]*ssa.BasicBlock, len(post))
	for i, b := range post {
		order[len(post)-1-i] = b
	}
	return order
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
	case types.Bool:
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

func unsupported(fn *ssa.Function, pos token.Pos, what string) {
	var p token.Position
	if pos.IsValid() && fn.Prog != nil {
		p = fn.Prog.Fset.Position(pos)
	}
	panic(&UnsupportedError{Pos: p, What: what})
}
