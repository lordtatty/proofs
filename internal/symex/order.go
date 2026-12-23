package symex

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// Go doesn't say whether x + f() reads x before or after it calls f. The code
// here reads it before, and Go's compiler often reads it after. So where a call
// changes something that the same statement has read already, and Go promises
// no order, the code has gone past a limit.

// reading is an expression that may read a variable, and by when.
type reading struct {
	expr ast.Expr
	at   token.Pos // where ssa says the read is
	// inside has the opening bracket of each call or conversion, now done,
	// that it is an argument of.
	inside []token.Pos
}

// earlyRead is a reading that the code has done, giving load.
type earlyRead struct {
	load ssa.Value
	expr ast.Expr
}

// readings lists, for a call by the position of its opening bracket, what
// the same statement writes before it but may read after it.
type readings map[token.Pos][]reading

// call translates in, and records when what it changes makes the order that
// Go works things out in matter.
func (ex *exec) call(n *node, in *ssa.Call) {
	early := ex.earlyReads(in)
	var before memory
	if len(early) > 0 {
		before = maps.Clone(n.mem)
	}
	ex.called(n, in)
	for _, e := range early {
		ex.limitAt(n, ex.rereadDiffers(n, e.load, before), Site{
			Pos:    position(ex.fn, e.expr.Pos()),
			Reason: "the result depends on whether Go reads " + types.ExprString(e.expr) + " before or after a call in the same statement changes it, which Go doesn't promise",
			Remedy: "do one of them in a statement of its own first",
		})
	}
}

// earlyReads returns what has been read by the time of the call in, and could
// as well be read after it.
func (ex *exec) earlyReads(in *ssa.Call) []earlyRead {
	if known, ok := ex.t.earlyReads[in]; ok {
		return known
	}
	var found []earlyRead
	if before := ex.t.readingsAround(ex.fn)[in.Pos()]; len(before) > 0 {
		reads, calls := readsAndCalls(ex.fn)
		for _, r := range before {
			// Go makes calls in order, so what an earlier one was given has
			// been read.
			if load, ok := reads[r.at]; ok && !slices.ContainsFunc(r.inside, func(at token.Pos) bool { return calls[at] }) {
				found = append(found, earlyRead{load: load, expr: r.expr})
			}
		}
	}
	ex.t.earlyReads[in] = found
	return found
}

// readsAndCalls returns what in fn reads a variable, and the calls it makes
// other than to built-in functions, by position.
func readsAndCalls(fn *ssa.Function) (reads map[token.Pos]ssa.Value, calls map[token.Pos]bool) {
	reads, calls = map[token.Pos]ssa.Value{}, map[token.Pos]bool{}
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			v, ok := instr.(ssa.Value)
			if !ok {
				continue
			}
			if readsVariable(v) {
				reads[sourcePos(v)] = v
			} else if call, ok := v.(*ssa.Call); ok {
				_, isBuiltin := call.Call.Value.(*ssa.Builtin)
				calls[v.Pos()] = !isBuiltin
			}
		}
	}
	return reads, calls
}

// readsVariable reports whether v is worked out from what a variable holds.
func readsVariable(v ssa.Value) bool {
	switch v := v.(type) {
	case *ssa.UnOp:
		return v.Op == token.MUL
	case *ssa.Lookup:
		return true
	case *ssa.Convert:
		return isString(v.Type()) && !isString(v.X.Type())
	case *ssa.Call:
		b, ok := v.Call.Value.(*ssa.Builtin)
		return ok && b.Name() == "len" && isMap(v.Call.Args[0].Type())
	}
	return false
}

func isMap(typ types.Type) bool {
	_, ok := typ.Underlying().(*types.Map)
	return ok
}

// rereadDiffers is when load would give something else now, after a call that
// started with the memory before.
func (ex *exec) rereadDiffers(n *node, load ssa.Value, before memory) *term.Term {
	was, done := n.env[load]
	if !done { // it is only read on some of the paths here
		return term.Const(term.Bool, boolBit(changed(before, n.mem)))
	}
	switch load := load.(type) {
	case *ssa.UnOp:
		now := ex.loaded(n, ex.value(n, load.X).(*pointerVal), load.Type(), load.Pos())
		return differs(was, now)
	case *ssa.Lookup:
		return differs(was, ex.lookup(n, load))
	case *ssa.Convert:
		return term.Not(ex.sameBytes(n, was.(*sliceVal), ex.convertString(n, load).(*sliceVal), load.Pos()))
	case *ssa.Call:
		return differs(was, n.mem.mapAt(ex.value(n, load.Call.Args[0]).(*pointerVal)).size)
	}
	return term.True()
}

// differs is when two values of the same type aren't sure to be the same. It
// doesn't follow pointers.
func differs(a, b value) *term.Term {
	if a == b {
		return term.False()
	}
	switch a := a.(type) {
	case *term.Term:
		return term.Not(term.Eq(a, b.(*term.Term)))
	case *pointerVal:
		return term.Not(samePointer(a, b.(*pointerVal)))
	case *compositeVal:
		differ := term.False()
		for i := range a.parts {
			differ = term.Or(differ, differs(a.parts[i], b.(*compositeVal).parts[i]))
		}
		return differ
	case *sliceVal:
		b := b.(*sliceVal)
		return term.Or(differs(a.array, b.array), term.Or(differs(a.off, b.off), differs(a.len, b.len)))
	}
	return term.True()
}

// readingsAround returns the readings of fn, working out those of the declared
// function it is in the first time.
func (t *translator) readingsAround(fn *ssa.Function) readings {
	for fn.Parent() != nil && fn.Parent().Syntax() != nil {
		fn = fn.Parent()
	}
	src := fn.Syntax()
	if src == nil {
		return nil
	}
	if known, ok := t.readings[src]; ok {
		return known
	}
	found := readings{}
	ast.Inspect(src, func(n ast.Node) bool {
		found.statement(n)
		return true
	})
	t.readings[src] = found
	return found
}

// statement adds the calls that n makes, if it is a statement or a part of
// one that is worked out in one go. Any statements inside it are left out.
func (r readings) statement(n ast.Node) {
	switch n := n.(type) {
	case *ast.AssignStmt:
		var before []reading
		for _, left := range n.Lhs {
			before = r.target(left, before)
		}
		r.all(n.Rhs, before)
	case *ast.IncDecStmt:
		r.target(n.X, nil)
	case *ast.ExprStmt:
		r.expr(n.X, nil)
	case *ast.ReturnStmt:
		r.all(n.Results, nil)
	case *ast.ValueSpec:
		r.all(n.Values, nil)
	case *ast.DeferStmt:
		r.expr(n.Call, nil)
	case *ast.IfStmt:
		r.expr(n.Cond, nil)
	case *ast.ForStmt:
		r.expr(n.Cond, nil)
	case *ast.SwitchStmt:
		r.expr(n.Tag, nil)
	case *ast.RangeStmt:
		r.expr(n.X, nil)
	case *ast.CaseClause:
		for _, e := range n.List {
			r.expr(e, nil)
		}
	}
}

// target is expr for one that is assigned to, or has its address taken. That
// doesn't read e itself, but may read what leads to it.
func (r readings) target(e ast.Expr, before []reading) []reading {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return before
	case *ast.SelectorExpr:
		return r.expr(e.X, before)
	case *ast.StarExpr:
		return r.expr(e.X, before)
	case *ast.IndexExpr:
		return r.expr(e.Index, r.expr(e.X, before))
	default:
		return r.expr(e, before)
	}
}

func (r readings) all(exprs []ast.Expr, before []reading) []reading {
	for _, e := range exprs {
		before = r.expr(e, before)
	}
	return before
}

// expr adds the calls in e to r, given what may still be read of what comes
// before it, and returns that with what e reads.
func (r readings) expr(e ast.Expr, before []reading) []reading {
	switch e := e.(type) {
	case *ast.Ident:
		return with(before, e, e.Pos())
	case *ast.SelectorExpr:
		return with(r.expr(e.X, before), e, e.Sel.Pos())
	case *ast.StarExpr:
		return with(r.expr(e.X, before), e, e.Pos())
	case *ast.IndexExpr:
		return with(r.all([]ast.Expr{e.X, e.Index}, before), e, e.Lbrack)
	case *ast.UnaryExpr:
		if e.Op == token.AND {
			return r.target(e.X, before)
		}
		return r.expr(e.X, before)
	case *ast.BinaryExpr:
		left := r.expr(e.X, before)
		if e.Op == token.LAND || e.Op == token.LOR { // Go settles the left first
			right := r.expr(e.Y, before)
			return append(left, right[len(before):]...)
		}
		return r.expr(e.Y, left)
	case *ast.CallExpr:
		// A method may be given a copy of what a pointer leads to, which ssa
		// says is read at the call.
		inside := r.expr(e.Fun, before)
		if method, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok {
			inside = with(inside, method.X, e.Lparen)
		}
		inside = with(r.all(e.Args, inside), e, e.Lparen)
		r[e.Lparen] = before
		after := slices.Clone(before)
		for _, read := range inside[len(before):] {
			read.inside = append(slices.Clone(read.inside), e.Lparen)
			after = append(after, read)
		}
		return after
	}
	return r.parts(e, before)
}

// parts is expr for one that only puts together what is inside it.
func (r readings) parts(e ast.Expr, before []reading) []reading {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return r.expr(e.X, before)
	case *ast.TypeAssertExpr:
		return r.expr(e.X, before)
	case *ast.KeyValueExpr:
		return r.all([]ast.Expr{e.Key, e.Value}, before)
	case *ast.CompositeLit:
		return r.all(e.Elts, before)
	case *ast.SliceExpr:
		return r.all([]ast.Expr{e.X, e.Low, e.High, e.Max}, before)
	}
	return before // a constant, a type or a function literal, or none
}

func with(before []reading, e ast.Expr, at token.Pos) []reading {
	return append(slices.Clip(before), reading{expr: e, at: at})
}
