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

// reading is an expression that may read a variable, or panic, and by when.
type reading struct {
	expr ast.Expr
	at   token.Pos // where ssa says the read is
	// inside has the opening bracket of each call or conversion, now done,
	// that it is an argument of.
	inside []token.Pos
	// isLate says that ssa reads it after any call that follows, as it does the
	// x of x += f(). Go doesn't promise that either.
	isLate bool
}

// isInsideOneOf reports whether r is an argument of one of calls. Go makes
// calls in order, so that settles it before any later one.
func (r reading) isInsideOneOf(calls map[token.Pos]bool) bool {
	return slices.ContainsFunc(r.inside, func(at token.Pos) bool { return calls[at] })
}

// earlyRead is a reading that Go may do before a call. The code has done it,
// giving load, unless it isLate.
type earlyRead struct {
	load   ssa.Value
	expr   ast.Expr
	isLate bool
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
		var differs *term.Term
		if e.isLate {
			differs = ex.readDiffers(n, e.load, before)
		} else {
			differs = ex.rereadDiffers(n, e.load, before)
		}
		ex.limitAt(n, differs, Site{
			Pos:    position(ex.fn, e.expr.Pos()),
			Reason: "the result depends on whether Go reads " + types.ExprString(e.expr) + " before or after a call in the same statement changes it, which Go doesn't promise",
			Remedy: "do one of them in a statement of its own first",
		})
	}
}

// earlyReads returns what Go may read either before or after the call in.
func (ex *exec) earlyReads(in *ssa.Call) []earlyRead {
	if known, ok := ex.t.earlyReads[in]; ok {
		return known
	}
	var found []earlyRead
	if before := ex.t.readingsAround(ex.fn)[in.Pos()]; len(before) > 0 {
		reads, calls := readsAndCalls(ex.fn)
		for _, r := range before {
			if load, ok := reads[r.at]; ok && !r.isInsideOneOf(calls) {
				found = append(found, earlyRead{load: load, expr: r.expr, isLate: r.isLate})
			}
		}
	}
	ex.t.earlyReads[in] = found
	return found
}

// beforeACall reports whether what fn does at pos comes before a call in the
// same statement, where Go doesn't promise that it does.
func (t *translator) beforeACall(fn *ssa.Function, pos token.Pos) bool {
	known, ok := t.beforeCalls[fn]
	if !ok {
		known = map[token.Pos]bool{}
		_, calls := readsAndCalls(fn)
		for call, before := range t.readingsAround(fn) {
			for _, r := range before {
				known[r.at] = known[r.at] || calls[call] && !r.isInsideOneOf(calls)
			}
		}
		t.beforeCalls[fn] = known
	}
	return known[pos]
}

// Unordered returns a panic that is BeforeACall as a place where the
// translation can't tell what happens.
func (s Site) Unordered() Site {
	return Site{
		When:   s.When,
		Pos:    s.Pos,
		Reason: "Go doesn't promise whether a panic (" + s.Reason + ") comes before or after a call in the same statement",
		Remedy: "do one of them in a statement of its own first",
	}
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
		if _, isCopy := load.X.(*ssa.SliceToArrayPointer); isCopy { // the slice has to be read again
			return differs(was, ex.wouldRead(n, load, n.mem))
		}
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

// readDiffers is when load, which the code has yet to do, would give something
// else now than it would have before a call that started with that memory.
func (ex *exec) readDiffers(n *node, load ssa.Value, before memory) *term.Term {
	return differs(ex.wouldRead(n, load, before), ex.wouldRead(n, load, n.mem))
}

// wouldRead returns what load gives where mem is what is in memory.
func (ex *exec) wouldRead(n *node, load ssa.Value, mem memory) value {
	panics := len(ex.out.panics)
	defer func() { ex.out.panics = ex.out.panics[:panics] }() // reading it for real adds them
	then := *n
	then.env, then.mem = maps.Clone(n.env), mem
	var work func(v ssa.Value)
	work = func(v ssa.Value) {
		switch v := v.(type) { // ssa works out where it is just before it reads it
		case *ssa.FieldAddr:
			work(v.X)
			ex.instruction(&then, v)
		case *ssa.IndexAddr:
			work(v.X)
			ex.instruction(&then, v)
		case *ssa.SliceToArrayPointer:
			ex.instruction(&then, v)
		}
	}
	if at, ok := load.(*ssa.UnOp); ok {
		work(at.X)
	}
	ex.instruction(&then, load.(ssa.Instruction))
	return then.env[load]
}

// differs is when two values of the same type aren't sure to be the same. It
// doesn't follow pointers.
func differs(a, b value) *term.Term {
	if a == b {
		return term.False()
	}
	if eitherUnseen(a, b) {
		return term.True()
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
		if fn.Synthetic == "" { // the compiler's own functions have none
			unsupported(fn, fn.Pos(), "code whose source isn't loaded")
		}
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
		r.assignment(n)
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

func (r readings) assignment(n *ast.AssignStmt) {
	var before []reading
	for _, left := range n.Lhs {
		before = r.target(left, before)
		if n.Tok != token.ASSIGN && n.Tok != token.DEFINE { // such as +=
			before = append(before, late(left))
		}
	}
	r.all(n.Rhs, before)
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
		return with(r.expr(e.Y, left), e, e.OpPos)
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
		return with(r.expr(e.X, before), e, e.Lparen)
	case *ast.KeyValueExpr:
		return r.all([]ast.Expr{e.Key, e.Value}, before)
	case *ast.CompositeLit:
		return r.all(e.Elts, before)
	case *ast.SliceExpr:
		return with(r.all([]ast.Expr{e.X, e.Low, e.High, e.Max}, before), e, e.Lbrack)
	}
	return before // a constant, a type or a function literal, or none
}

// late returns the reading of e, which an assignment such as += changes.
func late(e ast.Expr) reading {
	e = ast.Unparen(e)
	read := with(nil, e, e.Pos())[0]
	switch e := e.(type) {
	case *ast.SelectorExpr:
		read.at = e.Sel.Pos()
	case *ast.IndexExpr:
		read.at = e.Lbrack
	}
	read.isLate = true
	return read
}

func with(before []reading, e ast.Expr, at token.Pos) []reading {
	return append(slices.Clip(before), reading{expr: e, at: at})
}
