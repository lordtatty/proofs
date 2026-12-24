package symex

import (
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// checkName is the prove.Check function, recognised as Given is.
const checkName = "Check"

// Compared is what a prove.Check asks about: a comparison, or a call that
// returns a bool.
type Compared struct {
	Pos      token.Position // of the comparison's operator, or of the call's opening parenthesis
	Operands []Operand
	Deeply   bool // when it is for reflect.DeepEqual to find them the same
}

// Operand is one side of a comparison, or an argument of a call.
type Operand struct {
	Index int // which one it is, or Receiver
	val   value
	typ   types.Type
	mem   memory // what variables hold when it is compared
}

// Receiver is the Index of what a method is called on.
const Receiver = -1

// check handles a call to prove.Check(cond): the property is false when the
// code gets here and cond doesn't hold, and the code goes no further.
func (ex *exec) check(n *node, in ssa.CallInstruction, cond *term.Term) {
	pos := in.Pos()
	if ex.t.defers > 0 {
		// A deferred recover could hide that the check failed.
		unsupported(ex.fn, pos, "prove.Check inside code that uses defer; check the result after it instead")
	}
	if ex.t.guessing != "" {
		unsupported(ex.fn, pos, ex.t.guessing+" that calls prove.Check; check the result after it instead")
	}
	ex.out.checks = append(ex.out.checks, Site{When: ex.arrivesAt(n), Pos: position(ex.fn, pos)})
	if cond.IsTrue() {
		return
	}
	site := Site{When: term.And(n.reach, term.Not(cond)), Pos: position(ex.fn, pos), IsCheck: true}
	site.Compared = ex.compared(n, in.Common().Args[0])
	ex.out.panics = append(ex.out.panics, site)
}

// compared returns what cond, given to prove.Check, asks about, or nil if it is
// neither a comparison nor a call.
func (ex *exec) compared(n *node, cond ssa.Value) *Compared {
	switch cond := cond.(type) {
	case *ssa.BinOp:
		if isComparison(cond.Op) {
			mem := maps.Clone(n.mem)
			return &Compared{Pos: position(ex.fn, cond.Pos()), Operands: []Operand{
				{0, ex.value(n, cond.X), cond.X.Type(), mem},
				{1, ex.value(n, cond.Y), cond.Y.Type(), mem},
			}}
		}
	case *ssa.UnOp:
		if c := ex.compared(n, cond.X); c != nil && cond.Op == token.NOT {
			c := *c
			c.Deeply = false // it fails when they are the same
			return &c
		}
	case *ssa.Call:
		return ex.checked[cond]
	}
	return nil
}

// noteChecked keeps the arguments of call if prove.Check is given its result.
// This comes before the call, which may change what they lead to.
func (ex *exec) noteChecked(n *node, call *ssa.Call) {
	if !isChecked(call) {
		return
	}
	if ex.checked == nil {
		ex.checked = map[*ssa.Call]*Compared{}
	}
	common, mem := call.Common(), maps.Clone(n.mem)
	c := &Compared{Pos: position(ex.fn, call.Pos())}
	if callee := common.StaticCallee(); callee != nil {
		c.Deeply = callee.String() == deepEqualName
	}
	first := 0
	if common.Signature().Recv() != nil && !common.IsInvoke() {
		first = Receiver
	}
	args := common.Args
	if common.IsInvoke() {
		c.Operands = append(c.Operands, Operand{Receiver, ex.value(n, common.Value), common.Value.Type(), mem})
	}
	if common.Signature().Variadic() {
		args = args[:len(args)-1] // they may be written one by one
	}
	for i, arg := range args {
		if made, ok := arg.(*ssa.MakeInterface); ok && (!c.Deeply || holdSameType(args)) {
			arg = made.X
		}
		o := Operand{first + i, ex.value(n, arg), arg.Type(), mem}
		if o.Index == Receiver && isAddress(arg) { // x.M() is short for (&x).M()
			to := o.val.(*pointerVal)
			if len(to.targets) == 0 {
				continue // the code has panicked
			}
			o.val, o.typ = mem.load(to), arg.Type().Underlying().(*types.Pointer).Elem()
		}
		c.Operands = append(c.Operands, o)
	}
	ex.checked[call] = c
}

// holdSameType reports whether args are all put in an interface from the same
// type. If they aren't, what they hold may differ in just the type.
func holdSameType(args []ssa.Value) bool {
	first, ok := args[0].(*ssa.MakeInterface)
	return ok && !slices.ContainsFunc(args, func(arg ssa.Value) bool {
		made, ok := arg.(*ssa.MakeInterface)
		return !ok || !types.Identical(made.X.Type(), first.X.Type())
	})
}

// isAddress reports whether v is the address of a variable, or of part of one.
func isAddress(v ssa.Value) bool {
	switch v.(type) {
	case *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Global, *ssa.FreeVar:
		return true
	}
	return false
}

// isChecked reports whether v, or not v, is given to prove.Check.
func isChecked(v ssa.Value) bool {
	return slices.ContainsFunc(*v.Referrers(), func(by ssa.Instruction) bool {
		switch by := by.(type) {
		case *ssa.UnOp:
			return by.Op == token.NOT && isChecked(by)
		case *ssa.Call:
			return isCheck(by.Common().StaticCallee())
		}
		return false
	})
}

// checksWritten returns every prove.Check written in the property fn, or in a
// function of its package that it mentions, as one that nothing gets to. The
// translation skips code that it can tell never runs, and so would miss a check
// there.
func checksWritten(fn *ssa.Function) []Site {
	var sites []Site
	seen := map[*ssa.Function]bool{}
	var look func(*ssa.Function)
	look = func(in *ssa.Function) {
		if seen[in] || packageOf(in) != packageOf(fn) {
			return
		}
		seen[in] = true
		for _, b := range in.Blocks {
			for _, instr := range b.Instrs {
				if call, ok := instr.(ssa.CallInstruction); ok && isCheck(call.Common().StaticCallee()) {
					sites = append(sites, Site{When: term.False(), Pos: position(in, call.Pos())})
				}
				for _, v := range instr.Operands(nil) {
					if mentioned, ok := (*v).(*ssa.Function); ok {
						look(mentioned)
					}
				}
			}
		}
	}
	look(fn)
	return sites
}

func isCheck(fn *ssa.Function) bool {
	return fn != nil && fn.Pkg != nil && fn.Pkg.Pkg.Path() == assumePkg && fn.Name() == checkName
}

// packageOf returns fn's package, which a generic function's instances have
// only by way of the function they are made from.
func packageOf(fn *ssa.Function) *ssa.Package {
	if generic := fn.Origin(); generic != nil {
		fn = generic
	}
	return fn.Pkg
}

func isComparison(op token.Token) bool {
	_, isOrdering := comparisons[op]
	return isOrdering || op == token.EQL || op == token.NEQ
}
