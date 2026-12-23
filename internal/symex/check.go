package symex

import (
	"go/token"
	"go/types"
	"math"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// checkName is the prove.Check function, recognised as Given is.
const checkName = "Check"

// Operand is one side of the comparison given to prove.Check.
type Operand struct {
	val value
	typ types.Type
}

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
	if cmp, ok := in.Common().Args[0].(*ssa.BinOp); ok && isComparison(cmp.Op) {
		site.Compared = &[2]Operand{
			{ex.value(n, cmp.X), cmp.X.Type()},
			{ex.value(n, cmp.Y), cmp.Y.Type()},
		}
	}
	ex.out.panics = append(ex.out.panics, site)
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

// Shown returns the operand's value for the inputs in model, or false if it is
// of a type that isn't shown.
func (o Operand) Shown(model term.Env) (string, bool) { return shown(o.val, o.typ, model) }

func shown(val value, typ types.Type, model term.Env) (string, bool) {
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		v, ok := val.(*term.Term)
		if !ok {
			return "", false
		}
		return shownScalar(term.Eval(v, model), v.Sort(), u), true
	case *types.Struct:
		var fields []string
		for i := range u.NumFields() {
			text, ok := shown(val.(*compositeVal).parts[i], u.Field(i).Type(), model)
			if !ok {
				return "", false
			}
			fields = append(fields, u.Field(i).Name()+":"+text)
		}
		return "{" + strings.Join(fields, " ") + "}", true
	}
	return "", false
}

func shownScalar(bits uint64, sort term.Sort, typ *types.Basic) string {
	switch {
	case typ.Info()&types.IsBoolean != 0:
		return strconv.FormatBool(bits == 1)
	case typ.Info()&types.IsFloat != 0 && sort.Width() == 32:
		return strconv.FormatFloat(float64(math.Float32frombits(uint32(bits))), 'g', -1, 32)
	case typ.Info()&types.IsFloat != 0:
		return strconv.FormatFloat(math.Float64frombits(bits), 'g', -1, 64)
	case isUnsigned(typ):
		return strconv.FormatUint(bits, 10)
	}
	return strconv.FormatInt(term.Signed(bits, sort.Width()), 10)
}
