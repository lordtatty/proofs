package symex

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/float"
	"github.com/lordtatty/proofs/internal/term"
)

// A float is a term holding its bits. As that looks just like an integer,
// anything that works on terms must ask for the format of their type first.

// formatOf returns the format of the floats of type typ, if it is a float type.
func formatOf(typ types.Type) (float.Format, bool) {
	if b, ok := typ.Underlying().(*types.Basic); ok {
		switch b.Kind() {
		case types.Float32:
			return float.Float32, true
		case types.Float64, types.UntypedFloat:
			return float.Float64, true
		}
	}
	return float.Format{}, false
}

func isFloat(typ types.Type) bool {
	_, ok := formatOf(typ)
	return ok
}

func floatConstant(f float.Format, v constant.Value) *term.Term {
	if f == float.Float32 {
		x, _ := constant.Float32Val(v)
		return float.Of32(x)
	}
	x, _ := constant.Float64Val(v)
	return float.Of64(x)
}

// floatOp handles x op y for two floats, other than == and !=.
func (ex *exec) floatOp(n *node, in *ssa.BinOp, f float.Format, x, y *term.Term) *term.Term {
	switch in.Op {
	case token.ADD:
		ex.refuseFused(n, in, x, y)
		return f.Add(x, y)
	case token.SUB:
		ex.refuseFused(n, in, x, y)
		return f.Sub(x, y)
	case token.MUL:
		product := f.Mul(x, y)
		ex.t.products[product] = true
		return product
	case token.QUO:
		quotient := f.Div(x, y)
		if of, ok := ex.t.shares[x]; ok && of.places == 0 {
			if places, ok := powerOfTen(f, y); ok {
				ex.t.shares[quotient] = share{of.number, of.unsigned, places}
			}
		}
		return quotient
	case token.LSS:
		return f.Less(x, y)
	case token.LEQ:
		return f.LessEq(x, y)
	case token.GTR:
		return f.Less(y, x)
	case token.GEQ:
		return f.LessEq(y, x)
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("operator %v on type %v", in.Op, in.X.Type()))
	return nil
}

// share is an integer over 10^places, as a float: the integer converted to a
// float, then divided.
type share struct {
	number   *term.Term
	unsigned bool
	places   int
}

// powerOfTen returns which power of ten y is, if it is just that, from 10 up. As
// a float32, 1e11 isn't.
func powerOfTen(f float.Format, y *term.Term) (int, bool) {
	for power, ten := 1, 10.0; power <= float.MostPlaces; power, ten = power+1, ten*10 {
		if y.Kind() == term.KindConst && f.To(float.Float64, y).Value() == float.Of64(ten).Value() {
			return power, true
		}
	}
	return 0, false
}

// refuseFused marks the sum in as past a limit if x or y may be a product, on
// machines where Go may then round once rather than twice.
func (ex *exec) refuseFused(n *node, in *ssa.BinOp, x, y *term.Term) {
	if ex.t.opts.MayFuse && (ex.mayBeProduct(x) || ex.mayBeProduct(y)) {
		ex.limitAt(n, term.True(), Site{
			Pos:    position(ex.fn, in.Pos()),
			Reason: "Go may round a multiplication and the addition after it only once on this computer's processor",
		})
	}
}

// mayBeProduct reports whether t is the product of two floats, perhaps
// negated, or may be one depending on a condition.
func (ex *exec) mayBeProduct(t *term.Term) bool {
	known, ok := ex.t.products[t]
	if !ok {
		if t.Kind() == term.KindIte || t.Kind() == term.KindBvXor {
			known = slices.ContainsFunc(t.Args(), ex.mayBeProduct)
		}
		ex.t.products[t] = known
	}
	return known
}

// convertFloat handles converting x to or from a float.
func (ex *exec) convertFloat(n *node, in *ssa.Convert, x *term.Term) *term.Term {
	from, isFloat := formatOf(in.X.Type())
	to, toFloat := formatOf(in.Type())
	switch {
	case isFloat && toFloat:
		return from.To(to, x)
	case toFloat:
		result := to.OfInt(x, !isUnsigned(in.X.Type()))
		ex.t.shares[result] = share{number: x, unsigned: isUnsigned(in.X.Type())}
		return result
	}
	sort := sortOf(ex.fn, in.Type(), in.Pos())
	i, fits := from.ToInt(x, sort.Width(), !isUnsigned(in.Type()))
	return ex.unpromised(n, term.Not(fits), "converted", i, Site{
		Pos:    position(ex.fn, in.Pos()),
		Reason: fmt.Sprintf("the result depends on converting a float that doesn't fit in %v, which Go doesn't promise", in.Type()),
		Remedy: "check that it fits first",
	})
}

// unpromised returns t, but a new unknown when cond holds, as Go doesn't say
// what the value is then.
func (ex *exec) unpromised(n *node, cond *term.Term, name string, t *term.Term, why Site) *term.Term {
	if cond.IsFalse() {
		return t
	}
	why.When = term.And(n.reach, cond)
	ex.out.guesses = append(ex.out.guesses, why)
	return term.Ite(cond, ex.t.unknownOf(name, t.Sort()), t)
}

// floatBits returns the bits of x, as math.Float64bits does.
func (ex *exec) floatBits(n *node, f float.Format, x *term.Term, pos token.Pos) *term.Term {
	bits := ex.unpromised(n, f.IsNaN(x), "nan", x, Site{
		Pos:    position(ex.fn, pos),
		Reason: "the result depends on the bits of a NaN, which Go doesn't promise",
		Remedy: "use math.IsNaN first",
	})
	// It is still a NaN, of any kind: Go keeps one that isn't quiet as it is.
	return term.Ite(f.IsNaN(bits), bits, x)
}

// extremeOf is math.Max(x, y), or math.Min(x, y) if least holds. Unlike the
// built-in functions, they prefer an infinity to a NaN.
func extremeOf(least bool, x, y *term.Term) *term.Term {
	f, end := float.Float64, float.Of64(math.Inf(1))
	if least {
		end = float.Of64(math.Inf(-1))
	}
	return term.Ite(term.Or(f.Eq(x, end), f.Eq(y, end)), end, pick(least, f.Min, f.Max)(x, y))
}
