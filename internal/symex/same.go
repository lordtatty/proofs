package symex

import (
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// TranslateSame turns the claim that f and g return equal results for equal
// arguments into a formula. They must have the same signature. Each gets its
// own copy of the arguments, so that neither sees what the other changes.
func TranslateSame(f, g *ssa.Function, opts Options) (tr *Translation, err error) {
	defer returnGivingUp(&tr, &err)
	for _, fn := range []*ssa.Function{f, g} {
		if !hasSource(fn) {
			return nil, noSource(fn, fn, fn.Pos())
		}
	}

	return linked(opts, func(t *translator) (*Translation, []*inputs) { return t.same(f, g, opts) }, f, g), nil
}

// same is TranslateSame, with only the links between inputs that t has.
func (t *translator) same(f, g *ssa.Function, opts Options) (*Translation, []*inputs) {
	names := paramNames(f)
	in, copied := t.inputs(f), t.inputs(g)
	params, args := in.params(names)
	t.covered = in.covered()
	_, copiedArgs := copied.params(names)

	ex := &exec{t: t, fn: g, out: outcome{assume: term.True()}}
	n := &node{reach: term.True()}
	one, other := t.captured(f, in.mem), t.captured(g, copied.mem)
	maps.Copy(in.mem, t.seenMem)
	t.link(in, one, other)
	t.link(copied, one, other)
	in.mem.allowThreads()
	copied.mem.allowThreads()
	first := t.call(one, args, in.mem, nil)
	ex.include(n, first)
	second := t.call(other, copiedArgs, copied.mem, nil)
	ex.include(n, second)

	ex.out.limits = slices.Concat(ex.out.limits, first.leftRunning(f), second.leftRunning(g))
	ex.out.checks = append(ex.out.checks, slices.Concat(checksWritten(f), checksWritten(g))...)

	for i, e := range copied.errors {
		in.errors[i].read = in.errors[i].read || e.read
	}

	same := term.True()
	results := g.Signature.Results()
	for i := range results.Len() {
		a, b := first.result, second.result
		if results.Len() > 1 {
			a, b = a.(*compositeVal).parts[i], b.(*compositeVal).parts[i]
		}
		same = term.And(same, ex.agree(n, results.At(i).Type(), a, b))
	}
	return t.translation(params, in, ex.out, same, opts), []*inputs{in, copied}
}

// agree is a == b for two results of type typ, except that a NaN agrees with
// any other.
func (ex *exec) agree(n *node, typ types.Type, a, b value) *term.Term {
	a, b = ex.seen(n, a, typ, ex.fn.Pos()), ex.seen(n, b, typ, ex.fn.Pos())
	same := term.True()
	switch u := typ.Underlying().(type) {
	case *types.Struct:
		for i := range u.NumFields() {
			if u.Field(i).Name() != "_" {
				same = term.And(same, ex.agree(n, u.Field(i).Type(), a.(*compositeVal).parts[i], b.(*compositeVal).parts[i]))
			}
		}
		return same
	case *types.Array:
		for i := range a.(*compositeVal).parts {
			same = term.And(same, ex.agree(n, u.Elem(), a.(*compositeVal).parts[i], b.(*compositeVal).parts[i]))
		}
		return same
	}
	same = ex.equal(n, ex.fn.Pos(), typ, a, b)
	if f, ok := formatOf(typ); ok {
		same = term.Or(same, term.And(f.IsNaN(a.(*term.Term)), f.IsNaN(b.(*term.Term))))
	}
	return same
}
