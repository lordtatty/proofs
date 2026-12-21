package symex

import (
	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/go-proof/internal/term"
)

// TranslateSame turns the claim that f and g return equal results for equal
// arguments into a formula. They must have the same signature. Each gets its
// own copy of the arguments, so that neither sees what the other changes.
func TranslateSame(f, g *ssa.Function, opts Options) (tr *Translation, err error) {
	defer returnUnsupported(&tr, &err)
	for _, fn := range []*ssa.Function{f, g} {
		if !hasSource(fn) {
			return nil, noSource(fn, fn, fn.Pos())
		}
	}

	t := newTranslator(opts)
	names := paramNames(f)
	in, copied := t.inputs(f), t.inputs(g)
	params, args := in.params(names)
	t.covered = in.covered()
	_, copiedArgs := copied.params(names)

	ex := &exec{t: t, fn: g, out: outcome{assume: term.True()}}
	n := &node{reach: term.True()}
	first := t.call(t.captured(f, in.mem), args, in.mem, nil)
	ex.include(n, first)
	second := t.call(t.captured(g, copied.mem), copiedArgs, copied.mem, nil)
	ex.include(n, second)

	same := term.True()
	results := g.Signature.Results()
	for i := range results.Len() {
		a, b := first.result, second.result
		if results.Len() > 1 {
			a, b = a.(*compositeVal).parts[i], b.(*compositeVal).parts[i]
		}
		same = term.And(same, ex.equal(n, g.Pos(), results.At(i).Type(), a, b))
	}
	return t.translation(params, in, ex.out, same, opts), nil
}
