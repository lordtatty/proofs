package symex_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"math/rand/v2"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/lordtatty/proofs/internal/term"
)

// Each says the same about F twice: with prove.Check, and by returning a bool.
const checkSrc = `
func Checked(a A, b B)       { prove.Check(F(a, b)%3 != 0) }
func Returned(a A, b B) bool { return F(a, b)%3 != 0 }

func CheckedInIf(a A, b B) {
	if v := F(a, b); v%2 == 0 {
		prove.Check(v%3 != 0)
	}
}

func ReturnedInIf(a A, b B) bool {
	v := F(a, b)
	return v%2 != 0 || v%3 != 0
}

func CheckedInLoop(a A, b B) {
	v := F(a, b)
	for i := range uint64(3) {
		prove.Check(v%7 != i)
	}
}

func ReturnedInLoop(a A, b B) bool {
	v := F(a, b)
	return v%7 != 0 && v%7 != 1 && v%7 != 2
}
`

// proveOnly imports a package prove that has just Check, which is recognised by
// name. The real one can't be imported from source made up here.
type proveOnly struct{}

func (proveOnly) Import(path string) (*types.Package, error) {
	pkg := types.NewPackage(path, "prove")
	cond := types.NewTuple(types.NewParam(token.NoPos, pkg, "cond", types.Typ[types.Bool]))
	pkg.Scope().Insert(types.NewFunc(token.NoPos, pkg, "Check", types.NewSignatureType(nil, nil, nil, cond, nil, false)))
	pkg.MarkComplete()
	return pkg, nil
}

// buildWithProve is build for source that imports package prove.
func buildWithProve(t *testing.T, src string) *ssa.Package {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", src, parser.SkipObjectResolution)
	require.NoError(t, err)
	pkg, _, err := ssautil.BuildPackage(&types.Config{Importer: proveOnly{}},
		fset, types.NewPackage("p", "p"), []*ast.File{file}, ssa.SanityCheckFunctions)
	require.NoError(t, err)
	return pkg
}

// FuzzChecksAgreeWithReturnedBools makes a random function F, as
// FuzzTranslatedFunctionsGiveWhatGoGives does, and checks that a property with
// prove.Check is broken by just the inputs that Go says break it, and that the
// same property returning a bool is too. It also checks which inputs get to
// the check.
func FuzzChecksAgreeWithReturnedBools(f *testing.F) {
	seeds := rand.New(rand.NewPCG(3, 4))
	for range 20 {
		program := make([]byte, 64)
		for i := range program {
			program[i] = byte(seeds.Uint32())
		}
		f.Add(program, seeds.Uint64(), seeds.Uint64())
	}
	rules := []struct {
		name           string
		holds, arrives func(v uint64) bool
	}{
		{"", func(v uint64) bool { return v%3 != 0 }, func(uint64) bool { return true }},
		{"InIf", func(v uint64) bool { return v%2 != 0 || v%3 != 0 }, func(v uint64) bool { return v%2 == 0 }},
		{"InLoop", func(v uint64) bool { return v%7 > 2 }, func(uint64) bool { return true }},
	}
	f.Fuzz(func(t *testing.T, program []byte, a, b uint64) {
		fn := generated(program)
		names := strings.NewReplacer("a A", "a "+kinds[fn.params[0]].name, "b B", "b "+kinds[fn.params[1]].name)
		src := strings.Replace(fn.source(), "package p\n", "package p\n\nimport \"github.com/lordtatty/proofs/prove\"\n", 1)
		pkg := buildWithProve(t, src+names.Replace(checkSrc))
		for _, rule := range rules {
			checked, returned := translate(t, pkg, "Checked"+rule.name), translate(t, pkg, "Returned"+rule.name)
			for _, in := range fn.inputs(a, b) {
				v, panicked := fn.run(in)
				env := term.Env{}
				for i, p := range checked.Params {
					env[p.Var.Name()] = kinds[fn.params[i]].mask(in[i])
				}
				broken := panicked || !rule.holds(v)
				if got := anyFires(checked.Panics, env); got != broken {
					t.Fatalf("with %s, Checked%s is broken = %v, Go says %v, for\n%s", fn.described(in), rule.name, got, broken, fn.source())
				}
				if got := anyFires(returned.Panics, env) || term.Eval(returned.Result, env) == 0; got != broken {
					t.Fatalf("with %s, Returned%s is broken = %v, Go says %v, for\n%s", fn.described(in), rule.name, got, broken, fn.source())
				}
				arrives := !panicked && rule.arrives(v)
				if got := anyFires(checked.Checks, env); got != arrives {
					t.Fatalf("with %s, Checked%s gets to its check = %v, Go says %v, for\n%s", fn.described(in), rule.name, got, arrives, fn.source())
				}
			}
		}
	})
}
