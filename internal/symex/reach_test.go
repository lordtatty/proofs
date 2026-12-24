package symex_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/symex"
)

// A function has no code until its package is put in SSA form, which another
// proof may be doing at the time.
func TestCallsAreReadOnceTheirPackageIsInSSAForm(t *testing.T) {
	t.Parallel()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", "package p\nfunc f() { g() }\nfunc g() {}", 0)
	require.NoError(t, err)
	info := &types.Info{
		Types: map[ast.Expr]types.TypeAndValue{},
		Defs:  map[*ast.Ident]types.Object{},
		Uses:  map[*ast.Ident]types.Object{},
	}
	files := []*ast.File{file}
	pkg, err := (&types.Config{}).Check("p", fset, files, info)
	require.NoError(t, err)
	p := ssa.NewProgram(fset, 0).CreatePackage(pkg, files, info, false) // not built yet

	assert.Equal(t, []*ssa.Function{p.Func("g")}, symex.CalledBy(p.Func("f")))
}
