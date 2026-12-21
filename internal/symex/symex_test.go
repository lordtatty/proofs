package symex_test

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"math"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/lordtatty/go-proof/internal/solve"
	"github.com/lordtatty/go-proof/internal/symex"
	"github.com/lordtatty/go-proof/internal/term"
)

// build type-checks Go source for a package named p and returns it in SSA form.
func build(t *testing.T, src string) *ssa.Package {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, parser.SkipObjectResolution)
	require.NoError(t, err)
	pkg, _, err := ssautil.BuildPackage(
		&types.Config{Importer: importer.Default()},
		fset, types.NewPackage("p", "p"), []*ast.File{f}, ssa.SanityCheckFunctions)
	require.NoError(t, err)
	return pkg
}

func translate(t *testing.T, pkg *ssa.Package, name string) *symex.Translation {
	t.Helper()
	fn := pkg.Func(name)
	require.NotNil(t, fn, "no function %s", name)
	tr, err := symex.Translate(fn)
	require.NoError(t, err)
	return tr
}

const absSrc = `package p

func Abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

func AbsNonNegative(x int) bool {
	return Abs(x) >= 0
}

func AbsNonNegativeFixed(x int) bool {
	return x == -9223372036854775808 || Abs(x) >= 0
}

func use(func(int) bool) {}

func WithClosure() {
	use(func(x int) bool { return Abs(x) >= 0 })
}
`

// TestAbsEndToEnd is the whole pipeline on real Go source: translate the
// property, ask the solver for an input that makes it false, and get the
// one counterexample.
func TestAbsEndToEnd(t *testing.T) {
	pkg := build(t, absSrc)

	tr := translate(t, pkg, "AbsNonNegative")
	require.Len(t, tr.Params, 1)
	model, found := solve.Check(term.Not(tr.Result))
	require.True(t, found)
	assert.Equal(t, int64(math.MinInt64), term.Signed(model["x"], 64))

	tr = translate(t, pkg, "AbsNonNegativeFixed")
	_, found = solve.Check(term.Not(tr.Result))
	assert.False(t, found, "the fixed property should be proved")
}

func TestClosureProperty(t *testing.T) {
	pkg := build(t, absSrc)
	closure := pkg.Func("WithClosure").AnonFuncs[0]

	tr, err := symex.Translate(closure)
	require.NoError(t, err)
	model, found := solve.Check(term.Not(tr.Result))
	require.True(t, found)
	assert.Equal(t, int64(math.MinInt64), term.Signed(model["x"], 64))
}

const shapesSrc = `package p

func Max(a, b int8) int8 {
	if a > b {
		return a
	}
	return b
}

func Sign(x int8) int8 {
	if x > 0 {
		return 1
	} else if x < 0 {
		return -1
	}
	return 0
}

func InRange(x, lo int8) bool {
	return x >= lo && x <= lo+10 || x == 0
}

func UnsignedLess(a, b uint8) bool {
	return a < b
}

func Poly(a, b int8) int8 {
	c := a*a - 3*b
	if !(c != 7) {
		c = Max(c, b) + 1
	}
	return c
}
`

// TestMatchesGo translates small functions and checks the formulas, via
// term.Eval, against the same functions compiled by Go, for every pair of
// 8-bit inputs.
func TestMatchesGo(t *testing.T) {
	pkg := build(t, shapesSrc)
	cases := []struct {
		name string
		goFn func(a, b uint8) uint64 // the same function, compiled by Go
	}{
		{"Max", func(a, b uint8) uint64 { return u(max(int8(a), int8(b))) }},
		{"Sign", func(a, _ uint8) uint64 { return u(sign(int8(a))) }},
		{"InRange", func(a, b uint8) uint64 { return bit(inRange(int8(a), int8(b))) }},
		{"UnsignedLess", func(a, b uint8) uint64 { return bit(a < b) }},
		{"Poly", func(a, b uint8) uint64 { return u(poly(int8(a), int8(b))) }},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			tr := translate(t, pkg, c.name)
			for a := 0; a < 256; a++ {
				for b := 0; b < 256; b++ {
					env := term.Env{}
					for i, p := range tr.Params {
						env[p.Name()] = uint64([]int{a, b}[i])
					}
					got := term.Eval(tr.Result, env)
					if want := c.goFn(uint8(a), uint8(b)); got != want {
						t.Fatalf("%s(%d, %d): formula gives %d, Go gives %d", c.name, int8(a), int8(b), got, want)
					}
				}
			}
		})
	}
}

func sign(x int8) int8 {
	if x > 0 {
		return 1
	} else if x < 0 {
		return -1
	}
	return 0
}

func inRange(x, lo int8) bool { return x >= lo && x <= lo+10 || x == 0 }

func poly(a, b int8) int8 {
	c := a*a - 3*b
	if !(c != 7) {
		c = max(c, b) + 1
	}
	return c
}

func u(v int8) uint64 { return uint64(uint8(v)) }

func bit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

const unsupportedSrc = `package p

func Loop(n int) int {
	s := 0
	for i := 0; i < n; i++ {
		s += i
	}
	return s
}

func Div(a, b int) int {
	return a / b
}

func Fact(n int) int {
	if n <= 1 {
		return 1
	}
	return n * Fact(n-1)
}

func Str(s string) bool {
	return s == ""
}

func Two(x int) (int, int) {
	return x, x
}
`

// TestUnsupported checks that code outside the supported subset is
// reported with what and where, never translated wrongly.
func TestUnsupported(t *testing.T) {
	pkg := build(t, unsupportedSrc)
	cases := []struct {
		fn       string
		contains string
		line     int
	}{
		{"Loop", "loop", 5},
		{"Div", "operator /", 12},
		{"Fact", "recursive call to Fact", 15},
		{"Str", "type string", 22},
		{"Two", "exactly one value", 26},
	}
	for _, c := range cases {
		t.Run(c.fn, func(t *testing.T) {
			_, err := symex.Translate(pkg.Func(c.fn))
			var u *symex.UnsupportedError
			require.ErrorAs(t, err, &u)
			assert.Contains(t, u.What, c.contains)
			assert.Equal(t, c.line, u.Pos.Line, "reported at %v", u.Pos)
		})
	}
}
