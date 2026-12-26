package symex_test

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"math"
	"os"
	"os/exec"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// build type-checks Go source for a package named p and returns it in SSA form.
func build(t *testing.T, src string) *ssa.Package {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, parser.SkipObjectResolution)
	require.NoError(t, err)
	pkg, _, err := ssautil.BuildPackage(
		&types.Config{Importer: imports(t, fset, src)},
		fset, types.NewPackage("p", "p"), []*ast.File{f}, ssa.SanityCheckFunctions|ssa.InstantiateGenerics)
	require.NoError(t, err)
	return pkg
}

// imports returns what finds the packages that src imports.
func imports(t *testing.T, fset *token.FileSet, src string) types.Importer {
	t.Helper()
	if !strings.Contains(src, `"golang.org/x/`) {
		return importer.Default() // which only knows the standard library
	}
	files, err := exported()
	require.NoError(t, err)
	return importer.ForCompiler(fset, "gc", func(path string) (io.ReadCloser, error) {
		return os.Open(files[path])
	})
}

// exported finds the compiled types of errgroup and all that it imports.
var exported = sync.OnceValues(func() (map[string]string, error) {
	out, err := exec.Command("go", "list", "-export", "-deps", "-f", "{{.ImportPath}} {{.Export}}", "golang.org/x/sync/errgroup", "errors").Output()
	files := map[string]string{}
	for line := range strings.Lines(string(out)) {
		path, file, _ := strings.Cut(strings.TrimSpace(line), " ")
		files[path] = file
	}
	return files, err //nolint:wrapcheck // the test only prints it
})

func translate(t *testing.T, pkg *ssa.Package, name string) *symex.Translation {
	t.Helper()
	fn := pkg.Func(name)
	require.NotNil(t, fn, "no function %s", name)
	tr, err := symex.Translate(fn, symex.Options{})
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
	assert.Equal(t, []symex.Input{{Name: "x", Var: term.Var("x", term.BV(64))}}, tr.Params)
	model, found, err := solve.Check(time.Time{}, term.Not(tr.Result))
	require.NoError(t, err)
	require.True(t, found)
	assert.Equal(t, int64(math.MinInt64), term.Signed(model["x"], 64))

	tr = translate(t, pkg, "AbsNonNegativeFixed")
	_, found, err = solve.Check(time.Time{}, term.Not(tr.Result))
	require.NoError(t, err)
	assert.False(t, found, "the fixed property should be proved")
}

func TestClosureProperty(t *testing.T) {
	pkg := build(t, absSrc)
	closure := pkg.Func("WithClosure").AnonFuncs[0]

	tr, err := symex.Translate(closure, symex.Options{})
	require.NoError(t, err)
	model, found, err := solve.Check(time.Time{}, term.Not(tr.Result))
	require.NoError(t, err)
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

func Div(a, b int8) int8 {
	return a/b + a%b
}

func UDiv(a, b uint8) uint8 {
	return a/b ^ a%(b|1)
}

func Bits(a, b uint8) uint8 {
	return (a &^ b) | (a^b)<<1>>2
}

func Shifts(a, b int8) int8 {
	return a<<b | a>>(b&3)
}

func Conv(a int8, b uint8) int8 {
	return int8(int16(a) * int16(b) >> 4)
}

func SumTo(a, b int8) int8 {
	s := int8(0)
	for i := int8(0); i < a && i < 10; i++ {
		s += b
		if s > 100 {
			break
		}
	}
	return s
}

func Nested(a, b int8) int8 {
	n := 0
	for i := int8(0); i < a%4; i++ {
		for j := int8(0); j < b%4; j++ {
			n += int(i) + int(j)
		}
	}
	return int8(n)
}

func Check(a, b int8) int8 {
	if a == 42 && b == -1 {
		panic("the answer")
	}
	return a
}
`

// structsSrc is appended to shapesSrc.
const structsSrc = `
type point struct{ x, y int8 }

type line struct {
	from, to point
	next     *line
}

func (p *point) add(d int8) { p.x += d; p.y -= d }

func (l line) width() int8 { return l.to.x - l.from.x }

func StructCopy(a, b int8) int8 {
	l := line{from: point{a, b}, to: point{y: a}}
	copied := l
	copied.from.add(b)
	l.to = copied.from
	copied.from.x = 1
	return l.width() ^ copied.from.x + l.to.y
}

func LinkedList(a, b int8) int8 {
	var head *line
	for i := int8(0); i < a%5; i++ {
		head = &line{from: point{x: i * b}, next: head}
	}
	sum := int8(0)
	for l := head; l != nil; l = l.next {
		sum = sum*3 + l.from.x
	}
	return sum + head.from.x
}

func Aliases(a, b int8) int8 {
	p, q := point{a, b}, point{b, a}
	r := &p
	if a > b {
		r = &q
	}
	f := &r.x
	if b == 3 {
		f = &p.y
	}
	*f += 7
	if p == q || *r == p {
		return p.x - q.y
	}
	return *f + q.x
}
`

// slicesSrc is appended to shapesSrc.
const slicesSrc = `
func Window(a, b int8) int8 {
	s := []int8{5, 6, 7, 8, 9}
	w := s[a:b]
	total := int8(len(w)*10 + cap(w))
	for i, v := range w {
		total += v * int8(i+1)
	}
	if len(w) > 1 {
		w[1] = 100
	}
	return total ^ s[2]
}

func WindowOfWindow(a, b int8) int8 {
	array := [6]int8{1, 2, 3, 4, 5, 6}
	s := array[1:3]
	w := s[a : b : b+1]
	w[0]++
	return array[1] + 3*array[2] + 5*array[3] + int8(cap(w))
}

func Made(a, b int8) int8 {
	s := make([]int8, a%8, 7)
	var none []int8
	if b > 0 {
		s = none
	}
	if s == nil {
		return int8(len(s) + len(none[0:0]))
	}
	s[b&3] = b
	return s[0] + 2*s[len(s)-1]
}

func Grid(a, b int8) int8 {
	rows := [][]int8{{1, 2}, {3}, nil}
	rows[1], rows[2] = rows[2], rows[1]
	return rows[a][b]
}
`

// TestMatchesGo translates small functions and checks the formulas, via
// term.Eval, against the same functions compiled by Go, for every pair of
// 8-bit inputs.
func TestMatchesGo(t *testing.T) {
	t.Parallel()
	pkg := build(t, shapesSrc+structsSrc+slicesSrc)
	cases := []struct {
		name string
		goFn func(a, b uint8) uint64 // the same function, compiled by Go
	}{
		{"Max", func(a, b uint8) uint64 { return u(max(int8(a), int8(b))) }},
		{"Sign", func(a, _ uint8) uint64 { return u(sign(int8(a))) }},
		{"InRange", func(a, b uint8) uint64 { return bit(inRange(int8(a), int8(b))) }},
		{"UnsignedLess", func(a, b uint8) uint64 { return bit(a < b) }},
		{"Poly", func(a, b uint8) uint64 { return u(poly(int8(a), int8(b))) }},
		{"Div", func(a, b uint8) uint64 { return u(int8(a)/int8(b) + int8(a)%int8(b)) }},
		{"UDiv", func(a, b uint8) uint64 { return uint64(a/b ^ a%(b|1)) }},
		{"Bits", func(a, b uint8) uint64 { return uint64((a &^ b) | (a^b)<<1>>2) }},
		{"Shifts", func(a, b uint8) uint64 { x, y := int8(a), int8(b); return u(x<<y | x>>(y&3)) }},
		{"Conv", func(a, b uint8) uint64 { return u(int8(int16(int8(a)) * int16(b) >> 4)) }},
		{"SumTo", func(a, b uint8) uint64 { return u(sumTo(int8(a), int8(b))) }},
		{"Nested", func(a, b uint8) uint64 { return u(nested(int8(a), int8(b))) }},
		{"StructCopy", func(a, b uint8) uint64 { return u(structCopy(int8(a), int8(b))) }},
		{"LinkedList", func(a, b uint8) uint64 { return u(linkedList(int8(a), int8(b))) }},
		{"Aliases", func(a, b uint8) uint64 { return u(aliases(int8(a), int8(b))) }},
		{"Window", func(a, b uint8) uint64 { return u(window(int8(a), int8(b))) }},
		{"WindowOfWindow", func(a, b uint8) uint64 { return u(windowOfWindow(int8(a), int8(b))) }},
		{"Made", func(a, b uint8) uint64 { return u(made(int8(a), int8(b))) }},
		{"Grid", func(a, b uint8) uint64 { return u(grid(int8(a), int8(b))) }},
		{"Check", func(a, b uint8) uint64 { return u(check(int8(a), int8(b))) }},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			tr := translate(t, pkg, c.name)
			step := 1
			if c.name == "Nested" || c.name == "LinkedList" {
				step = 7 // big unrolled formula: check a spread of inputs, not all
			}
			for a := 0; a < 256; a += step {
				for b := 0; b < 256; b += step {
					env := term.Env{}
					for i, p := range tr.Params {
						env[p.Var.Name()] = uint64([]int{a, b}[i])
					}
					want, panicked := run(c.goFn, uint8(a), uint8(b))
					if fires := anyFires(tr.Panics, env); fires != panicked {
						t.Fatalf("%s(%d, %d): formula says panics=%v, Go says %v", c.name, int8(a), int8(b), fires, panicked)
					}
					if panicked {
						continue
					}
					require.False(t, anyFires(tr.Limits, env), "%s(%d, %d) hit a loop limit", c.name, a, b)
					if got := term.Eval(tr.Result, env); got != want {
						t.Fatalf("%s(%d, %d): formula gives %d, Go gives %d", c.name, int8(a), int8(b), got, want)
					}
				}
			}
		})
	}
}

func run(f func(a, b uint8) uint64, a, b uint8) (result uint64, panicked bool) {
	defer func() { panicked = recover() != nil }()
	return f(a, b), false
}

func anyFires(sites []symex.Site, env term.Env) bool {
	either := term.False()
	for _, s := range sites {
		either = term.Or(either, s.When)
	}
	return term.Eval(either, env) == 1
}

func sumTo(a, b int8) int8 {
	s := int8(0)
	for i := int8(0); i < a && i < 10; i++ {
		s += b
		if s > 100 {
			break
		}
	}
	return s
}

func nested(a, b int8) int8 {
	n := 0
	for i := int8(0); i < a%4; i++ {
		for j := int8(0); j < b%4; j++ {
			n += int(i) + int(j)
		}
	}
	return int8(n)
}

func check(a, b int8) int8 {
	if a == 42 && b == -1 {
		panic("the answer")
	}
	return a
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

type point struct{ x, y int8 }

type line struct {
	from, to point
	next     *line
}

func (p *point) add(d int8) { p.x += d; p.y -= d }

func (l line) width() int8 { return l.to.x - l.from.x }

func structCopy(a, b int8) int8 {
	l := line{from: point{a, b}, to: point{y: a}}
	copied := l
	copied.from.add(b)
	l.to = copied.from
	copied.from.x = 1
	return l.width() ^ copied.from.x + l.to.y
}

func linkedList(a, b int8) int8 {
	var head *line
	for i := int8(0); i < a%5; i++ {
		head = &line{from: point{x: i * b}, next: head}
	}
	sum := int8(0)
	for l := head; l != nil; l = l.next {
		sum = sum*3 + l.from.x
	}
	return sum + head.from.x
}

func aliases(a, b int8) int8 {
	p, q := point{a, b}, point{b, a}
	r := &p
	if a > b {
		r = &q
	}
	f := &r.x
	if b == 3 {
		f = &p.y
	}
	*f += 7
	if p == q || *r == p {
		return p.x - q.y
	}
	return *f + q.x
}

func window(a, b int8) int8 {
	s := []int8{5, 6, 7, 8, 9}
	w := s[a:b]
	total := int8(len(w)*10 + cap(w))
	for i, v := range w {
		total += v * int8(i+1)
	}
	if len(w) > 1 {
		w[1] = 100
	}
	return total ^ s[2]
}

func windowOfWindow(a, b int8) int8 {
	array := [6]int8{1, 2, 3, 4, 5, 6}
	s := array[1:3]
	w := s[a : b : b+1]
	w[0]++
	return array[1] + 3*array[2] + 5*array[3] + int8(cap(w))
}

func made(a, b int8) int8 {
	s := make([]int8, a%8, 7)
	var none []int8
	if b > 0 {
		s = none
	}
	if s == nil {
		return int8(len(s) + len(none[0:0]))
	}
	s[b&3] = b
	return s[0] + 2*s[len(s)-1]
}

func grid(a, b int8) int8 {
	rows := [][]int8{{1, 2}, {3}, nil}
	rows[1], rows[2] = rows[2], rows[1]
	return rows[a][b]
}

func evens(a, b int8) int8 {
	var kept []int8
	for i := int8(0); i < 5; i++ {
		if (a+i*b)%2 == 0 {
			kept = append(kept, a+i)
		}
	}
	total := int8(len(kept))
	for _, v := range kept {
		total = total*3 + v
	}
	if kept == nil {
		return -1
	}
	return total
}

func without(a, b int8) int8 {
	s := []int8{1, 2, 3, 4, 5}
	s = append(s[:a], s[b:]...)
	total := int8(len(s))
	for _, v := range s {
		total = total*3 + v
	}
	return total
}

func overwrites(a, b int8) int8 {
	s := []int8{1, 2, 3, 4}
	short := append(s[:a%4], b)
	short[0]++
	return s[0] + 2*s[1] + 4*s[2] + 8*s[3] + short[len(short)-1]
}

func appendNothing(a, b int8) int8 {
	var none []int8
	if append(none, none...) != nil || append(none, []int8{}...) != nil {
		return 1
	}
	s := append([]int8{a}, none...)
	s[0] = b
	return int8(len(append(s, s...))) + append(s, s...)[1]
}

func appendToNil(a, b int8) int8 {
	var none, start []int8
	for i := int8(0); i < a%3; i++ {
		start = append(start, i)
	}
	start = append(start, none...)
	wasNil := start == nil
	one := append(start, b)
	two := append(start[:len(start):len(start)], 7)
	if one == nil || two == nil {
		return -1
	}
	if wasNil {
		return one[0]
	}
	return one[len(one)-1] + 3*two[len(two)-1] + int8(len(one))
}

func stack(a, b int8) int8 {
	var stack [][]int8
	stack = append(stack, []int8{a}, []int8{b, a})
	top := stack[len(stack)-1]
	stack = stack[:len(stack)-1]
	stack = append(stack, append(top, 7))
	return stack[1][2] + stack[0][0] - stack[1][0]
}

func copies(a, b int8) int8 {
	s := []int8{1, 2, 3, 4, 5}
	n := copy(s[a%6:], s[b%6:]) // may overlap, either way round
	total := int8(n)
	for _, v := range s {
		total = total*3 + v
	}
	return total + int8(copy(s, []int8(nil)))
}

func gridRow(a, b int8) int8 {
	grid := append([][2]int8(nil), [2]int8{a, b})
	s := append([]int8(nil), a)
	if b > 0 {
		s = grid[0][:1] // has room for exactly one more
	}
	s = append(s, 5)
	grid = append(grid, [2]int8{b, a})
	return grid[0][1] + 3*s[1] + grid[1][0]
}

func addTo(s []int8, x int8) []int8 { return append(s, x) }

func sharedWithCaller(a, b int8) int8 {
	s := []int8{a, b, 3}
	t := addTo(s[:1], 9)
	return s[1] + 3*t[1]
}

type box struct{ items []int8 }

func sharedThroughPointer(a, b int8) int8 {
	h := &box{items: []int8{a, b, 3}}
	t := append(h.items[:1], 9)
	return h.items[1] + 3*t[1]
}

func sharedRoundLoop(a, b int8) int8 {
	s := []int8{a, b, 3}
	first, total := s, int8(0)
	for i := int8(0); i < 3; i++ {
		total = total*3 + first[1]
		s = append(s[:1], i)
	}
	return total
}

func sharedElement(a, b int8) int8 {
	s := []int8{a, b, 3}
	second := &s[1]
	s = append(s[:1], 9)
	return *second + s[0]
}

const appendSrc = `package p

func addTo(s []int8, x int8) []int8 { return append(s, x) }

func SharedWithCaller(a, b int8) int8 {
	s := []int8{a, b, 3}
	t := addTo(s[:1], 9)
	return s[1] + 3*t[1]
}

type box struct{ items []int8 }

func SharedThroughPointer(a, b int8) int8 {
	h := &box{items: []int8{a, b, 3}}
	t := append(h.items[:1], 9)
	return h.items[1] + 3*t[1]
}

func SharedRoundLoop(a, b int8) int8 {
	s := []int8{a, b, 3}
	first, total := s, int8(0)
	for i := int8(0); i < 3; i++ {
		total = total*3 + first[1]
		s = append(s[:1], i)
	}
	return total
}

func SharedElement(a, b int8) int8 {
	s := []int8{a, b, 3}
	second := &s[1]
	s = append(s[:1], 9)
	return *second + s[0]
}

func GridRow(a, b int8) int8 {
	grid := append([][2]int8(nil), [2]int8{a, b})
	s := append([]int8(nil), a)
	if b > 0 {
		s = grid[0][:1] // has room for exactly one more
	}
	s = append(s, 5)
	grid = append(grid, [2]int8{b, a})
	return grid[0][1] + 3*s[1] + grid[1][0]
}

func Copies(a, b int8) int8 {
	s := []int8{1, 2, 3, 4, 5}
	n := copy(s[a%6:], s[b%6:]) // may overlap, either way round
	total := int8(n)
	for _, v := range s {
		total = total*3 + v
	}
	return total + int8(copy(s, []int8(nil)))
}

func Without(a, b int8) int8 {
	s := []int8{1, 2, 3, 4, 5}
	s = append(s[:a], s[b:]...)
	total := int8(len(s))
	for _, v := range s {
		total = total*3 + v
	}
	return total
}

func Overwrites(a, b int8) int8 {
	s := []int8{1, 2, 3, 4}
	short := append(s[:a%4], b)
	short[0]++
	return s[0] + 2*s[1] + 4*s[2] + 8*s[3] + short[len(short)-1]
}

func AppendNothing(a, b int8) int8 {
	var none []int8
	if append(none, none...) != nil || append(none, []int8{}...) != nil {
		return 1
	}
	s := append([]int8{a}, none...)
	s[0] = b
	return int8(len(append(s, s...))) + append(s, s...)[1]
}

func AppendToNil(a, b int8) int8 {
	var none, start []int8
	for i := int8(0); i < a%3; i++ {
		start = append(start, i)
	}
	start = append(start, none...)
	wasNil := start == nil
	one := append(start, b)
	two := append(start[:len(start):len(start)], 7)
	if one == nil || two == nil {
		return -1
	}
	if wasNil {
		return one[0]
	}
	return one[len(one)-1] + 3*two[len(two)-1] + int8(len(one))
}

func Stack(a, b int8) int8 {
	var stack [][]int8
	stack = append(stack, []int8{a}, []int8{b, a})
	top := stack[len(stack)-1]
	stack = stack[:len(stack)-1]
	stack = append(stack, append(top, 7))
	return stack[1][2] + stack[0][0] - stack[1][0]
}

func Evens(a, b int8) int8 {
	var kept []int8
	for i := int8(0); i < 5; i++ {
		if (a+i*b)%2 == 0 {
			kept = append(kept, a+i)
		}
	}
	total := int8(len(kept))
	for _, v := range kept {
		total = total*3 + v
	}
	if kept == nil {
		return -1
	}
	return total
}
`

// TestAppendMatchesGo checks code using append against compiled Go. Every
// result must be right both when append always finds spare capacity it
// can't rely on and when it never does.
func TestAppendMatchesGo(t *testing.T) {
	t.Parallel()
	pkg := build(t, appendSrc)
	cases := map[string]func(a, b int8) int8{
		"SharedWithCaller":     sharedWithCaller,
		"SharedThroughPointer": sharedThroughPointer,
		"SharedRoundLoop":      sharedRoundLoop,
		"SharedElement":        sharedElement,
		"GridRow":              gridRow,
		"Copies":               copies,
		"Evens":                evens,
		"Without":              without,
		"Overwrites":           overwrites,
		"AppendNothing":        appendNothing,
		"AppendToNil":          appendToNil,
		"Stack":                stack,
	}
	assertMatchesGo(t, pkg, cases)
}

// assertMatchesGo compares each named function in pkg with the same one
// compiled by Go, on a spread of inputs, with every unknown that isn't an
// input all false and then all true.
func assertMatchesGo(t *testing.T, pkg *ssa.Package, cases map[string]func(a, b int8) int8) {
	t.Helper()
	for name, goFn := range cases {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			tr := translate(t, pkg, name)
			for a := 0; a < 256; a += 7 {
				for b := 0; b < 256; b += 7 {
					want, panicked := run(func(a, b uint8) uint64 { return u(goFn(int8(a), int8(b))) }, uint8(a), uint8(b))
					for spare := range uint64(2) {
						env := term.Env{}
						for _, v := range tr.Vars {
							env[v.Name()] = spare
						}
						env["a"], env["b"] = uint64(a), uint64(b)
						require.False(t, anyFires(tr.Limits, env), "a = %d, b = %d hit a limit", int8(a), int8(b))
						require.Equal(t, panicked, anyFires(tr.Panics, env), "panics with a = %d, b = %d, spare = %d", int8(a), int8(b), spare)
						if !panicked {
							require.Equal(t, want, term.Eval(tr.Result, env), "a = %d, b = %d, spare = %d", int8(a), int8(b), spare)
						}
					}
				}
			}
		})
	}
}

func stringBytes(a, b int8) int8 {
	s := "hello"
	if a > 50 {
		s = "hi"
	} else if a < -50 {
		s = ""
	}
	return int8(s[b]) + int8(len(s))
}

func stringEquals(a, b int8) int8 {
	type named struct{ name string }
	s, u := named{"abc"}, named{"abd"}
	if a > 50 {
		s.name = "abd"
	} else if a < -50 {
		s.name = "ab"
	}
	if b > 0 {
		u.name = "ab"
	}
	n := int8(0)
	if s == u {
		n++
	}
	if s.name != "" && s.name != u.name {
		n += 2
	}
	return n
}

func stringJoin(a, b int8) int8 {
	s, u := "ab", "xyz"
	if a > 0 {
		s = ""
	}
	if a%2 == 0 {
		u = "q"
	}
	joined := s + u + "!"
	s += "zzz" // must leave joined alone
	return int8(joined[b%8]) + int8(len(joined)) + int8(len(s))
}

func stringOrder(a, b int8) int8 {
	words := [5]string{"", "a", "ab", "b", "a\xff"}
	x, y := words[(a%5+5)%5], words[(b%5+5)%5]
	n := int8(0)
	if x < y {
		n++
	}
	if x <= y {
		n += 2
	}
	if x > y {
		n += 4
	}
	if x >= y {
		n += 8
	}
	return n
}

func substring(a, b int8) int8 {
	s := "hello"[a%8:]
	s = s[:b%8] // can't reach past s, though "hello" goes on
	if s == "ell" {
		return 100
	}
	return int8(len(s))
}

func bytesToString(a, b int8) int8 {
	bytes := []byte{'a', 'b', 'c'}
	s := string(bytes[:a%4])
	bytes[0] = byte(b) // must leave s alone
	if s == "ab" {
		return 50
	}
	if string([]byte(nil)) != "" {
		return 51
	}
	return int8(len(s)) + int8(bytes[0])
}

func stringToBytes(a, b int8) int8 {
	s := "abc"[:a%4]
	bytes := []byte(s)
	if bytes == nil {
		return 99
	}
	bytes[0] = byte(b)
	return int8(bytes[0]) + int8(s[0]) + int8(len(bytes))
}

func appendString(a, b int8) int8 {
	bytes := append([]byte{'x'}, "hello"[:a%6]...)
	n := copy(bytes, "ab"[b&1:])
	if string(bytes) == "bhe" {
		return 100
	}
	return int8(n) + int8(bytes[len(bytes)-1])
}

func rangeInLoop(a, b int8) int8 {
	n := int8(0)
	for i := int8(0); i < 3; i++ {
		if i > 0 && (a>>i)&1 == 0 {
			continue
		}
		for _, r := range "ab"[b&1:] {
			n = n*3 + int8(r)
		}
	}
	return n
}

const stringSrc = `package p

func RangeInLoop(a, b int8) int8 {
	n := int8(0)
	for i := int8(0); i < 3; i++ {
		if i > 0 && (a>>i)&1 == 0 {
			continue
		}
		for _, r := range "ab"[b&1:] {
			n = n*3 + int8(r)
		}
	}
	return n
}

func AppendString(a, b int8) int8 {
	bytes := append([]byte{'x'}, "hello"[:a%6]...)
	n := copy(bytes, "ab"[b&1:])
	if string(bytes) == "bhe" {
		return 100
	}
	return int8(n) + int8(bytes[len(bytes)-1])
}

func StringToBytes(a, b int8) int8 {
	s := "abc"[:a%4]
	bytes := []byte(s)
	if bytes == nil {
		return 99
	}
	bytes[0] = byte(b)
	return int8(bytes[0]) + int8(s[0]) + int8(len(bytes))
}

func BytesToString(a, b int8) int8 {
	bytes := []byte{'a', 'b', 'c'}
	s := string(bytes[:a%4])
	bytes[0] = byte(b) // must leave s alone
	if s == "ab" {
		return 50
	}
	if string([]byte(nil)) != "" {
		return 51
	}
	return int8(len(s)) + int8(bytes[0])
}

func Substring(a, b int8) int8 {
	s := "hello"[a%8:]
	s = s[:b%8] // can't reach past s, though "hello" goes on
	if s == "ell" {
		return 100
	}
	return int8(len(s))
}

func StringOrder(a, b int8) int8 {
	words := [5]string{"", "a", "ab", "b", "a\xff"}
	x, y := words[(a%5+5)%5], words[(b%5+5)%5]
	n := int8(0)
	if x < y {
		n++
	}
	if x <= y {
		n += 2
	}
	if x > y {
		n += 4
	}
	if x >= y {
		n += 8
	}
	return n
}

func StringJoin(a, b int8) int8 {
	s, u := "ab", "xyz"
	if a > 0 {
		s = ""
	}
	if a%2 == 0 {
		u = "q"
	}
	joined := s + u + "!"
	s += "zzz" // must leave joined alone
	return int8(joined[b%8]) + int8(len(joined)) + int8(len(s))
}

func StringEquals(a, b int8) int8 {
	type named struct{ name string }
	s, u := named{"abc"}, named{"abd"}
	if a > 50 {
		s.name = "abd"
	} else if a < -50 {
		s.name = "ab"
	}
	if b > 0 {
		u.name = "ab"
	}
	n := int8(0)
	if s == u {
		n++
	}
	if s.name != "" && s.name != u.name {
		n += 2
	}
	return n
}

func StringBytes(a, b int8) int8 {
	s := "hello"
	if a > 50 {
		s = "hi"
	} else if a < -50 {
		s = ""
	}
	return int8(s[b]) + int8(len(s))
}
`

func TestStringsMatchGo(t *testing.T) {
	t.Parallel()
	pkg := build(t, stringSrc)
	stringCases := map[string]func(a, b int8) int8{
		"RangeInLoop":   rangeInLoop,
		"AppendString":  appendString,
		"StringToBytes": stringToBytes,
		"BytesToString": bytesToString,
		"Substring":     substring,
		"StringOrder":   stringOrder,
		"StringJoin":    stringJoin,
		"StringEquals":  stringEquals,
		"StringBytes":   stringBytes,
	}
	assertMatchesGo(t, pkg, stringCases)
}

const unsupportedSrc = `package p

import (
	"errors"
	"fmt"
	"math/bits"
	"slices"
	"strings"
)

func Complex(x complex128) bool {
	return x == 0
}


func Two(x int) (int, int) {
	return x, x
}

func Elsewhere(x uint) bool {
	return bits.OnesCount(x) <= 64
}


func Channels(x int) bool {
	c := make(chan int, 1)
	c <- x
	return true
}

func Goroutine(m map[int]int) bool {
	go delete(m, 1)
	return true
}

var limit = 10

func raiseLimit() { limit++ }

func Global(x int) bool {
	return x < limit
}

func double(x int) int { return 2 * x }

func apply(f func(int) int, x int) int { return f(x) }

func Sorted(xs []int) bool {
	slices.Sort(xs)
	return true
}

func NoSource(x int) bool

type failure struct{}

func (failure) Error() string { return "failed" }

func Uncomparable(xs []int) bool {
	var v any = xs
	return v == v
}

type counter struct{ n int }

func (c *counter) String() string { c.n++; return "" }

func SideEffect(x int) bool {
	c := &counter{x}
	_ = fmt.Errorf("%v", c)
	return c.n == x
}

type order struct{ Lines []*counter }

func SideEffectInside(x int) bool {
	return fmt.Errorf("%v", order{}) != nil
}

type lax struct{}

func (lax) Error() string { return "" }

func (lax) As(any) bool { return true }

func OwnAs(x int) bool {
	var f failure
	return errors.As(lax{}, &f)
}

func Reordered(x int) bool {
	return fmt.Errorf("%[1]w", failure{}) != nil
}

type report struct{ c *counter }

func (r report) String() string { return fmt.Sprint(r.c) }

func PrintsAnother(x int) bool {
	c := &counter{x}
	_ = fmt.Errorf("%v", report{c})
	return c.n == x
}

type boxed struct{ v any }

func PrintsAny(x int) bool {
	return fmt.Errorf("%v", boxed{&counter{x}}) != nil
}

var latest any

type last struct{}

func (*last) String() string { return fmt.Sprint(latest) }

func PrintsStored(x int) bool {
	return fmt.Errorf("%v", &last{}) != nil
}

type journal struct{ text strings.Builder }

func (j *journal) String() string {
	j.text.WriteString("printed")
	return ""
}

func KeepsLog(j2 int) bool {
	j := &journal{}
	return fmt.Errorf("%v", j) != nil
}

var errReset = errors.New("reset")

func reset() { errReset = nil }

func Reassigned(x int) bool {
	return errReset != nil
}

var errShown = errors.New("shown")

func shown() *error { return &errShown }

func hideShown() { *shown() = nil }

func AddressTaken(x int) bool {
	return errShown != nil
}

var errMethod = errors.New("method")

type resetter struct{}

func (*resetter) reset() { func() { errMethod = nil }() }

func InMethod(x int) bool {
	return errMethod != nil
}

var errInit = errors.New("init")

func init() { errInit = nil }

var kinds [4]uint8

func init() {
	kinds[1] = 7
	fill(&kinds[2])
}

func fill(at *uint8) { *at = 7 }

func KeepsElement(x int) bool {
	return kinds[1] == 7
}

var (
	sizes  [4]uint8
	counts [4]uint8
)

func init() {
	sizes[1] = 7
	counts[sizes[1]&3] = 1
}

func setCounts() { counts[0] = 2 }

func SetTogether(x int) bool {
	return sizes[1] == 7 // sizes
}

var (
	sums      [4]uint8
	resetSums func()
)

func init() {
	sums[1] = 7
	resetSums = func() { sums[1] = 0 }
}

func SetInsideInitLater(x int) bool {
	return sums[1] == 7 // sums
}

var weights [4]uint8

func init() { weights[1] = 7 }

func resetWeights() { weights[1] = 0 }

func SetInInitAndLater(x int) bool {
	return weights[1] == 7 // weights
}

var beforeInit = tableSet7()

func tableSet7() int { return table7[1] }

var table7 [4]int

func init() { table7[1] = 7 }

func ReadBeforeInit(x int) bool {
	return beforeInit == 0
}

func InInit(x int) bool {
	return errInit != nil
}

var errOuter = fmt.Errorf("outer: %w", errShown)

func NotPlain(x int) bool {
	return errOuter != nil
}

type ledger struct{ lines *map[string]*counter }

func PrintsMap(x int) bool {
	return fmt.Errorf("%v", ledger{}) != nil
}

var printed int

type loudLevel int

func (l loudLevel) String() string { printed++; return "" }

type loud struct{ at loudLevel }

func (e loud) Error() string { return fmt.Sprintf("at %v", e.at) }

func PrintsLoudField(x int) bool {
	return fmt.Errorf("%w", loud{}) != nil
}

type swaps struct{ cause any }

func (e swaps) Error() string {
	e.cause = latest
	return fmt.Sprint(e.cause)
}

func SwapsCause(x int) bool {
	return fmt.Errorf("%v", swaps{1}) != nil
}

type because struct{ cause any }

func (e because) Error() string { return fmt.Sprint(e.cause) }

func LoudCause(x int) bool {
	return fmt.Errorf("%v", because{&counter{x}}) != nil
}

func FormattedText(x int) bool {
	err := fmt.Errorf("%d", x)
	return err.Error() != ""
}

func AsksForUnwrap(x int) bool {
	err := fmt.Errorf("%d", x)
	_, ok := err.(interface{ Unwrap() error })
	return !ok
}

var newest replaced

type replaced struct{ cause any }

func (e replaced) Error() string {
	e = newest
	return fmt.Sprint(e.cause)
}

func SwapsItself(x int) bool {
	return fmt.Errorf("%v", replaced{1}) != nil
}

func UnhashableKey(x int) bool {
	var k any = []int{x}
	m := map[any]int{}
	return m[k] == 0
}


func three(yield func(int) bool) { _ = yield(1) && yield(2) && yield(3) }

func DeferInLoopBody(x int) bool {
	for x := range three {
		defer Two(int(x))
	}
	return true
}

func recoversInLoop() {
	for range three {
		recover() // in a loop body
	}
}

func RecoverInLoopBody(x int) bool {
	defer recoversInLoop()
	return true
}

func RuntimeErrorText(x int) (ok bool) {
	defer func() {
		if err, isError := recover().(error); isError {
			ok = err.Error() != "" // of a runtime error
		}
	}()
	return 10/x > 100
}

func RuntimeErrorsCompared(x int) (ok bool) {
	var before any
	defer func() { ok = recover() == before }()
	defer func() {
		before = recover()
		_ = 20 / x
	}()
	return 10/x > 100
}

var levels = []int{1, 2}

func setLevel() { levels[0] = 5 }

func ElementSet(x int) bool {
	return levels[0] == 1 // levels
}

var ages = map[string]int{"a": 1}

func setAge() { ages["a"]++ }

func EntrySet(x int) bool {
	return ages["a"] == 1 // ages
}

var stock = map[string]int{"a": 1}

func sellOut() { delete(stock, "a") }

func EntryDeleted(x int) bool {
	return len(stock) == 1 // stock
}

var scores = []int{1, 2}

func reset0(list []int) { list[0] = 0 }

func resetScores() { reset0(scores[1:]) }

func SetByHelper(x int) bool {
	return scores[1] == 2 // scores
}

var team = []int{1, 2}

func Team() []int { return team }

func changeTeam() { Team()[0] = 5 }

func HandedOut(x int) bool {
	return team[1] == 2 // team
}

var queue = []int{1, 2}

type holder struct{ list []int }

func (h *holder) keep() { h.list = queue }

func KeptElsewhere(x int) bool {
	return queue[1] == 2 // queue
}

var base = make([]int, 1, 4)

func longer() int { return len(append(base, 1)) }

func AppendedTo(x int) bool {
	return base[0] == 0 // base
}

var first2 = []int{1, 2}

var second2 = first2

func setSecond() { second2[0] = 9 }

func SharedWithAnother(x int) bool {
	return first2[0] == 1 // first2
}

type balance struct{ pence int }

func (b *balance) add() { b.pence++ }

var account = &balance{}

func deposit() { account.add() }

func SetThroughPointer(x int) bool {
	return account.pence == 0 // account
}

type addable interface{ add() }

var logger addable = &balance{}

func logs() { logger.add() }

func SetInMethodOfInterface(x int) bool {
	return logger != nil // logger
}

var rows = [][]int{{1}, {2}}

func clearRows() {
	for _, row := range rows {
		row[0] = 0
	}
}

func SetInLoop(x int) bool {
	return rows[0][0] == 1 // rows
}

var backup [2]int

func setEither(x int) {
	var own [2]int
	p := &own
	if x > 0 {
		p = &backup
	}
	p[0] = x
}

func SetByPhi(x int) bool {
	return backup[0] == 0 // backup
}

var calls int

func WritesItself(x int) bool {
	calls++ // calls
	return calls > 0
}

var odd = firstOf(map[int]int{1: 1, 2: 2})

func firstOf(m map[int]int) int {
	for k := range m {
		return k
	}
	return 0
}

func NotCertain(x int) bool { return odd == 1 }

var chosen = len(greetings) > 1 && greetings[1] == "b"

var greetings = [2]string{"a", "b"}

func Decided(x int) bool {
	return chosen // chosen
}

var next = counting()

func counting() func() int {
	n := 0
	return func() int { n++; return n }
}

func Counts(x int) bool { return next() == 1 }

type plan struct {
	days []int
	name string
}

var plans = []plan{{days: []int{1}}}

func editPlan() {
	p := plans[0]
	p.name = "copy"
	p.days[0] = 7
}

func SetThroughCopy(x int) bool {
	return plans[0].days[0] == 1 // plans
}

var trips = []plan{{days: []int{1}}}

func change(p *plan) { p.days[0] = 7 }

func editTrip() {
	p := trips[0]
	change(&p)
}

func SetThroughCopyByPointer(x int) bool {
	return trips[0].days[0] == 1 // trips
}

type earlier interface{ get() int }

type reader struct{}

func (reader) get() int { return late }

var early = earlier(reader{}).get()

var late = firstOf2(5)

func firstOf2(n int) int { return n }

func ReadBeforeSet(x int) bool {
	return early == 5
}

var total int

func addTo[T any](x T) { total++ }

func SetByGeneric(x int) bool {
	return total == 0 // total
}

var hidden int

var hide = func() { hidden++ }

func SetByInitializer(x int) bool {
	return hidden == 0 // hidden
}

var late2 [2]int

func setFirst(p *[2]int) { p[0]++ }

func deferredSet() {
	defer setFirst(&late2)
}

func SetByDeferred(x int) bool {
	return late2[0] == 0 // late2
}

var inner = 3

var Inner = &inner

func setInner() { *Inner = 4 }

func SetThroughExported(x int) bool {
	return inner == 3 // inner
}

var parcel = []int{1}

func send(c chan []int) { c <- parcel }

func SentAway(x int) bool {
	return parcel[0] == 1 // parcel
}

var shelf = []int{1}

func shelving() func() {
	s := shelf
	return func() { s[0] = 2 }
}

func InsideClosure(x int) bool {
	return shelf[0] == 1 // shelf
}

var baskets = map[string][]int{"a": {1}}

func editBasket() { baskets["a"][0] = 2 }

func NestedInMap(x int) bool {
	return baskets["a"][0] == 1 // baskets
}

var pins = []*plan{{name: "a"}}

func movePins() {
	all := append([]*plan{}, pins...)
	all[0].name = "b"
}

func AppendedElsewhere(x int) bool {
	return pins[0].name == "a" // pins
}

type reader2 struct{}

func (reader2) get() int { return late3 }

var early2 = earlier(reader2{}).get()

var between = len(greetings) > 1 && greetings[0] == "a"

var late3 = firstOf2(6)

func ReadMuchBeforeSet(x int) bool { return early2 == 6 }

var seats = []plan{{name: "a"}}

func seat(i int) (*plan, bool) { return &seats[i], true }

func renameSeat() {
	s, _ := seat(0)
	s.name = "b"
}

func ChangedByCaller(x int) bool {
	return seats[0].name == "a" // seats
}

var rooms = []plan{{name: "a"}}

func room(i int) *plan { return &rooms[i] }

func finder() func(int) *plan { return room }

func ReturnedByValue(x int) bool {
	return rooms[0].name == "a" // rooms
}

var tills = []plan{{name: "a"}}

func (reader) till() *plan { return &tills[0] }

func ReturnedByMethod(x int) bool {
	return tills[0].name == "a" // tills
}

// end of unsupported
`

// TestPanicWithNilIsUnsupportedWhenGoLetsItThrough can't run beside others, as
// the setting is for the whole program.
func TestPanicWithNilIsUnsupportedWhenGoLetsItThrough(t *testing.T) {
	const src = "package p; func F(x int) (caught bool) { defer func() { caught = recover() != nil }(); panic(nil) }"
	fn := build(t, src).Func("F")
	_, err := symex.Translate(fn, symex.Options{})
	require.NoError(t, err)

	t.Setenv("GODEBUG", "panicnil=1")
	_, err = symex.Translate(fn, symex.Options{})
	assert.ErrorContains(t, err, "unsupported: a panic that may hold nil, with the setting panicnil=1")
}

// TestUnsupported checks that code outside the supported subset is
// reported with what and where, never translated wrongly.
func TestUnsupported(t *testing.T) {
	pkg := build(t, unsupportedSrc)
	cases := []struct {
		fn   string
		what string
		at   string // the source text where it is reported
	}{
		{"Complex", "type complex128", "Complex(x complex128)"},
		{"Two", "function must return at most one value: Two", "Two(x int)"},
		{"Elsewhere", "calling math/bits.OnesCount, as its Go source isn't available", "bits.OnesCount(x)"},
		{"Channels", "channels", "make(chan int"},
		{"Goroutine", "go with the built-in function delete", "go delete(m, 1)"},
		{"Global", "package-level variable limit, which other code may change", "return x < limit"},
		{"Sorted", "calling slices.Sort, as its Go source isn't available", "slices.Sort(xs)"},
		{"NoSource", "calling NoSource, as its Go source isn't available", "NoSource(x int)"},
		{"Uncomparable", "comparing interfaces that may hold a []int, which panics", "v == v"},
		{"SideEffect", "fmt.Errorf with a *p.counter, whose String method may change something, panic or never return", "fmt.Errorf(\"%v\", c)"},
		{"SideEffectInside", "fmt.Errorf with a p.order, which may hold a *p.counter, whose String method may change something, panic or never return", "fmt.Errorf(\"%v\", order"},
		{"OwnAs", "errors.As with a p.lax, which has its own As method", "errors.As(lax{}"},
		{"Reordered", "fmt.Errorf with * or [ in its format", "%[1]w"},
		{"PrintsAnother", "fmt.Errorf with a p.report, whose String method may change something, panic or never return", "fmt.Errorf(\"%v\", report"},
		{"PrintsAny", "fmt.Errorf with a p.boxed, which may hold a *p.counter, whose String method may change something, panic or never return", "fmt.Errorf(\"%v\", boxed"},
		{"PrintsStored", "fmt.Errorf with a *p.last, whose String method may change something, panic or never return", "fmt.Errorf(\"%v\", &last"},
		{"KeepsLog", "fmt.Errorf with a *p.journal, whose String method may change something, panic or never return", "fmt.Errorf(\"%v\", j)"},
		{"Reassigned", "package-level variable errReset, which other code may change", "errReset != nil"},
		{"AddressTaken", "package-level variable errShown, which other code may change", "errShown != nil"},
		{"InMethod", "package-level variable errMethod, which other code may change", "errMethod != nil"},
		{"InInit", "package-level variable errInit, which other code may change", "errInit != nil"},
		{"KeepsElement", "package-level variable kinds, which other code may change", "kinds[1] == 7"},
		{"SetInInitAndLater", "package-level variable weights, which other code may change", "// weights"},
		{"SetInsideInitLater", "package-level variable sums, which other code may change", "// sums"},
		{"SetTogether", "package-level variable sizes, set along with counts, which other code may change", "// sizes"},
		{"ReadBeforeInit", "package-level variable beforeInit, whose first value reads table7 before it is set", "return table7[1]"},
		{"NotPlain", "package-level variable errShown, which other code may change", "errOuter = "},
		{"PrintsMap", "fmt.Errorf with a p.ledger, which may hold a *p.counter, whose String method may change something, panic or never return", "fmt.Errorf(\"%v\", ledger"},
		{"PrintsLoudField", "fmt.Errorf with a p.loud, whose Error method may change something, panic or never return", "fmt.Errorf(\"%w\", loud"},
		{"SwapsCause", "fmt.Errorf with a p.swaps, whose Error method may change something, panic or never return", "fmt.Errorf(\"%v\", swaps"},
		{"LoudCause", "fmt.Errorf with a p.because, which may hold a *p.counter, whose String method may change something, panic or never return", "fmt.Errorf(\"%v\", because"},
		{"FormattedText", "the text of an error from fmt.Errorf or errors.Join", "err.Error()"},
		{"AsksForUnwrap", "asking whether an error has an Unwrap method; use errors.Is or errors.As", "err.(interface{ Unwrap"},
		{"SwapsItself", "fmt.Errorf with a p.replaced, whose Error method may change something, panic or never return", "fmt.Errorf(\"%v\", replaced"},
		{"UnhashableKey", "maps with a key that may hold any type", "m[k]"},
		{"DeferInLoopBody", "defer inside a range over a function", "defer Two(int(x))"},
		{"RecoverInLoopBody", "recover inside a range over a function", "recover() // in a loop body"},
		{"RuntimeErrorText", "the text of a runtime error", "err.Error() != \"\" // of a runtime error"},
		{"RuntimeErrorsCompared", "comparing runtime errors", "recover() == before"},
		{"ElementSet", "package-level variable levels, which other code may change", "// levels"},
		{"EntrySet", "package-level variable ages, which other code may change", "// ages"},
		{"EntryDeleted", "package-level variable stock, which other code may change", "// stock"},
		{"SetByHelper", "package-level variable scores, which other code may change", "// scores"},
		{"HandedOut", "package-level variable team, which other code may change", "// team"},
		{"KeptElsewhere", "package-level variable queue, which other code may change", "// queue"},
		{"AppendedTo", "package-level variable base, which other code may change", "// base"},
		{"SharedWithAnother", "package-level variable first2, which other code may change", "// first2"},
		{"SetThroughPointer", "package-level variable account, which other code may change", "// account"},
		{"SetInMethodOfInterface", "package-level variable logger, which other code may change", "// logger"},
		{"SetInLoop", "package-level variable rows, which other code may change", "// rows"},
		{"SetByPhi", "package-level variable backup, which other code may change", "// backup"},
		{"WritesItself", "package-level variable calls, which other code may change", "// calls"},
		{"NotCertain", "package-level variable odd, whose first value isn't certain", "var odd = "},
		{"Decided", "package-level variable chosen, whose first value takes a decision to work out", "// chosen"},
		{"Counts", "package-level variable next, which holds a function with variables of its own", "var next = "},
		{"SetThroughCopy", "package-level variable plans, which other code may change", "// plans"},
		{"SetThroughCopyByPointer", "package-level variable trips, which other code may change", "// trips"},
		{"ReadBeforeSet", "package-level variable early, whose first value reads late before it is set", "return late }"},
		{"SetByGeneric", "package-level variable total, which other code may change", "// total"},
		{"SetByInitializer", "package-level variable hidden, which other code may change", "// hidden"},
		{"SetByDeferred", "package-level variable late2, which other code may change", "// late2"},
		{"SetThroughExported", "package-level variable inner, which other code may change", "// inner"},
		{"SentAway", "package-level variable parcel, which other code may change", "// parcel"},
		{"InsideClosure", "package-level variable shelf, which other code may change", "// shelf"},
		{"NestedInMap", "package-level variable baskets, which other code may change", "// baskets"},
		{"AppendedElsewhere", "package-level variable pins, which other code may change", "// pins"},
		{"ReadMuchBeforeSet", "package-level variable early2, whose first value reads late3 before it is set", "return late3 }"},
		{"ChangedByCaller", "package-level variable seats, which other code may change", "// seats"},
		{"ReturnedByValue", "package-level variable rooms, which other code may change", "// rooms"},
		{"ReturnedByMethod", "package-level variable tills, which other code may change", "// tills"},
		// more cases
	}
	for _, c := range cases {
		t.Run(c.fn, func(t *testing.T) {
			_, err := symex.Translate(pkg.Func(c.fn), symex.Options{})
			var u *symex.UnsupportedError
			require.ErrorAs(t, err, &u)
			assert.Equal(t, c.what, u.What)
			if assert.True(t, u.Pos.IsValid(), "no position") {
				assert.Contains(t, strings.Split(unsupportedSrc, "\n")[u.Pos.Line-1], c.at)
			}
		})
	}
}

const inputsSrc = `package p

type Order struct {
	Paid bool
	Tags []string
}

func Property(o Order, pair [2]int8) bool { return len(o.Tags) >= 0 }
`

func TestParametersAreDescribedByTheVariablesThatMakeThemUp(t *testing.T) {
	// given a property taking a struct with a slice of strings, and an array
	pkg := build(t, inputsSrc)

	// when at most 1 element of each slice and string is kept
	tr, err := symex.Translate(pkg.Func("Property"), symex.Options{MaxLength: 1})
	require.NoError(t, err)

	// then each part is described by its own variables
	assert.Equal(t, []symex.Input{
		{Name: "o", Parts: []symex.Input{
			{Name: "o.Paid", Var: term.Var("o.Paid", term.Bool)},
			{
				Name:  "o.Tags",
				Len:   term.Var("len(o.Tags)", term.BV(64)),
				IsNil: term.Var("o.Tags is nil", term.Bool),
				Parts: []symex.Input{{
					Name:  "o.Tags[0]",
					Len:   term.Var("len(o.Tags[0])", term.BV(64)),
					Parts: []symex.Input{{Name: "o.Tags[0][0]", Var: term.Var("o.Tags[0][0]", term.BV(8))}},
				}},
			},
		}},
		{Name: "pair", Parts: []symex.Input{
			{Name: "pair[0]", Var: term.Var("pair[0]", term.BV(8))},
			{Name: "pair[1]", Var: term.Var("pair[1]", term.BV(8))},
		}},
	}, tr.Params)
}

const loopSrc = `package p

func Sum(n int) int {
	s := 0
	for i := 1; i <= n; i++ {
		s += i
	}
	return s
}
`

// TestLoopLimits checks that inputs needing more iterations than were
// unrolled are reported, and that others are covered.
func TestLoopLimits(t *testing.T) {
	pkg := build(t, loopSrc)
	tr, err := symex.Translate(pkg.Func("Sum"), symex.Options{MaxIterations: 5})
	require.NoError(t, err)
	require.Len(t, tr.Limits, 1)
	assert.Equal(t, 5, tr.Limits[0].Pos.Line)
	assert.Contains(t, tr.Limits[0].Reason, "more than 5 times")

	for n := -3; n <= 10; n++ {
		env := term.Env{"n": uint64(n)}
		tooLong := term.Eval(tr.Limits[0].When, env) == 1
		assert.Equal(t, n > 4, tooLong, "n = %d", n)
		if !tooLong {
			assert.Equal(t, uint64(max(n, 0)*(max(n, 0)+1)/2), term.Eval(tr.Result, env), "n = %d", n)
		}
	}
}

func TestPanicSites(t *testing.T) {
	pkg := build(t, shapesSrc)
	tr := translate(t, pkg, "Check")
	require.Len(t, tr.Panics, 1)
	assert.Equal(t, "panic: the answer", tr.Panics[0].Reason)
	assert.Equal(t, 78, tr.Panics[0].Pos.Line)

	tr = translate(t, pkg, "Div")
	require.Len(t, tr.Panics, 2)
	assert.Equal(t, "integer divide by zero", tr.Panics[0].Reason)
}

const countedSrc = `package p

func Triple(x int) int {
	s := 0
	for i := 0; i < 3; i++ {
		s += x
	}
	return s
}
`

func TestLoopWithAKnownCountHasNoLimit(t *testing.T) {
	pkg := build(t, countedSrc)
	tr := translate(t, pkg, "Triple")
	assert.Empty(t, tr.Limits)
	assert.Equal(t, uint64(21), term.Eval(tr.Result, term.Env{"x": 7}))
}

const rangeSrc = `package p

func Runes(a, b byte, tail int) int {
	s := string([]byte{a, b}) + [4]string{"", "\x80", "\xbf\x80", "\x80\xc0z"}[tail]
	total := 0
	for i, r := range s {
		total = total*31 + int(r) + i
	}
	return total
}
`

func runes(a, b byte, tail int) int {
	s := string([]byte{a, b}) + [4]string{"", "\x80", "\xbf\x80", "\x80\xc0z"}[tail]
	total := 0
	for i, r := range s {
		total = total*31 + int(r) + i
	}
	return total
}

// TestRangeOverStringDecodesAsGoDoes covers valid UTF-8 of every length and
// text broken in every way: the second bytes are those either side of the
// limits in the encoding.
func TestRangeOverStringDecodesAsGoDoes(t *testing.T) {
	tr := translate(t, build(t, rangeSrc), "Runes")
	for a := range 256 {
		if a%32 != 0 && a%32 != 31 && a < 0xc0 {
			continue // first bytes below 0xc0 come in ranges of 32 alike
		}
		for _, b := range []byte{0, 'z', 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc2, 0xe1, 0xff} {
			for tail := range 4 {
				env := term.Env{"a": uint64(a), "b": uint64(b), "tail": uint64(tail)}
				require.Equal(t, uint64(runes(byte(a), b, tail)), term.Eval(tr.Result, env), "a = %#x, b = %#x, tail = %d", a, b, tail)
			}
		}
	}
}
