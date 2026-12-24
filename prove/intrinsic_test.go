package prove_test

import (
	"crypto/subtle"
	"go/ast"
	"go/parser"
	"go/token"
	"hash/maphash"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

var seed = maphash.MakeSeed()

func comparesInConstantTime(a, b int32, x, y uint8) bool {
	return (subtle.ConstantTimeEq(a, b) == 1) == (a == b) && subtle.ConstantTimeEq(a, b)&^1 == 0 &&
		(subtle.ConstantTimeByteEq(x, y) == 1) == (x == y) &&
		(subtle.ConstantTimeLessOrEq(int(x), int(y)) == 1) == (x <= y) &&
		subtle.ConstantTimeSelect(subtle.ConstantTimeByteEq(x, y), 3, 4) == map[bool]int{true: 3, false: 4}[x == y]
}

func comparesBytesInConstantTime(a, b []byte) bool {
	return (subtle.ConstantTimeCompare(a, b) == 1) == (string(a) == string(b))
}

func constantTimeEqPanics(a, b int32) bool {
	return panicked(func() { subtle.ConstantTimeEq(a, b) })
}

func panicked(f func()) (caught bool) {
	defer func() { caught = recover() != nil }()
	f()
	return false
}

// The compiler replaces functions that these call, whose source only panics.
func TestFunctionsThatTheCompilerReplaces(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, comparesInConstantTime)
	prove.ForAll(r, comparesBytesInConstantTime, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs", "proved for all inputs up to length 3"}, r.logs)
	prove.ForAll(r, constantTimeEqPanics)
	prove.ForAll(r, func(x int) bool {
		return panicked(func() { maphash.Comparable(seed, x) })
	})
	assert.Len(t, r.logs, 2)
	if assert.Len(t, r.errors, 2) {
		assert.Contains(t, r.errors[0], "counterexample: a = ")
		assert.Contains(t, r.errors[1], "cannot prove")
	}

	for _, x := range []uint8{0, 1, 7, 255} {
		for _, y := range []uint8{0, 1, 7, 255} {
			assert.True(t, comparesInConstantTime(int32(x)-7, int32(y)-7, x, y))
		}
	}
	for _, a := range texts {
		for _, b := range texts {
			assert.True(t, comparesBytesInConstantTime([]byte(a), []byte(b)), "%q and %q", a, b)
		}
	}
}

// A proof reads the source of the standard library. This looks for functions
// whose source only panics to say that the compiler replaces them, which a new
// version of Go may add to.
func TestNoOtherFunctionIsOnlyAPlaceholderForTheCompiler(t *testing.T) {
	t.Parallel()
	out, err := exec.Command("go", "env", "GOROOT").Output()
	require.NoError(t, err)
	root := filepath.Join(strings.TrimSpace(string(out)), "src")
	var found []string
	require.NoError(t, filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		switch {
		case err != nil:
			return err
		case d.IsDir() && (d.Name() == "cmd" || d.Name() == "testdata"):
			return fs.SkipDir
		case strings.HasSuffix(path, ".go") && !strings.HasSuffix(path, "_test.go"):
			found = append(found, placeholders(t, path)...)
		}
		return nil
	}))
	assert.Equal(t, []string{"boolToUint8", "EscapeNonString"}, found)
}

var saysIntrinsic = regexp.MustCompile(`panic\("[^"]*(?i:intrinsi)`)

// placeholders returns the functions in the file at path that do nothing but
// panic, saying that the compiler replaces them.
func placeholders(t *testing.T, path string) []string {
	t.Helper()
	src, err := os.ReadFile(path)
	require.NoError(t, err)
	if !saysIntrinsic.Match(src) {
		return nil
	}
	files := token.NewFileSet()
	file, err := parser.ParseFile(files, path, src, 0)
	require.NoError(t, err)
	var found []string
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if ok && fn.Body != nil && len(fn.Body.List) == 1 && saysIntrinsic.Match(src[files.Position(fn.Body.Pos()).Offset:files.Position(fn.Body.End()).Offset]) {
			found = append(found, fn.Name.Name)
		}
	}
	return found
}
