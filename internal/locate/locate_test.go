package locate_test

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"runtime/debug"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/locate"
)

// at returns the line of testdata/calls/calls_test.go that ends with the
// comment marker, as the place a ForAll call was reported.
func at(t *testing.T, marker string) (file string, line int) {
	t.Helper()
	return in(t, "testdata/calls/calls_test.go", marker)
}

// in is at for another file.
func in(t *testing.T, path, marker string) (file string, line int) {
	t.Helper()
	file, err := filepath.Abs(path)
	require.NoError(t, err)
	src, err := os.ReadFile(file)
	require.NoError(t, err)
	for i, text := range strings.Split(string(src), "\n") {
		if strings.HasSuffix(text, "// "+marker) {
			return file, i + 1
		}
	}
	require.Fail(t, "no line marked "+marker)
	return "", 0
}

func TestFindsAFunctionLiteral(t *testing.T) {
	var f locate.Finder

	fn, err := f.Property(at(t, "literal"))

	require.NoError(t, err)
	assert.Equal(t, "TestLiteral$1", fn.Name())
}

func TestFindsANamedFunction(t *testing.T) {
	var f locate.Finder

	fn, err := f.Property(at(t, "named"))

	require.NoError(t, err)
	assert.Equal(t, "isSmall", fn.Name())
}

func TestFindsTheCallWhenALaterLineOfItIsReported(t *testing.T) {
	var f locate.Finder

	fn, err := f.Property(at(t, "spread"))

	require.NoError(t, err)
	assert.Equal(t, "TestSpread$1", fn.Name())
}

func TestFindsTheNearestOfSeveralCalls(t *testing.T) {
	var f locate.Finder

	fn, err := f.Property(at(t, "second"))

	require.NoError(t, err)
	assert.Equal(t, "TestTwo$2", fn.Name())
}

func TestPropertyThatCapturesVariablesIsFound(t *testing.T) {
	var f locate.Finder

	fn, err := f.Property(at(t, "captures"))

	require.NoError(t, err)
	assert.Len(t, fn.FreeVars, 1)
}

func TestPropertyHeldInAVariableIsUnsupported(t *testing.T) {
	var f locate.Finder

	_, err := f.Property(at(t, "variable"))

	assert.ErrorContains(t, err, "unsupported: property must be a function literal or a named function")
}

func TestPlaceWithNoCallIsAnError(t *testing.T) {
	var f locate.Finder
	file, _ := at(t, "literal")

	_, err := f.Property(file, 1)

	assert.EqualError(t, err, "locate: no call to prove.ForAll found at "+file+":1")
}

func TestSourceThatDoesNotCompileIsAnError(t *testing.T) {
	var f locate.Finder
	file, err := filepath.Abs("testdata/broken/broken_test.go")
	require.NoError(t, err)

	_, err = f.Property(file, 3)

	assert.ErrorContains(t, err, "locate: loading "+filepath.Dir(file)+": ")
}

func TestSourceWithNoFullPathIsAnError(t *testing.T) {
	var f locate.Finder

	_, err := f.Property("github.com/lordtatty/proofs/prove/call_test.go", 3)

	assert.EqualError(t, err, "locate: the test doesn't say where its source is, as when built with -trimpath")
}

func TestTwoCallsOnOneLineAreAnError(t *testing.T) {
	// given a line with two calls, where only the line is known
	var f locate.Finder
	file, line := at(t, "shared")

	_, err := f.Property(file, line)

	// then neither is picked, as the other might wrongly pass
	assert.EqualError(t, err, fmt.Sprintf("%s:%d: more than one call to prove.ForAll on this line; put each on its own line", file, line))
}

func TestLoadsTheCodeOfOtherPackagesInTheModule(t *testing.T) {
	// given a property calling two packages, where one imports the other and
	// has tests of its own that don't compile
	var f locate.Finder

	fn, err := f.Property(in(t, "testdata/shop/shop_test.go", "fair"))

	// then the code of both is there to follow
	require.NoError(t, err)
	var followed []string
	for _, b := range fn.Blocks {
		for _, instr := range b.Instrs {
			if call, ok := instr.(*ssa.Call); ok && len(call.Call.StaticCallee().Blocks) > 0 {
				followed = append(followed, call.Call.StaticCallee().Name())
			}
		}
	}
	assert.ElementsMatch(t, []string{"Fair", "Price"}, followed)
}

func TestFindsTheTestsOfOtherPackages(t *testing.T) {
	// given a package that imports one of its module and one that isn't
	listed := []*packages.Package{{ID: "shop", Dir: "testdata/shop", Imports: map[string]*packages.Package{
		"rules": {ID: "rules", Dir: "testdata/shop/rules"},
		"other": {ID: "other", Dir: "testdata/calls"},
	}}}
	isWanted := map[string]bool{"shop": true, "rules": true}

	files := locate.TestsOutside(listed, isWanted, map[string]bool{"shop": true})

	// then only the other package of its module has tests to leave out
	assert.Equal(t, []string{filepath.Join("testdata", "shop", "rules", "broken_test.go")}, files)
}

func TestLoadsAPackageWithoutItsTests(t *testing.T) {
	// given a package with a test that doesn't compile
	dir, err := filepath.Abs("testdata/shop/rules")
	require.NoError(t, err)
	cfg := &packages.Config{Mode: packages.NeedName | packages.NeedFiles, Dir: dir, Tests: true}

	loaded, err := locate.LoadWithoutTests(cfg, []string{"."}, []string{filepath.Join(dir, "broken_test.go")})

	// then only its code is loaded, and later loads aren't affected
	require.NoError(t, err)
	require.Len(t, loaded, 1)
	assert.Equal(t, []string{filepath.Join(dir, "rules.go")}, loaded[0].GoFiles)
	assert.Empty(t, cfg.BuildFlags)
}

func TestConfirmsOnlyTheFunctionThatIsRunning(t *testing.T) {
	var f locate.Finder
	fn, err := f.Property(at(t, "named"))
	require.NoError(t, err)

	assert.Error(t, locate.Confirm(fn, reflect.ValueOf(TestFindsANamedFunction)))
}

func TestLoadsTheFilesTheTestWasBuiltWith(t *testing.T) {
	assert.Equal(t, []string{"-race=true", "-tags=demo,slow"}, locate.FileFlags([]debug.BuildSetting{
		{Key: "-compiler", Value: "gc"},
		{Key: "-race", Value: "true"},
		{Key: "-tags", Value: "demo,slow"},
		{Key: "GOARCH", Value: "amd64"},
	}))
}
