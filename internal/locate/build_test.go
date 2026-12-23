package locate_test

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/tools/go/packages"

	"github.com/lordtatty/proofs/internal/locate"
)

// TestProofOfOtherSourceThanTheTestIsBuiltFromFails runs a package's tests with
// a bug in it that only the build sees, as the file itself is right.
func TestProofOfOtherSourceThanTheTestIsBuiltFromFails(t *testing.T) {
	t.Parallel()
	good, err := filepath.Abs("../../examples/clamp/clamp.go")
	require.NoError(t, err)
	src, err := os.ReadFile(good)
	require.NoError(t, err)
	bugged := filepath.Join(t.TempDir(), "clamp.go")
	require.NoError(t, os.WriteFile(bugged, []byte(strings.ReplaceAll(string(src), "return a", "return a + 1")), 0o600))
	overlay, err := json.Marshal(map[string]map[string]string{"Replace": {good: bugged}})
	require.NoError(t, err)
	file := filepath.Join(t.TempDir(), "overlay.json")
	require.NoError(t, os.WriteFile(file, overlay, 0o600))

	for name, c := range map[string]struct {
		args []string
		env  string
	}{
		"flag":                    {args: []string{"-overlay", file}},
		"flag, run by another":    {args: []string{"-overlay", file, "-exec", "env A=b"}},
		"flag in the environment": {env: "GOFLAGS=-overlay=" + file},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if runtime.GOOS == "windows" && c.args != nil {
				t.Skip("there is no way to see the go command's flags")
			}
			run := exec.Command("go", append(append([]string{"test", "-count=1"}, c.args...), ".")...)
			run.Dir = filepath.Dir(good)
			run.Env = append(os.Environ(), c.env)
			out, err := run.CombinedOutput()
			require.Error(t, err)
			assert.Contains(t, string(out), "cannot prove: locate: the test is built with -overlay, so maybe from other source than is in its files")
		})
	}
}

func TestSettingsThatChangeWhatTheTestIsBuiltFrom(t *testing.T) {
	t.Parallel()
	same := locate.GoEnv{GOVERSION: "go1.26.3"}
	gcflags := func(value string) debug.BuildInfo {
		return debug.BuildInfo{Settings: []debug.BuildSetting{{Key: "-gcflags", Value: value}}}
	}
	for name, c := range map[string]struct {
		build locate.Build
		env   func(*locate.GoEnv)
		want  string // part of the error, or "" for none
	}{
		"none":                {build: locate.Build{GoTest: []string{"go", "test", "-v", "./..."}}},
		"started another way": {},
		"no optimisation":     {build: locate.Build{Info: gcflags("all=-N -l")}},
		"overlay":             {build: locate.Build{GoTest: []string{"go", "test", "-overlay=o.json"}}, want: "-overlay"},
		"overlay in GOFLAGS":  {env: func(e *locate.GoEnv) { e.GOFLAGS = "-v -overlay=o.json" }, want: "-overlay"},
		"overlay for the test itself": {
			build: locate.Build{GoTest: []string{"go", "test", ".", "-args", "-overlay=o.json"}},
		},
		"other go.mod":        {build: locate.Build{GoTest: []string{"go", "test", "-modfile", "x.mod"}}, want: "-modfile"},
		"older language":      {build: locate.Build{Info: gcflags("-lang=go1.21")}, want: "-gcflags=-lang=go1.21, which may change what its code means"},
		"shared loop vars":    {build: locate.Build{Info: gcflags("-d=loopvar=0")}, want: "-gcflags=-d=loopvar=0"},
		"another Go":          {env: func(e *locate.GoEnv) { e.GOVERSION = "go1.27.0" }, want: "built with go1.26.3, but the go command is go1.27.0"},
		"experiments":         {build: locate.Build{Version: "go1.26.3 X:nodwarf5"}},
		"toolexec":            {build: locate.Build{GoTest: []string{"go", "test", "-toolexec", "rewrite"}}, want: "-toolexec"},
		"harmless and quoted": {env: func(e *locate.GoEnv) { e.GOFLAGS = "'-gcflags=all=-N -l' -v" }},
		"no range checks":     {build: locate.Build{Info: gcflags("all=-l=4 -B")}, want: "-gcflags=-B"},
		"no range checks, but not in the last -gcflags": {
			build: locate.Build{GoTest: []string{"go", "test", "-gcflags=-B", "-gcflags=x=-N"}, Info: gcflags("x=-N")},
			want:  "-gcflags=-B",
		},
		"variables set in the last -ldflags": {
			env:   func(e *locate.GoEnv) { e.GOFLAGS = "-ldflags=-s" },
			build: locate.Build{GoTest: []string{"go", "test", "-ldflags", "-X a.b=c"}},
		},
		"variables set in another -ldflags": {
			env:   func(e *locate.GoEnv) { e.GOFLAGS = "'-ldflags=-X a.b=c'" },
			build: locate.Build{GoTest: []string{"go", "test", "-ldflags", "-s"}},
			want:  "-ldflags=-X a.b=c, then another",
		},
		"no range checks, in GOFLAGS": {
			env:  func(e *locate.GoEnv) { e.GOFLAGS = `-v "-gcflags=all=-N -B"` },
			want: "-gcflags=-B",
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			env := same
			if c.env != nil {
				c.env(&env)
			}
			if c.build.Version == "" {
				c.build.Version = "go1.26.3"
			}
			err := c.build.SettingsDiffer(env)
			if c.want == "" {
				assert.NoError(t, err)
			} else {
				assert.ErrorContains(t, err, c.want)
			}
		})
	}
}

func TestSourceThatTheTestIsNotBuiltFrom(t *testing.T) {
	t.Parallel()
	file := filepath.Join(t.TempDir(), "a.go")
	require.NoError(t, os.WriteFile(file, nil, 0o600))
	written, err := os.Stat(file)
	require.NoError(t, err)
	after, before := written.ModTime().Add(time.Second), written.ModTime().Add(-time.Second)

	deps := func(m debug.Module) debug.BuildInfo { return debug.BuildInfo{Deps: []*debug.Module{&m}} }
	named := debug.BuildInfo{Path: "command-line-arguments.test"}
	for name, c := range map[string]struct {
		build locate.Build
		pkg   packages.Package
		want  string // part of the error, or "" for none
	}{
		"same": {build: locate.Build{At: after}},
		"file changed since": {
			build: locate.Build{At: before},
			want:  "a.go has changed since the test was built",
		},
		"same module": {
			build: locate.Build{At: after, Info: deps(debug.Module{Path: "m", Version: "v1.0.0"})},
			pkg:   packages.Package{Module: &packages.Module{Path: "m", Version: "v1.0.0"}},
		},
		"another version of a module": {
			build: locate.Build{At: after, Info: deps(debug.Module{Path: "m", Version: "v1.0.0"})},
			pkg:   packages.Package{Module: &packages.Module{Path: "m", Version: "v1.0.1"}},
			want:  "the test is built with m v1.0.0, but the source found is m v1.0.1",
		},
		"same module in a directory": {
			build: locate.Build{At: after, Info: deps(debug.Module{Path: "m", Version: "v1.0.0", Replace: &debug.Module{Path: "../m", Version: "(devel)"}})},
			pkg:   packages.Package{Module: &packages.Module{Path: "m", Version: "v1.0.0", Replace: &packages.Module{Path: "../m"}}},
		},
		"module in another directory": {
			build: locate.Build{At: after, Info: deps(debug.Module{Path: "m", Version: "v1.0.0", Replace: &debug.Module{Path: "../m", Version: "(devel)"}})},
			pkg:   packages.Package{Module: &packages.Module{Path: "m", Version: "v1.0.0", Replace: &packages.Module{Path: "../n"}}},
			want:  "the source found is ../n",
		},
		"files named, and no others": {build: locate.Build{At: after, Info: named}},
		"files named, which may be ones that a build leaves out": {
			build: locate.Build{At: after, Info: named},
			pkg:   packages.Package{IgnoredFiles: []string{"/x/b.s", "/x/b_other.go"}},
			want:  "may include b_other.go; name its package instead",
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			c.pkg.GoFiles = []string{file}
			if c.pkg.Module == nil {
				c.pkg.Module = &packages.Module{Path: "main", Main: true}
			}
			err := c.build.SourceDiffers(&packages.Package{Imports: map[string]*packages.Package{"p": &c.pkg}, IgnoredFiles: c.pkg.IgnoredFiles})
			if c.want == "" {
				assert.NoError(t, err)
			} else {
				assert.ErrorContains(t, err, c.want)
			}
		})
	}
}

func TestLoadsModulesTheWayTheTestWasBuilt(t *testing.T) {
	t.Parallel()
	assert.Empty(t, locate.Build{GoTest: []string{"go", "test", "."}}.Flags())
	assert.Equal(t, []string{"-mod=mod"}, locate.Build{GoTest: []string{"go", "test", "--mod", "mod", "."}}.Flags())
	assert.Empty(t, locate.FlagValues([]string{"go", "test", "-model=x"}, "mod"))
}

func TestLoadsSourceWithTheSettingsTheTestWasBuiltWith(t *testing.T) {
	t.Parallel()
	info := debug.BuildInfo{Settings: []debug.BuildSetting{
		{Key: "-race", Value: "true"}, {Key: "CGO_ENABLED", Value: "0"}, {Key: "CGO_CFLAGS", Value: "-O"}, {Key: "GOAMD64", Value: "v3"},
	}}
	env := locate.Build{Info: info}.Environ()
	assert.Equal(t, []string{"GOEXPERIMENT=", "CGO_ENABLED=0", "GOAMD64=v3"}, env[len(env)-3:])
}

func TestSplitsFlagsAtSpacesOutsideQuotes(t *testing.T) {
	t.Parallel()
	assert.Equal(t, []string{"-a", "-b=c d", `-e=f "g`, ""}, locate.SplitQuoted(`  -a '-b=c d'  "-e=f "'"g' ''`))
	assert.Empty(t, locate.SplitQuoted(" "))
}
