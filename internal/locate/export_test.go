package locate

import (
	"runtime/debug"
	"time"

	"golang.org/x/tools/go/packages"
)

// FileFlags is fileFlags, for tests.
var FileFlags = fileFlags

// FlagValues is flagValues, for tests.
var FlagValues = flagValues

// SplitQuoted is splitQuoted, for tests.
var SplitQuoted = splitQuoted

// TestsOutside is testsOutside, for tests.
var TestsOutside = testsOutside

// LoadWithoutTests is loadWithoutTests, for tests.
var LoadWithoutTests = loadWithoutTests

// GoEnv is goEnv, for tests.
type GoEnv = goEnv

// Build is a testBuild, for tests.
type Build struct {
	Info    debug.BuildInfo
	GoTest  []string
	Version string
	At      time.Time
}

func (b Build) build() testBuild { return testBuild{&b.Info, b.GoTest, b.Version, b.At} }

// Flags is testBuild.flags.
func (b Build) Flags() []string { return b.build().flags() }

// Environ is testBuild.environ.
func (b Build) Environ() []string { return b.build().environ() }

// SettingsDiffer is testBuild.settingsDiffer.
func (b Build) SettingsDiffer(env GoEnv) error { return b.build().settingsDiffer(env) }

// SourceDiffers is testBuild.sourceDiffers.
func (b Build) SourceDiffers(listed ...*packages.Package) error {
	return b.build().sourceDiffers(listed)
}
