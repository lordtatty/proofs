package locate

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode"

	"golang.org/x/tools/go/packages"
)

// The proof is about the source on disk, so it only says something about the
// running test if that is what the test was built from. Go records some of
// what a build depends on in the program itself. The rest is worked out here.

// testBuild is what is known of how the running test was built.
type testBuild struct {
	info    *debug.BuildInfo
	goTest  []string  // the go command it runs under, if that can be told
	version string    // of Go
	at      time.Time // when it was built
}

func runningTest() (testBuild, error) {
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return testBuild{}, errors.New("locate: the test doesn't say how it was built")
	}
	path, err := os.Executable()
	if err != nil {
		return testBuild{}, fmt.Errorf("locate: finding the running test: %w", err)
	}
	file, err := os.Stat(path)
	if err != nil {
		return testBuild{}, fmt.Errorf("locate: finding the running test: %w", err)
	}
	return testBuild{info: info, goTest: goTestCommand(), version: runtime.Version(), at: file.ModTime()}, nil
}

// goTestCommand returns the go command that this program runs under, or nil
// if there is none or it can't be told, as on Windows.
func goTestCommand() []string {
	for pid := os.Getppid(); pid > 1; {
		args, parent, err := process(pid)
		if err != nil {
			return nil
		}
		if len(args) > 0 && filepath.Base(args[0]) == "go" {
			return args
		}
		pid = parent // go test -exec puts another program in between
	}
	return nil
}

// process returns the arguments of a running program, and which started it.
func process(pid int) (args []string, parent int, err error) {
	id := strconv.Itoa(pid)
	if cmdline, err := os.ReadFile("/proc/" + id + "/cmdline"); err == nil { //nolint:gosec // it is a number
		stat, err := os.ReadFile("/proc/" + id + "/stat") //nolint:gosec // it is a number
		if err != nil {
			return nil, 0, fmt.Errorf("locate: finding what runs the test: %w", err)
		}
		// It is the number, the name in brackets, the state, then the parent.
		_, err = fmt.Sscanf(string(stat[bytes.LastIndexByte(stat, ')')+1:]), " %1s %d", new(string), &parent)
		if err != nil {
			return nil, 0, fmt.Errorf("locate: finding what runs the test: %w", err)
		}
		return strings.Split(strings.TrimSuffix(string(cmdline), "\x00"), "\x00"), parent, nil
	}
	// There is no /proc on macOS.
	out, err := exec.CommandContext(context.Background(), "ps", "-ww", "-o", "ppid=,args=", "-p", id).Output() //nolint:gosec // it is a number
	if err != nil {
		return nil, 0, fmt.Errorf("locate: finding what runs the test: %w", err)
	}
	first, rest, _ := strings.Cut(strings.TrimSpace(string(out)), " ")
	if parent, err = strconv.Atoi(first); err != nil {
		return nil, 0, fmt.Errorf("locate: finding what runs the test: %w", err)
	}
	return strings.Fields(rest), parent, nil
}

// flagValues returns the values that args, those of a go command, give the
// flag called name.
func flagValues(args []string, name string) []string {
	var values []string
	for i, arg := range args {
		if arg == "-args" || arg == "--args" { // the rest is for the test itself
			break
		}
		if !strings.HasPrefix(arg, "-") {
			continue
		}
		flag, value, hasValue := strings.Cut(strings.TrimPrefix(strings.TrimPrefix(arg, "-"), "-"), "=")
		if flag != name {
			continue
		}
		if !hasValue && i+1 < len(args) {
			value = args[i+1]
		}
		values = append(values, value)
	}
	return values
}

// splitQuoted splits s at its spaces, except those in quotes, as the go
// command does with GOFLAGS.
func splitQuoted(s string) []string {
	var quote rune // the one that s is in, or 0
	var fields []string
	inField := false
	for _, c := range s {
		switch {
		case quote == 0 && unicode.IsSpace(c):
			inField = false
			continue
		case !inField:
			fields = append(fields, "")
			inField = true
		}
		switch {
		case c == quote:
			quote = 0
		case quote == 0 && (c == '\'' || c == '"'):
			quote = c
		default:
			fields[len(fields)-1] += string(c)
		}
	}
	return fields
}

// flags returns the flags of b that change which files are in it, such as
// -tags demo, so the source is loaded with the same ones.
func (b testBuild) flags() []string {
	flags := fileFlags(b.info.Settings)
	for _, mod := range flagValues(b.goTest, "mod") {
		flags = append(flags, "-mod="+mod)
	}
	return flags
}

func fileFlags(settings []debug.BuildSetting) []string {
	var flags []string
	for _, s := range settings {
		switch s.Key {
		case "-tags":
			if s.Value != "" {
				flags = append(flags, "-tags="+s.Value)
			}
		case "-race", "-msan", "-asan": // each has a build tag of its own
			flags = append(flags, s.Key+"="+s.Value)
		}
	}
	return flags
}

// environ returns the environment to load the source in, which has the same
// settings as b was built with, such as CGO_ENABLED, even if they have since
// changed.
func (b testBuild) environ() []string {
	env := append(os.Environ(), "GOEXPERIMENT=") // it is recorded only if set
	for _, s := range b.info.Settings {
		if strings.HasPrefix(s.Key, "GO") || s.Key == "CGO_ENABLED" {
			env = append(env, s.Key+"="+s.Value)
		}
	}
	return env
}

// goEnv is what the go command that loads the source says of itself.
type goEnv struct{ GOVERSION, GOFLAGS string }

func goEnvIn(dir string, environ []string) (goEnv, error) {
	cmd := exec.CommandContext(context.Background(), "go", "env", "-json", "GOVERSION", "GOFLAGS")
	cmd.Dir, cmd.Env = dir, environ
	out, err := cmd.Output()
	if err != nil {
		return goEnv{}, fmt.Errorf("locate: running go env in %s: %w", dir, err)
	}
	var env goEnv
	if err := json.Unmarshal(out, &env); err != nil {
		return goEnv{}, fmt.Errorf("locate: reading go env: %w", err)
	}
	return env, nil
}

// settingsDiffer returns an error if b was built with settings that make it
// differ from the source that a go command with env loads.
func (b testBuild) settingsDiffer(env goEnv) error {
	built, _, _ := strings.Cut(b.version, " X:") // any experiments come after it
	loads, _, _ := strings.Cut(env.GOVERSION, " X:")
	if built != loads {
		return fmt.Errorf("locate: the test is built with %s, but the go command is %s", built, loads)
	}
	args := slices.Concat(splitQuoted(env.GOFLAGS), b.goTest)
	for _, name := range []string{"overlay", "modfile", "toolexec"} {
		if len(flagValues(args, name)) > 0 {
			return fmt.Errorf("locate: the test is built with -%s, so maybe from other source than is in its files", name)
		}
	}
	// Go records only the last of these two, though all count.
	linker := flagValues(args, "ldflags")
	for _, flags := range linker[:max(len(linker)-1, 0)] { // symex reads the last
		if strings.Contains(flags, "-X") {
			return fmt.Errorf("locate: the test is built with -ldflags=%s, then another -ldflags; put them in one, so the variables set can be told", flags)
		}
	}
	all := flagValues(args, "gcflags")
	for _, s := range b.info.Settings {
		if s.Key == "-gcflags" {
			all = append(all, s.Value)
		}
	}
	for _, flags := range all {
		if flag, ok := changesMeaning(flags); ok {
			return fmt.Errorf("locate: the test is built with -gcflags=%s, which may change what its code means", flag)
		}
	}
	return nil
}

// harmless matches the compiler's flags that only change how fast code runs
// or what the compiler prints. Others may change what code does: -B leaves
// out the checks that an index is in range.
var harmless = regexp.MustCompile(`^--?(N|l|m|S|live|dwarf|dwarflocationlists|c|d=checkptr)(=.*)?$`)

// changesMeaning returns the first of the compiler's flags, given as a value
// of -gcflags, that isn't known to be harmless.
func changesMeaning(gcflags string) (string, bool) {
	for i, flag := range splitQuoted(gcflags) {
		if pattern, first, ok := strings.Cut(flag, "="); i == 0 && ok && !strings.HasPrefix(pattern, "-") {
			flag = first // it is for the packages that match the pattern
		}
		if flag != "" && !harmless.MatchString(flag) {
			return flag, true
		}
	}
	return "", false
}

// sourceDiffers returns an error if b wasn't built from the source in the
// files of listed, which are the packages in one directory, and of what they
// import.
func (b testBuild) sourceDiffers(listed []*packages.Package) error {
	if b.info.Path == "command-line-arguments.test" {
		for _, pkg := range listed {
			if i := slices.IndexFunc(pkg.IgnoredFiles, func(f string) bool { return filepath.Ext(f) == ".go" }); i >= 0 {
				return fmt.Errorf("locate: the test is built from files named on the command line, which may include %s; name its package instead",
					filepath.Base(pkg.IgnoredFiles[i]))
			}
		}
	}
	versions := map[string]*debug.Module{}
	for _, m := range b.info.Deps {
		versions[m.Path] = m
	}
	var err error
	packages.Visit(listed, func(pkg *packages.Package) bool {
		if err == nil && pkg.Module != nil { // the standard library goes with the version of Go
			err = b.packageDiffers(pkg, versions[pkg.Module.Path])
		}
		return err == nil
	}, nil)
	return err
}

// packageDiffers is sourceDiffers for one package, whose module was used as
// built, or is nil if b doesn't say.
func (b testBuild) packageDiffers(pkg *packages.Package, used *debug.Module) error {
	if m := pkg.Module; used != nil && !m.Main {
		if m.Replace != nil {
			m = m.Replace
		}
		if used.Replace != nil {
			used = used.Replace
		}
		isLocal := m.Version == "" // it is in a directory, which has no version
		if m.Path != used.Path || !isLocal && m.Version != used.Version {
			return fmt.Errorf("locate: the test is built with %s %s, but the source found is %s %s", used.Path, used.Version, m.Path, m.Version)
		}
	}
	for _, name := range pkg.GoFiles {
		if filepath.Ext(name) != ".go" {
			continue // the go command wrote it, to run the tests
		}
		file, err := os.Stat(name)
		if err != nil {
			return fmt.Errorf("locate: finding source: %w", err)
		}
		if file.ModTime().After(b.at) {
			return fmt.Errorf("locate: %s has changed since the test was built", name)
		}
	}
	return nil
}
