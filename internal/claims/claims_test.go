// Package claims tests whole proofs. It writes random tests, each with a claim
// about a property: that the number it works out is never some other one. It first
// runs the property in real Go on small inputs, to see which numbers it gives.
// Then it asks prove for a proof that it never gives one of those. A proof that
// passes is wrong.
//
// Unlike the recheck of a proof, this shares no code with the prover.
package claims_test

import (
	"bufio"
	"bytes"
	_ "embed"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

var (
	seed  = flag.Uint64("claims.seed", 1, "seed for the random tests")
	count = flag.Int("claims.count", 60, "how many random tests to write")
	keep  = flag.String("claims.keep", "", "an empty directory to leave the random tests in")
)

// What the random tests use, what runs them and what proves them.
var (
	//go:embed testdata/common_test.go.txt
	common string
	//go:embed testdata/run_test.go.txt
	runner string
	//go:embed testdata/prove_test.go.txt
	prover string
)

// run is what a property gives when its test gets to it once. The random tests
// write it.
type run struct {
	Test     string
	Gave     map[int]int
	Panicked int
	Shown    []string
}

// claim is a test that a property never gives the number never.
type claim struct {
	of    program
	name  string // of the test
	never int
}

func TestNoFalseClaimIsProved(t *testing.T) {
	t.Parallel()
	var programs []program
	for i := range *count {
		programs = append(programs, newProgram(*seed, i))
	}
	dir := newModule(t)
	runs := ranIn(t, dir, programs, "")

	var claims []claim
	for _, p := range programs {
		claims = append(claims, claimsAbout(p, runs)...)
	}
	verdicts := provedIn(t, dir, claims)

	proved, disproved, unsure, unknown := 0, 0, 0, map[string]int{}
	for _, c := range claims {
		name := fmt.Sprintf("TestClaim%d", c.of.id)
		for test, all := range verdicts {
			suffix, ok := strings.CutPrefix(test, c.name)
			if !ok || suffix != "" && suffix[0] != '/' {
				continue
			}
			for i, v := range all {
				switch {
				case strings.HasPrefix(v, "proved"):
					proved++
				case strings.HasPrefix(v, "cannot prove"):
					unsure++
					unknown[places.ReplaceAllString(v, "")]++
				default:
					disproved++
				}
				did := runs[name+suffix]
				if i >= len(did) || !strings.HasPrefix(v, "proved") && !strings.Contains(v, "internal error") {
					continue
				}
				try, gives := did[i].Gave[c.never]
				if did[i].Panicked >= 0 {
					try, gives = did[i].Panicked, true
				}
				isInternal := strings.Contains(v, "internal error")
				if isInternal || gives && confirmed(t, dir, c, name+suffix, i, try) {
					assert.Fail(t, "a false claim is proved", "%s, run %d: %s\nwith input %s, for -claims.seed %d and\n%s",
						test, i, v, shown(did[i], try), *seed, c.of.toProve(c.name, c.never))
				}
			}
		}
	}
	for why, n := range unknown {
		t.Logf("%d: %s", n, why)
	}
	t.Logf("%d claims proved, %d disproved, %d neither", proved, disproved, unsure)
}

func shown(r run, try int) string {
	if try < len(r.Shown) {
		return r.Shown[try]
	}
	return "unknown"
}

// claimsAbout returns claims that p never gives a number: the one it gave least,
// the one it gave first, and one that it didn't give.
func claimsAbout(p program, runs map[string][]run) []claim {
	times, first := map[int]int{}, map[int]int{}
	for test, all := range runs {
		if test != fmt.Sprintf("TestClaim%d", p.id) && !strings.HasPrefix(test, fmt.Sprintf("TestClaim%d/", p.id)) {
			continue
		}
		for _, r := range all {
			for n, try := range r.Gave {
				times[n]++
				first[n] = max(first[n], try)
			}
		}
	}
	var numbers []int
	for n := range times {
		numbers = append(numbers, n)
	}
	if len(numbers) == 0 {
		return []claim{{p, fmt.Sprintf("TestClaim%dNever0", p.id), 0}}
	}
	slices.SortFunc(numbers, func(a, b int) int {
		if times[a] != times[b] {
			return times[a] - times[b]
		}
		if first[a] != first[b] {
			return first[b] - first[a]
		}
		return a - b
	})
	never := numbers[0] + 1
	for times[never] > 0 {
		never++
	}
	var claims []claim
	for i, n := range slices.Compact([]int{numbers[0], numbers[len(numbers)-1], never}) {
		claims = append(claims, claim{p, fmt.Sprintf("TestClaim%dNever%d", p.id, i), n})
	}
	return claims
}

// newModule returns the directory of a new module, to put tests that use this one in.
func newModule(t *testing.T) string {
	t.Helper()
	root := moduleRoot(t)
	dir := *keep
	if dir == "" {
		dir = t.TempDir()
	}
	mod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	require.NoError(t, err)
	_, needs, _ := strings.Cut(string(mod), "\n")
	mod = []byte("module github.com/lordtatty/proofs/claims\n" + needs +
		"\nrequire github.com/lordtatty/proofs v0.0.0\n\nreplace github.com/lordtatty/proofs => " + root + "\n")
	require.NoError(t, os.WriteFile(filepath.Join(dir, "go.mod"), mod, 0o600))
	sum, err := os.ReadFile(filepath.Join(root, "go.sum"))
	require.NoError(t, err)
	require.NoError(t, os.WriteFile(filepath.Join(dir, "go.sum"), sum, 0o600))
	return dir
}

func moduleRoot(t *testing.T) string {
	t.Helper()
	out, err := exec.Command("go", "env", "GOMOD").Output()
	require.NoError(t, err)
	return filepath.Dir(strings.TrimSpace(string(out)))
}

const header = `package claims

import (
	"bytes"
	"errors"
	"fmt"
	"reflect"
	"slices"
	"sort"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/lordtatty/proofs/prove"
)

const proofTime = 3 * time.Second

var _ = []any{bytes.IndexByte, errors.New, fmt.Sprint, reflect.DeepEqual, slices.Sort[[]int], sort.Slice, strconv.Itoa, strings.ToLower, prove.Check}

`

// ranIn runs the programs in dir, and returns what each test's properties gave, in
// the order that it got to them. If only isn't empty, it is the one try to run.
func ranIn(t *testing.T, dir string, programs []program, only string) map[string][]run {
	t.Helper()
	src := header
	for _, p := range programs {
		src += p.toRun() + "\n"
	}
	sub := filepath.Join(dir, "ran")
	write(t, sub, runner, src)
	out := filepath.Join(t.TempDir(), "runs.json")
	cmd := exec.Command("go", "test", "-vet=off", "-count=1", "-gcflags=-e", "./ran")
	cmd.Dir, cmd.Env = dir, append(os.Environ(), "CLAIMS_OUT="+out, "CLAIMS_ONLY="+only)
	printed, _ := cmd.CombinedOutput() // the tests may well fail
	text, err := os.ReadFile(out)
	require.NoError(t, err, "%s", printed)
	var all []run
	require.NoError(t, json.Unmarshal(text, &all))
	byTest := map[string][]run{}
	for _, r := range all {
		byTest[r.Test] = append(byTest[r.Test], r)
	}
	return byTest
}

// write puts a package of tests in dir. main is the file with its TestMain.
func write(t *testing.T, dir, main, src string) {
	t.Helper()
	require.NoError(t, os.MkdirAll(dir, 0o700))
	require.NoError(t, os.WriteFile(filepath.Join(dir, "common_test.go"), []byte(common), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(dir, "main_test.go"), []byte(main), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(dir, "claims_test.go"), []byte(src), 0o600))
}

// confirmed reports whether c's property gives what c says it never does, or
// panics, on just one try of the test's runth run. When it was tried on others
// before, those may have changed what it reads.
func confirmed(t *testing.T, dir string, c claim, test string, runth, try int) bool {
	t.Helper()
	did := ranIn(t, dir, []program{c.of}, fmt.Sprintf("%s/%d/%d", test, runth, try))[test]
	if runth >= len(did) {
		return false
	}
	_, gives := did[runth].Gave[c.never]
	return gives || did[runth].Panicked >= 0
}

// places is what says where in the random tests something is.
var places = regexp.MustCompile(`\(?(at )?[^ ]*\.go:\d+(:\d+)?[:)]? ?|\d+`)

// verdictLine is how go test shows what prove says about a claim.
var verdictLine = regexp.MustCompile(`^ *claims_test\.go:\d+: ((?:proved|cannot prove|fails|panics|counterexample|the property|prove).*)`)

// crash is how go test shows that a test ended the whole run.
var crash = regexp.MustCompile(`"Output":"(panic: |fatal error: |runtime: ).*`)

// provedIn proves the claims in dir, and returns the verdicts of each test, in order.
func provedIn(t *testing.T, dir string, claims []claim) map[string][]string {
	t.Helper()
	src := header
	for _, c := range claims {
		src += strings.Replace(c.of.toProve(c.name, c.never), "{\n", "{\n\tt.Parallel()\n", 1) + "\n"
	}
	write(t, filepath.Join(dir, "proved"), prover, src)
	var stdout, stderr bytes.Buffer
	cmd := exec.Command("go", "test", "-vet=off", "-count=1", "-json", "-timeout=30m", "./proved")
	cmd.Dir, cmd.Stdout, cmd.Stderr = dir, &stdout, &stderr
	err := cmd.Run() // most of the tests should fail
	verdicts, printed := map[string][]string{}, stdout.String()
	lines := bufio.NewScanner(&stdout)
	lines.Buffer(nil, 1<<20)
	for lines.Scan() {
		var event struct{ Test, Output string }
		require.NoError(t, json.Unmarshal(lines.Bytes(), &event))
		if found := verdictLine.FindStringSubmatch(event.Output); found != nil {
			verdicts[event.Test] = append(verdicts[event.Test], found[1])
		}
	}
	require.NotEmpty(t, verdicts, "%v\n%s\n%s", err, &stderr, printed)
	require.NotRegexp(t, crash, printed, "the tests didn't all run")
	return verdicts
}
