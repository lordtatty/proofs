package symex_test

import (
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

var (
	datesSeed  = flag.Uint64("dates.seed", 1, "seed for the random sums with dates")
	datesCount = flag.Int("dates.count", dateKinds, "how many random sums with dates to try")
	datesSteps = flag.Int("dates.steps", 1, "the most steps that a random sum with dates has")
)

// dateSteps is the source of datesteps_test.go, for symex to translate what the
// test runs.
//
//go:embed datesteps_test.go
var dateSteps string

// interesting returns a time that is likely to be near where something changes.
func interesting(r *rand.Rand) time.Time {
	year := []int{r.IntN(400) + 1800, r.IntN(60) + 1990, 100 * r.IntN(40), r.IntN(20000) - 9999}[r.IntN(4)]
	month, day := time.Month(1+r.IntN(12)), 1+r.IntN(31)
	if r.IntN(2) == 0 {
		month, day = time.February, 27+r.IntN(4)
	}
	t := time.Date(year, month, day, r.IntN(24), r.IntN(60), r.IntN(60), r.IntN(1e9), time.UTC)
	switch r.IntN(6) {
	case 0:
		return t.Truncate(24 * time.Hour)
	case 1:
		return t.Truncate(24 * time.Hour).Add(-1)
	case 2:
		now := time.Now()
		return now.Add(t.Sub(now)) // so it has a reading of the clock, if it isn't too far off
	}
	return t
}

func randomDateStep(r *rand.Rand) dateStep {
	return dateStep{
		kind: r.IntN(dateKinds), years: r.IntN(9) - 4, months: r.IntN(27) - 13, days: r.IntN(800) - 400,
		by: []time.Duration{time.Hour, 24 * time.Hour, -1, time.Duration(r.Int64N(1e15) - 5e14)}[r.IntN(4)],
	}
}

// datesPackage returns the package that dateSteps and more make up, along with the
// source of package time.
func datesPackage(t *testing.T, more string) *ssa.Package {
	t.Helper()
	return buildWithSource(t, strings.Replace(dateSteps, "package symex_test", "package p", 1)+more)
}

// buildWithSource is build, along with the source of all that src imports.
func buildWithSource(t *testing.T, src string) *ssa.Package {
	t.Helper()
	pkg := loadWithSource(t, src)
	pkg.Prog.Build()
	return pkg
}

// loadWithSource is buildWithSource, but leaves the packages that src imports to be built
// once they are needed, as in a proof.
func loadWithSource(t *testing.T, src string) *ssa.Package {
	t.Helper()
	dir := t.TempDir()
	require.NoError(t, os.WriteFile(filepath.Join(dir, "p.go"), []byte(src), 0o600))
	pkgs, err := packages.Load(&packages.Config{Mode: packages.LoadAllSyntax, Dir: dir}, "p.go")
	require.NoError(t, err)
	require.Zero(t, packages.PrintErrors(pkgs))
	_, made := ssautil.AllPackages(pkgs, ssa.InstantiateGenerics)
	made[0].Build()
	return made[0]
}

// TestSumsWithDatesEndWhereGoSays translates random steps from any time to another,
// and compares where they end for a few times with real Go.
func TestSumsWithDatesEndWhereGoSays(t *testing.T) {
	t.Parallel()
	type sum struct {
		steps  []dateStep
		isNear bool // to today
		starts []time.Time
	}
	var sums []sum
	var src strings.Builder
	for i := range *datesCount {
		r := rand.New(rand.NewPCG(*datesSeed, uint64(i)))
		s := sum{isNear: r.IntN(2) == 0}
		for range 1 + r.IntN(*datesSteps) {
			s.steps = append(s.steps, randomDateStep(r))
		}
		s.steps[0].kind = i % dateKinds
		for range 4 {
			s.starts = append(s.starts, interesting(r))
		}
		s.starts = append(s.starts, time.Unix(-1<<63, 0)) // the first there is
		sums = append(sums, s)
		steps := strings.ReplaceAll(fmt.Sprintf("%#v", s.steps), "symex_test.", "")
		fmt.Fprintf(&src, `
func Is%d(start time.Time, year, yearDay, day, hour, minute, second, nanosecond int, month time.Month, weekday time.Weekday, unix int64) bool {
	return end(start, %v, %s) == dateFacts{year, yearDay, day, hour, minute, second, nanosecond, month, weekday, unix}
}
`, i, s.isNear, steps)
	}
	var tried, compared atomic.Int64
	t.Cleanup(func() { // once they are all done
		t.Logf("compared %d of %d ends; the rest are past a limit, or took too long", compared.Load(), tried.Load())
		assert.Greater(t, compared.Load(), tried.Load()/2, "too few to say much")
	})
	pkg := datesPackage(t, src.String())
	for i, s := range sums {
		t.Run(fmt.Sprintf("%d: %v %+v", i, s.isNear, s.steps), func(t *testing.T) {
			t.Parallel()
			tried.Add(int64(len(s.starts)))
			tr, err := symex.Translate(pkg.Func(fmt.Sprintf("Is%d", i)), symex.Options{Deadline: time.Now().Add(time.Minute)})
			if errors.Is(err, solve.ErrOutOfTime) {
				t.Skip("it takes too long")
			}
			require.NoError(t, err)
			require.NotEmpty(t, tr.Meanings, "symex doesn't know this Go's package time; see calendarSource")
			for _, start := range s.starts {
				if endsAt(t, tr, start, end(start, s.isNear, s.steps)) {
					compared.Add(1)
				}
			}
		})
	}
}

// endsAt checks that tr, which is of one of the functions called Is, returns true
// for start and want. It works out the unknowns in the formulas one after another,
// and checks that each can only be one number. It reports false if start is past a
// limit, so that the formulas don't say.
func endsAt(t *testing.T, tr *symex.Translation, start time.Time, want dateFacts) bool {
	t.Helper()
	env := term.Env{}
	for _, v := range tr.Vars {
		env[v.Name()] = 0
	}
	at := reflect.ValueOf(start)
	env[tr.Params[0].Parts[0].Name] = at.FieldByName("wall").Uint()
	env[tr.Params[0].Parts[1].Name] = uint64(at.FieldByName("ext").Int())
	for i, v := range []int{
		want.year, want.yearDay, want.day, want.hour, want.minute, want.second, want.nanosecond, int(want.month), int(want.weekday), int(want.unix),
	} {
		env[tr.Params[i+1].Name] = uint64(v)
	}
	pastLimit := fires(tr.Limits)
	var known []*term.Term
	for _, v := range tr.Vars {
		if !slices.ContainsFunc(tr.Meanings, func(m symex.Meaning) bool { return slices.Contains(m.Of, v) }) {
			known = append(known, term.Eq(v, term.Const(v.Sort(), env[v.Name()])))
		}
	}
	for _, m := range tr.Meanings {
		is := append(slices.Clone(known), m.Range, m.Is)
		values, found, err := solve.Check(time.Now().Add(time.Minute), is...)
		require.NoError(t, err, "%v", start)
		require.True(t, found, "%v: no value of %v fits", start, m.Of)
		same := term.True()
		for _, v := range m.Of {
			env[v.Name()] = values[v.Name()]
			same = term.And(same, term.Eq(v, term.Const(v.Sort(), env[v.Name()])))
		}
		if start.Year() < 100_000 && term.Eval(pastLimit, env) == 0 { // or it may be past one on a path not taken
			_, found, err = solve.Check(time.Now().Add(time.Minute), append(is, term.Not(same))...)
			require.NoError(t, err, "%v", start)
			assert.False(t, found, "%v: more than one value of %v fits", start, m.Of)
		}
		known = append(known, same)
	}
	if term.Eval(pastLimit, env) == 1 {
		return false
	}
	assert.Zero(t, term.Eval(fires(tr.Panics), env), "%v panics", start)
	assert.Equal(t, uint64(1), term.Eval(tr.Result, env), "%v should give %+v", start, want)
	return true
}
