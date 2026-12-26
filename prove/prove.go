// Package prove proves properties of Go code from ordinary tests.
//
// A property is a plain Go function that calls Check with what must be true:
//
//	func TestAbsNeverNegative(t *testing.T) {
//		prove.ForAll(t, func(x int) {
//			prove.Check(Abs(x) >= 0)
//		})
//	}
//
// ForAll does not try sample inputs. It reads the property's source code
// (and the code it calls), turns it into a logic formula that covers every
// possible input at once, and asks a built-in solver whether any input
// makes a Check fail. If none does, the property is proved and the test
// passes. If one does, the test fails and shows it:
//
//	abs_test.go:10: fails when x = -9223372036854775808
//	    abs_test.go:11: prove.Check(Abs(x) >= 0)
//	        Abs(x) is -9223372036854775808
//
// Integers behave exactly as they do in Go, overflow included, and int is
// assumed to be 64 bits.
//
// To limit which inputs a property covers, call Given at the top of it.
// It reads best with the validation your code already has:
//
//	func TestTotalIsPositiveForValidOrders(t *testing.T) {
//		prove.ForAll(t, func(qty, unitPrice int) {
//			prove.Given(pricing.ValidQty(qty))
//			prove.Given(pricing.ValidPrice(unitPrice))
//
//			prove.Check(pricing.Total(qty, unitPrice) > 0)
//		})
//	}
//
// ForAll reads through ValidQty and ValidPrice like any other code, so if
// someone loosens them later, the proof is checked again against the new
// rules. A Check inside an if covers only the inputs that get to it, which
// often reads better for a rule about one outcome.
//
// A property may return a bool instead of calling Check, which suits a rule
// that is a single expression.
//
// To prove that a rewritten function still does what the old one did, use Same.
//
// Only part of Go can be proved so far: integers, floats, bools, strings,
// structs, arrays, slices, maps, pointers and interfaces, and functions built
// from these, in any package. Goroutines work if the code waits for them with a
// sync.WaitGroup or an errgroup.Group, and so do mocks made with testify.
// Anything else (channels, most of package sync, ...) fails the test with "cannot
// prove" and the reason, rather than passing without a proof.
package prove

import (
	"errors"
	"fmt"
	"net/url"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/lordtatty/proofs/internal/locate"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/verdict"
)

// ForAll proves that every Check in prop holds for every possible input.
//
// prop must be a function literal or a named function. It returns nothing and
// calls Check, or returns a bool that must be true. It can take any number of
// parameters, of nearly any type. A type can contain itself, as linked lists and
// trees do.
//
// Some parts of a parameter can't be covered: what an interface other than error
// holds, functions, channels, complex numbers, and struct fields that another
// package doesn't export, other than those of a time.Time. The code may copy them,
// and compare interfaces and functions with nil. If it does anything else with one,
// such as calling the function, the property can't be proved; set that part in the
// property first.
//
// Slices, strings, maps, linked lists and trees are covered up to a maximum
// length (see MaxLength). No two slices or maps share memory, in one parameter or
// in two, or with a package-level variable or a variable of the test. Two pointers
// may be equal, but two that point at arrays never overlap in part. An error is nil
// or has any text; a property that depends on more than that can't be proved.
//
// Go visits the entries of a map in any order. A proof covers every order.
//
// It can use a variable of the surrounding test that is set just once, before
// it, to a function literal, a row of a table, or a value worked out from
// constants, such as []string{"a", "b"} or context.Background(). Nothing may
// change what it leads to.
//
// In a table-driven test, a proof covers every row of the table, unless the row
// is run as its own subtest. If t is that of a t.Run named by a field of the row,
// the proof covers only the rows whose subtests can have t's name.
//
// ForAll passes silently when the property is proved (go test -v shows
// "proved for all inputs", and any MaxLength). Otherwise it marks t as failed, with one of:
//
//   - "fails when": inputs for which a Check fails, and which one it is. Fields
//     that are zero are left out, as in Go code;
//   - a counterexample: inputs for which prop returns false;
//   - a panic: inputs for which prop, or code it calls, panics, such as
//     dividing by zero, following a nil pointer or indexing out of range;
//   - "cannot prove", with the reason, such as code that isn't supported
//     yet, a loop that may run more times than ForAll unrolls it (see
//     MaxIterations), a slice, string or map that may be too
//     long (see MaxLength), or a proof that takes too long or too
//     much memory (see Timeout).
//
// Under go test -cover, once a property is proved, ForAll also runs it on a few
// inputs that between them reach all the code the proof does, so that Go counts
// it as covered.
func ForAll(t testing.TB, prop any, opts ...Option) {
	t.Helper()

	fv := reflect.ValueOf(prop)
	pc, file, line, ok := runtime.Caller(1)
	if !ok {
		t.Fatalf("prove.ForAll: cannot find the calling test")
		return
	}
	if err := checkSignature(fv); err != nil {
		t.Fatalf("prove.ForAll: %v", err)
		return
	}
	report(t, file, verdictOn(fv, configured(t, packageOf(pc), opts), func(f *locate.Finder) (verdict.Translator, error) {
		fn, err := f.Property(file, line)
		if err == nil {
			err = locate.Confirm(fn, fv)
		}
		return func(limits symex.Options) (*symex.Translation, error) { return symex.Translate(fn, limits) }, err
	}))
}

// These are shared by every proof in the test run, so that each package's
// source is loaded once. everywhere is slower, so it is only for properties
// that call code outside the module.
var (
	inModule   locate.Finder
	everywhere = locate.Finder{AllSource: true}
)

// verdictOn returns what is known about the property prop. find finds its
// source, which doesn't count towards the timeout.
func verdictOn(prop reflect.Value, cfg config, find func(*locate.Finder) (verdict.Translator, error)) verdict.Verdict {
	if strconv.IntSize != 64 {
		return verdict.Verdict{
			Outcome: verdict.CannotProve,
			Reason:  fmt.Sprintf("int has %d bits here, and proofs are about 64", strconv.IntSize),
			Remedy:  "run this test on a 64-bit processor",
		}
	}
	v, err := verdictUsing(prop, cfg, &inModule, find)
	var unsupported *symex.UnsupportedError
	if errors.As(err, &unsupported) && unsupported.NoSource {
		v, err = verdictUsing(prop, cfg, &everywhere, find)
	}
	switch {
	case errors.As(err, &unsupported):
		return verdict.Unsupported(unsupported)
	case err != nil:
		return verdict.Verdict{Outcome: verdict.CannotProve, Reason: err.Error()}
	}
	return v
}

// verdictUsing is verdictOn with just one finder.
func verdictUsing(prop reflect.Value, cfg config, finder *locate.Finder, find func(*locate.Finder) (verdict.Translator, error)) (verdict.Verdict, error) {
	translate, err := find(finder)
	if err != nil {
		return verdict.Verdict{}, err
	}
	return verdict.Within(cfg.limits(), prop, translate)
}

func configured(t testing.TB, pkg string, opts []Option) config {
	cfg := config{pkg: pkg}
	if t, ok := t.(*testing.T); ok { // others may not say the name that Go gave the test
		cfg.test = t.Name()
	}
	for _, o := range opts {
		o(&cfg)
	}
	if cfg.timeout <= 0 {
		cfg.timeout = defaultTimeout
	}
	if cfg.shorterFor <= 0 {
		cfg.shorterFor = min(cfg.timeout/4, 15*time.Second)
	}
	if cfg.recheckAtLeast <= 0 {
		cfg.recheckAtLeast = time.Second
	}
	if cfg.recheckAtMost <= 0 {
		cfg.recheckAtMost = 2 * time.Second
	}
	return cfg
}

func (c config) limits() verdict.Limits {
	return verdict.Limits{
		Translation: symex.Options{
			MaxIterations: c.maxIterations,
			MaxLength:     c.maxLength,
			MaxTextLength: c.maxTextLength,
			Package:       c.pkg,
			Test:          c.test,
			MayFuse:       mayFuse,
			Arrivals:      testing.CoverMode() != "",
		},
		Timeout:        c.timeout,
		ShorterFor:     c.shorterFor,
		RecheckAtLeast: c.recheckAtLeast,
		RecheckAtMost:  c.recheckAtMost,
		RecheckAll:     os.Getenv("PROOFS_RECHECK") == "all",
		SkipRecheck:    c.skipRecheck,
	}
}

// shortPath returns path relative to dir if that is shorter, as the go
// command does.
func shortPath(path, dir string) string {
	if rel, err := filepath.Rel(dir, path); err == nil && len(rel) < len(path) {
		return rel
	}
	return path
}

// report passes or fails t, a test in file, by v.
func report(t testing.TB, file string, v verdict.Verdict) {
	t.Helper()
	v.Pos.Filename = shortPath(v.Pos.Filename, filepath.Dir(file))
	if v.Outcome == verdict.Proved {
		t.Logf("%v", v)
		return
	}
	t.Errorf("%v", v)
}

// Option changes how ForAll and Same work.
type Option func(*config)

type config struct {
	maxIterations  int
	maxLength      int
	maxTextLength  int
	timeout        time.Duration
	shorterFor     time.Duration // how long to try shorter lengths for after giving up
	recheckAtLeast time.Duration
	recheckAtMost  time.Duration
	skipRecheck    bool
	pkg            string // the path of the package that the proof is in
	test           string // the name of the test, if t is Go's own
}

const defaultTimeout = time.Minute

// MaxLength limits a property to inputs whose slices and maps have at most n
// elements, strings at most n bytes, and types that contain themselves at most n
// values in a row, each leading to the next by way of a pointer, slice or map. If
// that leaves any out, the result says so: "proved for all inputs up to length 5".
// MaxTextLength sets a limit of its own for strings.
//
// A tree grows fast with n. If each node has a slice of others, 2 or 3 is as much
// as most proofs have time for: at 3, up to 3 levels below the top and 3 nodes in
// each slice.
//
// Without it, ForAll follows them all up to length 8, or 3 for a tree like that,
// and fails with "cannot prove" if an input may be longer. Use Given instead for a
// limit that is part of the code's own rules, or that only one input has.
func MaxLength(n int) Option {
	return func(c *config) { c.maxLength = n }
}

// MaxTextLength is MaxLength for strings and the text of errors, which then
// limits only the rest. It suits code that compares text with constants, as
// short lists are usually enough for a proof, but short text never equals
// "approved":
//
//	prove.MaxLength(3), prove.MaxTextLength(8)
//
// The result then says "proved for all inputs up to length 3, with text up to
// length 8".
func MaxTextLength(n int) Option {
	return func(c *config) { c.maxTextLength = n }
}

// MaxIterations sets how many times ForAll unrolls each loop, and how deep it
// follows recursion, 16 by default. Inputs that would need more aren't
// covered, and ForAll says so rather than passing. Larger limits cover more
// inputs but take longer to prove.
func MaxIterations(n int) Option {
	return func(c *config) { c.maxIterations = n }
}

// Timeout sets how long ForAll and Same try for before failing with "cannot
// prove", a minute by default. Loading the source doesn't count.
//
// If the inputs have a length (see MaxLength), it then tries shorter ones, for
// up to a quarter as long again and at most 15 seconds, and says how long an
// input it could prove. That may find a short input that breaks the property.
// Working out which call was the hardest can take a few seconds more.
//
// They also give up, and do the same, once the whole test run uses about 4 GB
// of memory. Set Go's own limit to change that, as in GOMEMLIMIT=8GiB go test.
func Timeout(d time.Duration) Option {
	return func(c *config) { c.timeout = d }
}

// Recheck sets whether ForAll and Same, once they have proved a property,
// also run it. When its inputs are bools and 8- or 16-bit integers with at
// most 16 bits in all, they run it on every input. Otherwise they run it on up
// to 1,000 small ones, the same each time. It is on by default. If running the
// property disagrees with the proof, the test fails with an internal error.
//
// A recheck may take as long as the proof did, but at least a second and at
// most two, or however long it needs if the environment variable
// PROOFS_RECHECK is "all". If it runs out of time, the proof stands. If it was
// to run every input, go test -v says how many it tried.
func Recheck(on bool) Option {
	return func(c *config) { c.skipRecheck = !on }
}

// Given limits a property to inputs where cond is true. Inputs that make
// cond false are left out of the proof rather than counted as failures.
//
// Call it inside the function given to ForAll, usually at the top. When
// ForAll rechecks a proved property (see Recheck), it leaves out inputs that
// make cond false. Otherwise it does nothing.
func Given(cond bool) {
	if !cond && verdict.Rechecking() {
		panic(verdict.LeftOut)
	}
}

// Check says that cond must be true for every input that gets this far. Call
// it inside a function given to ForAll that returns nothing, as often as you
// like, and in an if or a loop:
//
//	prove.ForAll(t, func(from, to bank.Account, amount int) {
//		before := from
//
//		if moved := bank.Transfer(&from, &to, amount); !moved {
//			prove.Check(from == before)
//		}
//	})
//
// A failure shows the check, the inputs that break it, and the two sides of a
// comparison or what a function is called with. To compare whole structs,
// slices or maps, use reflect.DeepEqual, and it names the first part that
// differs. A check that no input gets to can't be proved, so that a mistake
// in an if doesn't pass.
func Check(cond bool) {
	if !cond {
		panic(verdict.CheckError{})
	}
}

// packageOf returns the path of the package that has the code at pc.
func packageOf(pc uintptr) string {
	name := runtime.FuncForPC(pc).Name()
	last := strings.LastIndex(name, "/") + 1
	inLast, _, _ := strings.Cut(name[last:], ".")
	path, err := url.PathUnescape(name[:last] + inLast) // any dots in the last part are escaped
	if err != nil {
		return ""
	}
	return path
}
