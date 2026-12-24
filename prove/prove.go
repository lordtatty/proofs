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
// from these, in any package.
// Anything else (channels, goroutines, ...) fails the test with "cannot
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
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/lordtatty/proofs/internal/heap"
	"github.com/lordtatty/proofs/internal/locate"
	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/verdict"
)

// ForAll proves that every Check in prop holds for every possible input.
//
// prop must be a function literal or a named function. It returns nothing and
// calls Check, or returns a bool that must be true. It can take any number of
// parameters, each an integer, a float, a bool, a string, an error, a
// time.Time, or a struct, array, slice, map or pointer of these. A type can
// contain itself, as linked lists and trees do. Any unexported struct fields must
// be of the test's own package.
//
// Slices, strings, maps, linked lists and trees are covered up to a maximum
// length (see MaxLength). No two slices or maps share memory, in one parameter or
// in two, but two pointers may be equal. An error is nil or has any text; a
// property that depends on more than that can't be proved.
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
	if err := checkSignature(fv, packageOf(pc)); err != nil {
		t.Fatalf("prove.ForAll: %v", err)
		return
	}
	report(t, file, verdictOn(fv, configured(t, opts), func(f *locate.Finder) (translator, error) {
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

// translator turns a property whose source has been found into formulas.
type translator func(symex.Options) (*symex.Translation, error)

// verdictOn returns what is known about the property prop. find finds its
// source, which doesn't count towards the timeout.
func verdictOn(prop reflect.Value, cfg config, find func(*locate.Finder) (translator, error)) verdict.Verdict {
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
		return verdict.Verdict{Outcome: verdict.CannotProve, Pos: unsupported.Pos, Reason: "unsupported: " + unsupported.What}
	case err != nil:
		return verdict.Verdict{Outcome: verdict.CannotProve, Reason: err.Error()}
	}
	return v
}

// verdictUsing is verdictOn with just one finder.
func verdictUsing(prop reflect.Value, cfg config, finder *locate.Finder, find func(*locate.Finder) (translator, error)) (verdict.Verdict, error) {
	translate, err := find(finder)
	if err != nil {
		return verdict.Verdict{}, err
	}
	v, gaveUp, err := cfg.attempt(prop, translate)
	if gaveUp && takesLength(prop.Type(), true) {
		return cfg.shorter(prop, translate, v)
	}
	return v, err
}

// attempt returns the verdict on prop within c's limits, and whether it is
// that time or memory ran out.
func (c config) attempt(prop reflect.Value, translate translator) (v verdict.Verdict, gaveUp bool, err error) {
	start := time.Now()
	limits := c.limits()
	tr, err := translate(limits)
	if errors.Is(err, solve.ErrOutOfTime) {
		return c.gaveUp(nil, err), true, nil
	}
	if err != nil {
		return verdict.Verdict{}, false, err
	}
	v, err = verdict.Of(prop, tr, limits.Deadline)
	if errors.Is(err, solve.ErrOutOfTime) {
		return c.gaveUp(tr, err), true, nil
	}
	if err == nil && v.Outcome == verdict.Proved && !c.skipRecheck {
		v = rechecked(prop, tr, c.recheckDeadline(time.Since(start), limits.Deadline), v)
	}
	if err == nil && v.Outcome == verdict.Proved && isMeasuringCoverage() {
		v, err = shownToCoverage(prop, tr, limits.Deadline, v)
	}
	return v, false, err
}

// shorter returns gaveUp, the verdict on prop when time or memory ran out, after adding
// the longest length it can prove in a little more time. If a short input breaks
// prop, or no input is any longer, the verdict is that instead.
func (c config) shorter(prop reflect.Value, translate translator, gaveUp verdict.Verdict) (verdict.Verdict, error) {
	limit, option := &c.maxLength, "MaxLength"
	if c.maxTextLength > 0 && !takesLength(prop.Type(), false) {
		limit, option = &c.maxTextLength, "MaxTextLength"
	}
	longest, proved := *limit, 0
	if longest <= 0 {
		longest = symex.DefaultMaxLength
	}
	last, of := longest-1, fmt.Sprintf(" of %d", longest)
	if c.maxLength <= 0 && limit == &c.maxLength && takesNested(prop.Type()) {
		last, of = symex.DefaultMaxNested, "" // more would make those types bigger than they were
	}
	c.isRetry = true
	end := time.Now().Add(c.shorterFor)
	for n := 1; n <= last; n++ {
		*limit, c.timeout = n, time.Until(end)
		v, late, err := c.attempt(prop, translate)
		if err != nil {
			return verdict.Verdict{}, err
		}
		if late {
			break
		}
		if v.Outcome == verdict.CannotProve {
			continue // it may be just that no input this short gets to a check
		}
		upTo := v.UpTo
		if limit == &c.maxTextLength {
			upTo = v.TextUpTo
		}
		if v.Outcome != verdict.Proved || upTo == 0 {
			return v, nil
		}
		proved = n
	}
	if proved > 0 {
		gaveUp.Reason += fmt.Sprintf(", but it is proved up to length %d%s", proved, of)
		gaveUp.Remedy = fmt.Sprintf("longer inputs may still break it: %s, or leave them unproved with prove.%s(%d)", gaveUp.Remedy, option, proved)
	}
	return gaveUp, nil
}

// maxBlaming limits how long gaveUp takes, on top of the timeout, to find out
// what the hardest part was.
const maxBlaming = 5 * time.Second

// gaveUp is the verdict when time or memory runs out with err. tr is the
// property's translation, if it got that far.
func (c config) gaveUp(tr *symex.Translation, err error) verdict.Verdict {
	v := verdict.Verdict{
		Outcome: verdict.CannotProve,
		Reason:  fmt.Sprintf("gave up after %v s", c.timeout.Seconds()),
		Remedy:  "limit the inputs with prove.Given, or allow more time with prove.Timeout",
	}
	if errors.Is(err, solve.ErrOutOfMemory) {
		v.Reason = fmt.Sprintf("gave up as the tests were using %.3g GB of memory", float64(heap.Limit())/(1<<30))
		v.Remedy = "limit the inputs with prove.Given, or allow more memory by setting GOMEMLIMIT"
	}
	if c.isRetry {
		return v // nobody will see it
	}
	if hardest := verdict.Hardest(tr, err, time.Now().Add(maxBlaming)); hardest != nil {
		v.Pos = hardest.Pos
		v.Reason += ", and the hardest part was the call to " + hardest.Name
	}
	return v
}

// recheckDeadline returns when a recheck that starts now must stop, after a
// proof that took took and had to end by limit.
func (c config) recheckDeadline(took time.Duration, limit time.Time) time.Time {
	if os.Getenv("PROOFS_RECHECK") == "all" {
		return limit
	}
	budget := time.Now().Add(min(max(took, c.recheckAtLeast), c.recheckAtMost))
	if budget.Before(limit) {
		return budget
	}
	return limit
}

// rechecked is proved, the verdict on prop translated as tr, after running
// prop on every input, or some small ones, as it has time for before deadline.
func rechecked(prop reflect.Value, tr *symex.Translation, deadline time.Time, proved verdict.Verdict) verdict.Verdict {
	v, tried, of := verdict.Rechecked(prop, tr, deadline, proved)
	if v.Outcome == verdict.Proved && tried < of {
		v.Remedy = fmt.Sprintf("rechecked %d of %d inputs before its time ran out; PROOFS_RECHECK=all gives it longer, and prove.Recheck(false) turns it off", tried, of)
	}
	return v
}

func isMeasuringCoverage() bool { return testing.CoverMode() != "" }

// shownToCoverage is proved, the verdict on prop translated as tr, after running
// prop on inputs that reach all the code that the proof does, if there is time
// before deadline.
func shownToCoverage(prop reflect.Value, tr *symex.Translation, deadline time.Time, proved verdict.Verdict) (verdict.Verdict, error) {
	v, finished, err := verdict.ShownToCoverage(prop, tr, deadline, proved)
	if err == nil && !finished {
		note := "coverage may leave out some code it reaches, as time ran out; allow more with prove.Timeout"
		if v.Remedy != "" {
			note = v.Remedy + "; " + note
		}
		v.Remedy = note
	}
	return v, err
}

func configured(t testing.TB, opts []Option) config {
	cfg := config{}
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

// limits returns the limits on a proof that starts now.
func (c config) limits() symex.Options {
	return symex.Options{MaxIterations: c.maxIterations, MaxLength: c.maxLength, MaxTextLength: c.maxTextLength, Deadline: time.Now().Add(c.timeout), Test: c.test, MayFuse: mayFuse, Arrivals: isMeasuringCoverage()}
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
	test           string // the name of the test, if t is Go's own
	isRetry        bool   // with a shorter length, after giving up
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

// checkSignature returns why ForAll can't take fv, called from package pkg, or
// nil if it can.
func checkSignature(fv reflect.Value, pkg string) error {
	if fv.Kind() != reflect.Func {
		return fmt.Errorf("property must be a function, got %T", fv.Interface())
	}
	ft := fv.Type()
	if ft.NumOut() > 1 || ft.NumOut() == 1 && ft.Out(0).Kind() != reflect.Bool {
		return fmt.Errorf("property must return a single bool, or nothing, got %v", ft)
	}
	if err := unsupportedParameter(ft, pkg); err != nil {
		return fmt.Errorf("property %w", err)
	}
	return nil
}

// unsupportedParameter returns why functions of type ft can't be given every
// input by a test in package pkg, or nil if they can.
func unsupportedParameter(ft reflect.Type, pkg string) error {
	if ft.IsVariadic() {
		return fmt.Errorf("must not be variadic, got %v", ft)
	}
	for i := range ft.NumIn() {
		if why := unsupportedInput(ft.In(i), pkg); why != "" {
			return fmt.Errorf("parameter %d is %v%s", i+1, ft.In(i), why)
		}
	}
	return nil
}

// unsupportedInput says why a property in package pkg can't take a parameter of
// type typ, worded to follow the type's name, or returns "" if it can. within
// has the types that typ is a part of.
func unsupportedInput(typ reflect.Type, pkg string, within ...reflect.Type) string {
	if slices.Contains(within, typ) {
		return ""
	}
	within = append(slices.Clone(within), typ)
	if isScalar(typ) || typ == reflect.TypeFor[error]() || typ == reflect.TypeFor[time.Time]() {
		return ""
	}
	parts, why, composite := partsOf(typ, pkg)
	switch {
	case why != "":
		return why
	case !composite:
		return "; only integers, floats, bools, strings, errors, times, and structs, arrays, slices, maps and pointers of them are supported"
	}
	for _, part := range parts {
		if why := unsupportedInput(part.typ, pkg, within...); why != "" {
			return fmt.Sprintf("%s%v%s", part.called, part.typ, why)
		}
	}
	return ""
}

// takesLength reports whether MaxLength limits any parameter of a function of
// type ft, and if text is false, whether it does when MaxTextLength is set too.
func takesLength(ft reflect.Type, text bool) bool {
	for in := range ft.Ins() {
		if hasLength(in, text) {
			return true
		}
	}
	return false
}

// hasLength is takesLength for inputs of type typ, which unsupportedInput
// allows. within has the types that typ is a part of.
func hasLength(typ reflect.Type, text bool, within ...reflect.Type) bool {
	switch {
	case typ == reflect.TypeFor[time.Time]():
		return false
	case slices.Contains(within, typ):
		return true
	}
	switch typ.Kind() {
	case reflect.String:
		return text
	case reflect.Slice, reflect.Map:
		return true
	case reflect.Pointer, reflect.Array:
		return hasLength(typ.Elem(), text, append(slices.Clone(within), typ)...)
	case reflect.Struct:
		for field := range typ.Fields() {
			if hasLength(field.Type, text, append(slices.Clone(within), typ)...) {
				return true
			}
		}
	}
	return false
}

// takesNested reports whether a function of type ft has a parameter of a type
// that contains itself by way of a slice or map.
func takesNested(ft reflect.Type) bool {
	for in := range ft.Ins() {
		if holdsNested(in) {
			return true
		}
	}
	return false
}

// holdsNested reports whether typ is or leads to a type that contains itself by
// way of a slice or map. within has the types that typ is a part of.
func holdsNested(typ reflect.Type, within ...reflect.Type) bool {
	if i := slices.Index(within, typ); i >= 0 {
		return slices.ContainsFunc(within[i:], func(t reflect.Type) bool { return t.Kind() == reflect.Slice || t.Kind() == reflect.Map })
	}
	within = append(slices.Clone(within), typ)
	switch typ.Kind() {
	case reflect.Slice, reflect.Map, reflect.Pointer, reflect.Array:
		return holdsNested(typ.Elem(), within...)
	case reflect.Struct:
		for field := range typ.Fields() {
			if holdsNested(field.Type, within...) {
				return true
			}
		}
	}
	return false
}

func isScalar(typ reflect.Type) bool {
	switch typ.Kind() {
	case reflect.Bool,
		reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
		reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr,
		reflect.Float32, reflect.Float64,
		reflect.String:
		return true
	}
	return false
}

// part is a type that makes up another, and how a message calls it, such as
// ", whose elements are ".
type part struct {
	called string
	typ    reflect.Type
}

// partsOf returns the types typ is made up of, if it is a struct, pointer,
// array, slice or map. why says what makes it unsupported, whatever its parts.
func partsOf(typ reflect.Type, pkg string) (parts []part, why string, composite bool) {
	switch typ.Kind() {
	case reflect.Struct:
		for f := range typ.Fields() {
			if !f.IsExported() && f.PkgPath != pkg { // Given couldn't rule out values the package never makes
				return nil, fmt.Sprintf(", whose field %s is unexported in another package; take simpler parameters and build it in the property", f.Name), true
			}
			parts = append(parts, part{", whose field " + f.Name + " is ", f.Type})
		}
	case reflect.Pointer:
		parts = []part{{", which points at ", typ.Elem()}}
	case reflect.Array, reflect.Slice:
		parts = []part{{", whose elements are ", typ.Elem()}}
	case reflect.Map:
		if holdsReference(typ.Key()) {
			return nil, fmt.Sprintf(", whose keys are %v; keys can't hold pointers or errors", typ.Key()), true
		}
		parts = []part{{", whose keys are ", typ.Key()}, {", whose values are ", typ.Elem()}}
	default:
		return nil, "", false
	}
	return parts, "", true
}

// holdsReference reports whether typ is a pointer or interface, or a struct or
// array with one directly in it.
func holdsReference(typ reflect.Type) bool {
	switch typ.Kind() {
	case reflect.Pointer, reflect.Interface:
		return true
	case reflect.Array:
		return holdsReference(typ.Elem())
	case reflect.Struct:
		for field := range typ.Fields() {
			if holdsReference(field.Type) {
				return true
			}
		}
	}
	return false
}
