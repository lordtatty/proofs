//go:build mutants

// Package mutants plants known bugs in the prover, one at a time, and checks
// that the tests catch each one. Run it with
//
//	go test -tags mutants ./internal/mutants
//
// Each bug is planted in a copy of the module, as the prover won't trust a
// test built with go test -overlay.
package mutants_test

import (
	"context"
	"flag"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// mutant is a bug planted by replacing from with to, once, in file.
type mutant struct {
	name     string
	file     string // from the module root
	from, to string
	tests    string // go test arguments for the tests that catch it
}

var mutants = []mutant{
	// Translation from Go to formulas.
	{"a shift by a wide count wraps around", "internal/symex/symex.go",
		"count = term.Ite(tooFar, term.Const(x.Sort(), uint64(wx)), term.Trunc(y, wx))",
		"count = term.Ite(tooFar, term.Trunc(y, wx), term.Trunc(y, wx))", "-run=^FuzzTranslatedFunctionsGiveWhatGoGives$ ./internal/symex"},
	{"&^ is &", "internal/symex/symex.go",
		"return term.BvAnd(x, term.BvNot(y)) },",
		"return term.BvAnd(x, y) },", "-run=^TestMatchesGo$ ./internal/symex"},
	{"<= is <", "internal/symex/symex.go",
		"token.LEQ: {term.Ule, term.Sle},",
		"token.LEQ: {term.Ult, term.Slt},", "-run=^TestMatchesGo$ ./internal/symex"},
	{"conversions extend the wrong sign", "internal/symex/symex.go",
		"to.Width(), !isUnsigned(in.X.Type()))",
		"to.Width(), isUnsigned(in.X.Type()))", "-run=^TestMatchesGo$ ./internal/symex"},
	{"dividing by zero doesn't panic", "internal/symex/symex.go",
		"ex.panicAt(n, term.Eq(y, term.Const(y.Sort(), 0)), in.Pos(), \"integer divide by zero\")",
		"ex.panicAt(n, term.False(), in.Pos(), \"integer divide by zero\")", "-run=^TestPanicSites$ ./internal/symex"},
	{"a panic's message is skipped even when it can be recovered", "internal/symex/symex.go",
		"if after.X != call || !ex.isUnseenPanicValue(after) {",
		"if after.X != call || !onlyPanics(after) {", "-run=^TestPanicMessageThatIsRecoveredAndReadIsWorkedOut$ ./prove"},
	{"a panic's message is skipped when made before the code is sure to panic", "internal/symex/symex.go",
		"for _, after := range instrs[slices.Index(instrs, ssa.Instruction(call))+1:] {",
		"for _, after := range instrs[len(instrs):] {", "-run=^TestMessageWorkedOutBeforeTheCodeIsSureToPanicIsNotSkipped$ ./prove"},
	{"a panic is remembered as it was before a deferred call", "internal/symex/symex.go",
		"if i == len(o.whens) || o.whens[i] != s.When {",
		"if i == len(o.whens) {", "-run=^TestWhenNoSiteHappens ./internal/symex"},
	{"two pointers that code chooses between are swapped", "internal/symex/value.go",
		"tg.when = term.Ite(cond, whenA, whenB)",
		"tg.when = term.Ite(cond, whenB, whenA)", "-run=^TestSprintfWritesWhatGoWrites$ ./internal/symex"},

	{"a variable is read when ssa says, whatever Go does", "internal/symex/order.go",
		"for _, e := range early {",
		"for _, e := range early[:0] {", "-run=WhenAVariableIsRead ./prove"},
	{"a variable read only for some inputs is never read again", "internal/symex/order.go",
		"boolBit(changed(before, n.mem))",
		"boolBit(changed(before, before))", "-run=WhenAVariableIsRead ./prove"},
	{"what += adds to is read when ssa says", "internal/symex/order.go",
		"read.isLate = true",
		"read.at = token.NoPos", "-run=WhenAVariableIsRead ./prove"},
	{"a panic that is recovered from comes when ssa says", "internal/symex/defer.go",
		"if p.BeforeACall && !when.IsFalse() {",
		"if false {", "-run=^TestRecovering ./prove"},

	// Parts of inputs that a proof can't see.
	{"code may look at a hidden field", "internal/symex/unseen.go",
		"ex.limitAt(n, u.when, Site{",
		"ex.limitAt(n, term.False(), Site{", "-run=CannotSeeCannotBeProved ./prove"},
	{"code may look at what an interface holds", "internal/symex/unseen.go",
		"ex.limitAt(n, term.And(h.when, cond), Site{",
		"ex.limitAt(n, term.False(), Site{", "-run=CannotSeeCannotBeProved ./prove"},
	{"a function that is an input does nothing", "internal/symex/unseen.go",
		"ex.limitAt(n, term.True(), Site{",
		"ex.limitAt(n, term.False(), Site{", "-run=CannotSeeCannotBeProved ./prove"},
	{"what may be a hidden field is only one some of the time", "internal/symex/unseen.go",
		"v.when = term.Ite(cond, x.when, y.when)",
		"v.when = term.And(x.when, y.when)", "-run=CannotSeeCannotBeProved ./prove"},
	{"part of a hidden array is known if the array may be", "internal/symex/unseen.go",
		"return iteUnseen(u.when, &part, partOf(u.since, i))",
		"return partOf(u.since, i)", "-run=CannotSeeCannotBeProved ./prove"},
	{"the inputs aren't made again with the fields that the code reads", "internal/symex/unread.go",
		"		l.readFields[f] = true\n	}\n}\n\n// readsIn", "		_ = f\n	}\n}\n\n// readsIn",
		"-run=^TestFieldsReadInOtherWays ./prove"},
	{"a field that may be read counts as not being read", "internal/symex/unread.go",
		"if u.when.IsFalse() {", "if !u.when.IsTrue() {", "-run=^TestFieldsReadInOtherWays ./prove"},
	{"of two fields that nothing has read yet, only the first is read", "internal/symex/unseen.go",
		"v.fields = append(v.fields, f)", "_ = f", "-run=^TestFieldsReadInOtherWays ./prove"},
	{"where pointers may point is kept when there are more fields", "internal/symex/inner.go",
		"clear(t.links.spots)", "_ = 0", "-run=^TestFieldsReadInOtherWays ./prove"},
	{"reading a field that nothing was seen to read isn't a limit or a reason to start again", "internal/symex/unseen.go",
		"	ex.t.links.reads(u)\n", "	if len(u.fields) > 0 {\n		return zeroValue(ex.fn, typ, pos)\n	}\n",
		"-run=^TestFieldsReadInOtherWays ./prove"},
	{"an interface that is an input is never nil", "internal/symex/unseen.go",
		"return iteInterface(isNil, &interfaceVal{isNil: term.True()}, v), Input{",
		"return v, Input{", "-run=WhatTheProofCannotSee ./prove"},
	{"printing calls no methods of an input", "internal/symex/quiet.go",
		"ex.looksInside(n, x, term.True(), pos)",
		"ex.looksInside(n, x, term.False(), pos)", "-run=CannotSeeCannotBeProved ./prove"},
	{"a time zone that is an input is a new one", "internal/symex/time.go",
		"if isZone(zone.obj) && wasThere {",
		"if false {", "-run=ATimeZoneMayBe ./prove"},
	{"a failing example has nil for what no test can make", "internal/symex/unseen.go",
		"When:   term.And(in.exists, term.Not(isNil)),",
		"When:   term.False(),", "-run=WhatTheProofCannotSee ./prove"},
	{"a recheck leaves what a proof can't see empty", "internal/verdict/unseen.go",
		"if b.model[junkVar] == 1 {",
		"if false {", "-run=JunkInWhatTheyCannotSee ./internal/verdict"},
	{"a recheck gives no junk to what hidden pointers lead to", "internal/verdict/unseen.go",
		"fillWithJunk(v, 2)",
		"fillWithJunk(v, 0)", "-run=JunkInWhatTheyCannotSee ./internal/verdict"},
	{"a function that is an input can be called in a recheck", "internal/verdict/unseen.go",
		"panic(\"a function that is an input was called\")",
		"return []reflect.Value{reflect.ValueOf(1)}", "-run=AProofCannotSeePanic ./internal/verdict"},

	// Formatted text.
	{"a number's digits may overflow", "internal/symex/format.go",
		"spare := term.Const(term.BV(bits), largest/10), term.Const(term.BV(bits), largest%10)",
		"spare := term.Const(term.BV(bits), largest/10), term.Const(term.BV(bits), 9)", "-run=^TestSprintfWritesWhatGoWrites$/^%d#01$ ./internal/symex"},
	{"a digit may be more than 9", "internal/symex/format.go",
		"cond = term.And(cond, term.And(term.Ule(d, nine), fitsAfter(read, d, largest)))",
		"cond = term.And(cond, fitsAfter(read, d, largest))", "-run=^TestSprintfWritesWhatGoWrites$/^%d\\|%d\\|%d\\|%d$ ./internal/symex"},
	{"zero padding leaves no room for a minus sign", "internal/symex/format.go",
		"least := term.Ite(signed, term.Sub(width, term.Int(64, 1)), width)",
		"least := width", "-run=^TestSprintfWritesWhatGoWrites$/^%5d\\|%-5d\\|%05d$ ./internal/symex"},
	{"a width counts bytes, not characters", "internal/symex/format.go",
		"runes := p.ex.runesOf(p.n, s, p.in.Pos()).len",
		"runes := s.len", "-run=^TestSprintfWritesWhatGoWrites$/^%3s\\|%-3s\\|%03s$ ./internal/symex"},
	{"Sprint leaves no space after a string", "internal/symex/format.go",
		"p.write(iteSlice(term.Or(printsString, wasString), p.constant(\"\"), space))",
		"p.write(iteSlice(term.Or(printsString, term.And(wasString, printsString)), p.constant(\"\"), space))", "-run=^TestSprintfWritesWhatGoWrites$/^Sprint$ ./internal/symex"},
	{"%d prints a string", "internal/symex/format.go",
		"types.IsString:  {\"svxXq\", \"\"},",
		"types.IsString:  {\"svxXqd\", \"\"},", "-run=^TestSprintfWritesWhatGoWrites$/^%d\\|%s\\|%t$ ./internal/symex"},
	{"a sign that is extended is dropped for an unsigned number", "internal/symex/format.go",
		"case x.Kind() == term.KindSignExt && !unsigned:",
		"case x.Kind() == term.KindSignExt:", "-run=^TestStrconvWritesIntegersAsGoDoes$ ./internal/symex"},
	{"numbers of different widths are taken as alike if the shorter one's digits are", "internal/symex/format.go",
		"for i := range max(len(a.digits), len(b.digits)) {",
		"for i := range min(len(a.digits), len(b.digits)) {", "-run=^TestNumbersAreEqualJustIfTheirDigitsAre$ ./internal/symex"},
	{"a float32 over a power of ten is taken to be as exact as a float64", "internal/symex/format.go",
		"most := int64(1)<<(f.Digits()-1) - 1",
		"most := int64(1)<<(max(f.Digits(), float.Float64.Digits())-1) - 1", "-run=^TestIntegersOverPowersOfTenAreWrittenAsGoWritesThem$/of_int32 ./internal/symex"},
	{"an integer over a power of ten is written in full with fewer places", "internal/symex/format.go",
		"if !ok || of.places > part.precision {",
		"if !ok || of.places > part.precision+1 {", "-run=^TestIntegersOverPowersOfTenAreWrittenAsGoWritesThem$/%.1f ./internal/symex"},
	{"the bits of a NaN are taken to be those it was made from", "internal/symex/float.go",
		"return term.Ite(f.IsNaN(bits), bits, x)",
		"return term.Ite(f.IsNaN(bits), x, x)", "-run=^TestMathFunctionsAreAsInGo$ ./prove"},
	{"the bits of a NaN may be those of a number", "internal/symex/float.go",
		"return term.Ite(f.IsNaN(bits), bits, x)",
		"return bits", "-run=^TestMathFunctionsAreAsInGo$ ./prove"},
	{"a number near a power of ten is taken for it", "internal/symex/float.go",
		"f.To(float.Float64, y).Value() == float.Of64(ten).Value()",
		"y.Value() == float.Float64.To(f, float.Of64(ten)).Value()", "-run=^TestIntegersOverPowersOfTenAreWrittenAsGoWritesThem$/of_int32 ./internal/symex"},
	{"a share that is divided again is taken for one that isn't", "internal/symex/float.go",
		"ok := ex.t.shares[x]; ok && of.places == 0 {",
		"ok := ex.t.shares[x]; ok {", "-run=^TestIntegersOverPowersOfTenAreWrittenAsGoWritesThem$/of_int16 ./internal/symex"},
	{"-0 is written without its sign", "internal/symex/format.go",
		"text := p.number(f.IsNegative(x), digits, count, part)",
		"text := p.number(f.Less(x, f.Sub(x, x)), digits, count, part)", "-run=^TestSprintfWritesWhatGoWrites$/^%.2f$ ./internal/symex"},
	{"infinities are padded with zeros", "internal/symex/format.go",
		"\tpart.zero = false // these aren't padded with zeros\n",
		"", "-run=^TestSprintfWritesWhatGoWrites$/^%08.3f$ ./internal/symex"},
	{"floats too large to write out are passed over", "internal/symex/format.go",
		"ex.limitAt(n, term.And(isLost, term.And(isFinite, term.Not(unneeded))), Site{",
		"ex.limitAt(n, term.And(term.False(), term.And(isFinite, unneeded)), Site{", "-run=^TestWrongRulesAboutFloatsInText$ ./prove"},
	{"a float half way between two decimals rounds up", "internal/float/decimal.go",
		"term.Or(term.Not(isHalf), isOdd)",
		"term.Or(term.Not(isHalf), term.Or(isOdd, isHalf))", "-run=^TestDecimalsAreRoundedAsStrconvDoes$ ./internal/float"},
	{"the smallest digits of a float are lost before it is rounded", "internal/float/decimal.go",
		"high := term.Add(ten(x.high), term.Lshr(low, half))",
		"high := ten(x.high)", "-run=^TestDecimalsAreRoundedAsStrconvDoes$ ./internal/float"},
	{"a String method is ignored", "internal/symex/format.go",
		"names = append(names, \"Error\", \"String\")",
		"names = append(names, \"Error\")", "-run=^TestSprintfThatSymexCantWriteIsUnsupportedSayingWhy$ ./internal/symex"},
	{"a String method is ignored for an argument that the format leaves out", "internal/symex/format.go",
		"p.heldTypedValue(h, formatPart{precision: -1}, false)",
		"p.heldTypedValue(h, formatPart{precision: -1}, true)", "-run=^TestSprintfUsesTheMethods ./prove"},
	{"the type unsafe.Pointer is called Pointer", "internal/symex/format.go",
		"t.Kind() == types.UnsafePointer",
		"false", "-run=^TestTypeNamesAreThoseThatGoPrints$ ./prove"},
	{"an Error method may call itself for ever", "internal/symex/quiet.go",
		"{ // it may call itself for ever\n\t\treturn false",
		"{ // it may call itself for ever\n\t\treturn true", "-run=^TestErrorsThatNeverFinishPrinting ./prove"},
	{"an Error method may loop for ever", "internal/symex/quiet.go",
		"|| mayLoopForEver(fn) {",
		"{", "-run=^TestErrorsThatNeverFinishPrinting ./prove"},
	{"a method that fmt calls may panic with any value", "internal/symex/quiet.go",
		"return panicsPrintably(in)",
		"return true", "-run=^TestErrorsThatNeverFinishPrinting|^TestUsesOfMocksThatAreNotSupported$ ./prove"},
	{"a value to panic with may have methods of its own for fmt to call", "internal/symex/quiet.go",
		"return methods.Lookup(nil, name) != nil",
		"return methods.Lookup(nil, name) != nil && false", "-run=^TestErrorsThatNeverFinishPrinting ./prove"},
	{"a method that fmt calls may panic with a value that holds others", "internal/symex/quiet.go",
		"if !ok || !isPlain(made.X.Type()) {\n\t\treturn false\n\t}\n\tmethods",
		"if !ok {\n\t\treturn false\n\t}\n\tmethods", "-run=^TestErrorsThatNeverFinishPrinting ./prove"},
	{"a value that holds itself can be printed", "internal/symex/quiet.go",
		"if holdsItself(n.mem, v) {",
		"if false {", "-run=^TestErrorsThatNeverFinishPrinting ./prove"},

	// Sorting.
	{"less may read another slice", "internal/symex/sort.go",
		"if !ofTwo {",
		"if false {", "-run=^TestLessThatReads ./prove"},
	{"less may read one element whatever it compares", "internal/symex/shape.go",
		"a.Name() == b.Name() && !s.moves[a.Name()]",
		"a.Name() == b.Name()", "-run=^TestLessThatReads ./prove"},
	{"less may be <=", "internal/symex/sort.go",
		"term.Not(st.isConsistent(first))",
		"term.False()", "-run=^TestLessThatIsnt ./prove"},
	{"less may go round in a circle", "internal/symex/sort.go",
		"few := min(3, len(less))",
		"few := min(2, len(less))", "-run=^TestLessThatGoesRound ./prove"},
	{"only the first elements must be in a consistent order", "internal/symex/sort.go",
		"moved, isMoved := st.arranged(shuffle), st.isPermutation(shuffle)",
		"moved, isMoved := st.before, st.isPermutation(shuffle)", "-run=^TestLessThatGoesRound ./prove"},
	{"less may panic on pairs Go never compares", "internal/symex/sort.go",
		"ex.out.limits = append(ex.out.limits, p)",
		"ex.out.panics = append(ex.out.panics, p)", "-run=^TestLessThatCanPanic ./prove"},
	{"less may count its calls", "internal/symex/sort.go",
		"if changed(before, path.mem) {",
		"if changed(before, path.mem) && false {", "-run=^TestLessThatChanges ./prove"},
	{"sort.Slice keeps equal elements in order", "internal/symex/sort.go",
		"if stable && j > i {",
		"if j > i {", "-run=^TestPropertyRelying ./prove"},
	{"a Given inside less narrows the inputs", "internal/symex/sort.go",
		"ex.t.guessing = q.by",
		"ex.t.guessing = \"\"", "-run=^TestGivenInsideLess ./prove"},
	{"a sort inside less lets a Given through", "internal/symex/sort.go",
		"outer := ex.t.guessing",
		"outer := \"\"", "-run=^TestGivenInsideLess ./prove"},
	{"a stable sort leaves inputs with equal elements out", "internal/symex/sort.go",
		"if stable && j > i {",
		"if stable && j != i {", "-run=^TestEveryConsistentOrdering ./internal/symex"},

	// Times.
	{"a time is never in the local zone", "internal/symex/time.go",
		"others := in.zones.known",
		"others := in.zones.known[2:]", "-run=^TestRulesThatSomeTimeBreaks$ ./prove"},
	{"a time never has a monotonic reading", "internal/symex/time.go",
		"term.Or(term.Slt(wall, term.Int(64, 0)), term.Eq(wall, nanoseconds))",
		"term.Eq(wall, nanoseconds)", "-run=^TestEveryTimeThatGoMakesIsAPossibleInput$ ./internal/symex"},
	{"time.Now always has a monotonic reading", "internal/symex/time.go",
		`monotonic := t.unknown("monotonic")`,
		"monotonic := term.True()", "-run=^TestNowMayBeAnyTimeThatGoMakes$ ./internal/symex"},
	{"every fourth year is a leap year", "internal/symex/calendar.go",
		"term.Or(term.Not(term.Eq(d.cyear, number(99))), isBeforeMultiple(d.century))",
		"term.True()", "-run=^TestEveryDayOf400YearsHasItsOwnDate$ ./internal/symex"},
	{"a month starts a day early", "internal/symex/calendar.go",
		"number(197913)",
		"number(195772)", "-run=^TestEveryDayOf400YearsHasItsOwnDate$ ./internal/symex"},
	{"a day of a year may be past its end", "internal/symex/calendar.go",
		"ex.isSure(n, d.when, d.has(c.sums.term(since)))",
		"ex.isSure(n, d.when)", "-run=^TestSumsWithDatesEndWhereGoSays$/^[015]: ./internal/symex"},
	{"a second of a day may be past its end", "internal/symex/calendar.go",
		"below(c.sums.term(d.second), secondsPerDay), below(c.sums.term(d.day), maxDays/2)",
		"below(c.sums.term(d.day), maxDays/2)", "-run=^TestSumsWithDatesEndWhereGoSays$/^[1-5]: ./internal/symex"},
	{"an hour later is always the same day", "internal/symex/calendar.go",
		"sums.of(term.Ite(isNext, number(1), number(0)))",
		"fixedSum(0)", "-run=^TestRulesAboutDatesAreProved$/an_hour ./prove"},
	{"a date known on one path is known on all", "internal/symex/calendar.go",
		"d := daySecond{at: at, when: ex.knownAt(n)}",
		"d := daySecond{at: at, when: term.True()}", "-run=^TestWrongRulesAboutDatesFail$/one_path ./prove"},
	{"two numbers are taken for the same one", "internal/symex/exact.go",
		"name: t.Name(), value: t.Value()}",
		"name: t.Name()}", "-run=^TestExactTermsAreWrittenTheSameWay$ ./internal/symex"},
	{"what is sure on one path is sure on all", "internal/symex/calendar.go",
		"return askedOf{c.exact.of(of), c.exact.of(known)}",
		"return askedOf{c.exact.of(of), 0}", "-run=^TestWrongRulesAboutDatesFail$/one_path ./prove"},
	{"months before January aren't carried to the year", "internal/symex/calendar.go",
		"ex.isSure(c.n, term.Ult(low, base), ",
		"ex.isSure(c.n, term.Slt(low, base), ", "-run=^TestSumsWithDatesEndWhereGoSays$/^0: ./internal/symex -dates.seed=2"},
	{"times long before year 1 are cut to the hour like others", "internal/symex/calendar.go",
		"!ex.isSure(c.n, term.Sle(number(-toYear1), sums.term(since)))",
		"since.times == nil", "-run=^TestSumsWithDatesEndWhereGoSays$/^4: ./internal/symex"},
	{"a few values are all there are", "internal/solve/solve.go",
		"return values, answer == sat.Unsatisfiable",
		"return values, true", "-run=^TestValues ./internal/solve"},
	{"a time zone never changes its offset", "internal/symex/time.go",
		"isSame := term.Or(isAgain, ",
		"isSame := term.Or(term.True(), ", "-run=^TestWrongRulesAboutDatesFail$/clocks_change ./prove"},
	{"when clocks next change is always ahead", "internal/symex/time.go",
		`end: t.unknownOf("zone end", term.BV(64)),`,
		"end: number(omega),", "-run=^TestWrongRulesAboutDatesFail$/next_change ./prove"},
	{"every time zone is UTC", "internal/symex/time.go",
		`offset: t.unknownOf("zone offset", term.BV(64))`,
		"offset: number(0)", "-run=^TestWrongRulesAboutDatesFail$/in_UTC ./prove"},
	{"what is in a time zone may be replaced", "internal/symex/symex.go",
		"ex.follow(n, at, in.Pos())",
		"_ = at", "-run=^TestCodeThatLooksInsideATimeZone ./prove"},

	{"a package-level variable may start with what the clock reads", "internal/symex/shared.go",
		"+len(ex.out.guesses)+len(first.vars) > 0 {",
		" > 0 {", "-run=^TestPackageLevelTimes ./prove"},

	// Types that contain themselves.
	{"a chain never leads back to its start", "internal/symex/value.go",
		"in.mem[obj], desc.Parts = in.pointee(obj, inner, elem, pos)",
		`last := len(in.pointers) - 1
	it := in.pointers[last]
	in.pointers = in.pointers[:last]
	in.mem[obj], desc.Parts = in.pointee(obj, inner, elem, pos)
	in.pointers = append(in.pointers, it)`, "-run=^TestRulesThatSomeChainBreaks$ ./prove"},
	{"a chain too long to cover is taken to end", "internal/symex/append.go",
		"if tg.obj.tooFar {",
		"if false {", "-run=^TestChainsLongerThanAreCovered ./prove"},
	{"a tree too deep to cover is taken to end", "internal/symex/value.go",
		"When:   term.And(in.exists, obj.cutOff),",
		"When:   term.And(in.exists, term.And(obj.cutOff, term.Const(term.Bool, boolBit(b.most > 0)))),", "-run=^TestNestedInputsMatchGo$ ./internal/symex"},
	{"the last pointers of a tree never lead back into it", "internal/symex/nest.go",
		"return in.limitOn(ptr.Elem())",
		"elem = ptr.Elem()", "-run=^TestRulesThatSomeTreeBreaks$ ./prove"},

	// Pointers inside other inputs.
	{"a pointer into another input is missed if it is only compared", "internal/symex/inner.go",
		"return l.compared[p.name] || changesP",
		"return changesP", "-run=^TestPointersInsideOtherInputsDoWhatGoDoes$ ./internal/symex"},
	{"a pointer into another input is missed if only the other changes", "internal/symex/inner.go",
		"changesP && (reads || changes) || changes && usesP",
		"changesP && (reads || changes) || changes && usesP && changesP", "-run=^TestPointersInsideOtherInputsDoWhatGoDoes$ ./internal/symex"},
	{"a pointer to an array never points at elements in a row", "internal/symex/inner.go",
		"if !ok || !tells || isZeroSize(array) {",
		"if !ok || !tells || !isZeroSize(array) {", "-run=^TestAPointerToAnArrayMayPointAtElementsInARow$ ./prove"},
	{"a pointer to an array never points at part of a longer array", "internal/symex/inner.go",
		"return u.Len() > run.Len() && sameVariables(u.Elem(), run.Elem()) || hasLongerArray(u.Elem(), run)",
		"return hasLongerArray(u.Elem(), run)", "-run=^TestAPointerToAnArrayMayPointAtElementsInARow$ ./prove"},
	{"a pointer to an array never points at elements outside the inputs", "internal/symex/inner.go",
		"in.refuseRun(p, r, true)",
		"in.refuseRun(p, r, false)", "-run=^TestAPointerToAnArrayMayPointAtElementsInARow$ ./prove"},
	{"the elements of a slice outside the inputs aren't taken for elements", "internal/symex/inner.go",
		"s.found[before].isElement = true",
		"s.found[before].isElement = false", "-run=^TestAPointerToAnArrayMayPointAtElementsInARow$ ./prove"},
	{"a pointer never points inside what only it leads to", "internal/symex/inner.go",
		"if i := slices.Index(r.under, p.name); i >= 0 && i < len(r.under)-1 {",
		"if i := slices.Index(r.under, p.name); i >= 0 && i < len(r.under)-2 {", "-run=^TestAPointerMayPointInsideWhatOnlyItLeadsTo$ ./prove"},
	{"what leads to an input isn't noted", "internal/symex/value.go",
		"in.making = append(in.making, name)",
		"in.making = append(in.making[:0], name)", "-run=^TestAPointerMayPointInsideWhatOnlyItLeadsTo$ ./prove"},
	{"a pointer into another input may be nil too", "internal/symex/value.go",
		"term.Implies(term.Not(p.inside.is(0)), in.exists)",
		"term.True()", "-run=^TestRulesThatHoldWhereverAnInputPoints$ ./prove"},
	{"a pointer into a slice doesn't count as sharing it", "internal/symex/append.go",
		"tg.obj.touched.writes(tg) // so",
		"_ = tg // so", "-run=^TestAppend ./prove"},
	{"a package-level variable that an input changes on one path is forgotten", "internal/symex/memory.go",
		"v, known = obj.fixed, true",
		"known = false", "-run=^TestPointersInsideOtherInputsDoWhatGoDoes$ ./internal/symex"},
	{"a table is read as it was before an input changed it", "internal/symex/memory.go",
		"p.table != nil && !changed {",
		"p.table != nil && (changed || !changed) {", "-run=^TestAnInputMayPointAtAPackageLevelVariable$ ./prove"},
	{"a counterexample may point at a package-level variable", "internal/verdict/verdict.go",
		"site := firing(q.tr.Elsewhere, model); site != nil",
		"site := firing(q.tr.Elsewhere, model); site != nil && false", "-run=^TestAnInputMayPointAtAPackageLevelVariable$ ./prove"},

	// Text.
	{"only letters with the same lower case match", "internal/symex/fold.go",
		"newRuneMap(leastFolded)",
		"newRuneMap(unicode.ToLower)", "-run=^TestCaseOfEveryRuneIsAsInGo$ ./internal/symex"},
	{"the case of a letter depends on the wrong bit", "internal/symex/fold.go",
		"runeMap{bit: bit, low",
		"runeMap{bit: max(bit, 1), low", "-run=^TestCaseOfEveryRuneIsAsInGo$ ./internal/symex"},
	{"a space of two bytes stays at the end", "internal/symex/fold.go",
		"w <= min(3, i); w++",
		"w <= 1; w++", "-run=^TestCaseAndSpaces ./internal/symex"},
	{"text matches what it is the start of", "internal/symex/fold.go",
		"same := term.Eq(a.len, b.len)",
		"same := term.True()", "-run=^TestRulesThatSomeTextBreaks$ ./prove"},
	{"what is past the end of a text is trimmed", "internal/symex/fold.go",
		"term.And(t.reaches(i+w), t.spaceAt(i, w))",
		"t.spaceAt(i, w)", "-run=^TestCaseAndSpaces ./internal/symex"},
	{"a call is blamed for work that it didn't do", "internal/verdict/hardest.go",
		"work[name] > total/2",
		"work[name] > 0", "-run=^TestHardestCall ./internal/verdict"},
	{"what the library can't do is blamed on the call that ended last", "internal/symex/calls.go",
		"ok && e.By == nil {",
		"ok {", "-run=^TestMessagesNameTheLine ./prove"},
	{"a limit in the library forgets which call led there", "internal/symex/symex.go",
		"sites[i].By = t.calling",
		"_ = i", "-run=^TestMessagesNameTheLine ./prove"},
	{"a vendored module's line is taken for the user's", "internal/verdict/line.go",
		"return dir == \"vendor\" || ",
		"return ", "-run=^TestUnsupportedCodeIsShown ./internal/verdict"},

	// reflect.DeepEqual.
	{"a nil slice is the same as an empty one", "internal/symex/deep.go",
		"term.Eq(a.array.isNil, b.array.isNil)",
		"term.True()", "-run=^TestDeepEqualIsAsInGo$ ./internal/symex"},
	{"slices that start in one array are the same", "internal/symex/deep.go",
		"all(tg.when, b.array.whenAt(tg), term.Eq(a.off, b.off))",
		"all(tg.when, b.array.whenAt(tg))", "-run=^TestDeepEqualIsAsInGo$ ./internal/symex"},
	{"a map without a key has the zero value for it", "internal/symex/deep.go",
		"term.And(found, sameVal)",
		"sameVal", "-run=^TestDeepEqualIsAsInGo$ ./internal/symex"},
	{"values of different types with one underlying type are the same", "internal/symex/deep.go",
		"case types.Identical(h.typ, other.typ):",
		"case types.Identical(h.typ.Underlying(), other.typ.Underlying()):", "-run=^TestDeepEqualIsAsInGo$ ./internal/symex"},
	{"pointers inside others are always the same", "internal/symex/deep.go",
		"|| d.isWithin(to, other)",
		"|| len(d.within) > 0", "-run=^TestDeepEqualIsAsInGo$ ./internal/symex"},

	// prove.Check.
	{"a failed check is forgotten", "internal/symex/check.go",
		"ex.out.panics = append(ex.out.panics, site)",
		"_ = site", "-run=Check ./prove"},
	{"a check that a recover can hide is allowed", "internal/symex/check.go",
		"if ex.t.defers > 0 {",
		"if ex.t.defers > 99 {", "-run=Check ./prove"},
	{"a check in code that is skipped is missed", "internal/symex/check.go",
		"sites = append(sites, Site{When: term.False(), Pos: position(in, call.Pos())})",
		"_ = sites", "-run=Check ./prove"},
	{"a check in a less function is missed", "internal/symex/check.go",
		"if ex.t.guessing != \"\" {",
		"if false {", "-run=Check ./prove"},
	{"a check that no input gets to passes", "internal/verdict/check.go",
		"if !found {",
		"if !found && len(order) == 0 {", "-run=Check ./prove"},

	// Whether anything else still uses an array that append writes to.
	{"an array that a range over a map leads to isn't in use", "internal/symex/live.go",
		"return []value{v.ref}",
		"return nil", "-run=^TestAppendTo ./prove"},
	{"append never leaves spare room in a slice that may have been nil", "internal/symex/append.go",
		"copied.capIsMin = term.Not(copied.array.isNil)",
		"copied.capIsMin = term.False()", "-run=^TestAppendAfterAppendingNothing ./prove"},
	{"an array that only a panic holds isn't in use", "internal/symex/live.go",
		"if f.ex.stoppable != nil {",
		"if false {", "-run=^TestAppendTo ./prove"},

	// Making room in a bytes.Buffer, and appending to a field.
	{"the spare room in a buffer holds zeros", "internal/symex/library.go",
		"ex.t.unknownOf(\"spare\", term.BV(8))",
		"term.Const(term.BV(8), 0)", "-run=^TestSpareRoomInABuffer$ ./prove"},
	{"what is unread in a buffer never moves", "internal/symex/library.go",
		"ex.fn.Name() == \"grow\" || ex.shared(c.n, in, buf, at, nil) {",
		"ex.fn.Name() == \"grow\" {", "-run=^TestSpareRoomInABuffer$ ./prove"},
	{"two buffers are compared by what is hidden in them", "internal/symex/deep.go",
		"isBuffer(typ) {",
		"isBuffer(typ) && d.pos == 0 {", "-run=^TestSpareRoomInABuffer$ ./prove"},
	{"a type made from a buffer isn't one", "internal/symex/library.go",
		"s, ok := typ.Underlying().(*types.Struct)\n\treturn ok && s.NumFields()",
		"s, ok := typ.Underlying().(*types.Struct)\n\treturn ok && typ.String() == \"bytes.Buffer\" && s.NumFields()", "-run=^TestSpareRoomInABuffer$ ./prove"},
	{"Grow keeps what has been read from a buffer", "internal/symex/library.go",
		"ex.fn.Name() == \"grow\" || ",
		"", "-run=^TestUnreadingAfterGrow$ ./prove"},
	{"fmt.Fprint never gives Write a nil slice", "internal/symex/format.go",
		"if isEmpty.IsFalse() {",
		"if true {", "-run=^TestWrongRulesAboutBuffers$ ./prove"},
	{"a field that may be written to is taken to be", "internal/symex/memory.go",
		"if p == nil || p.table != nil || len(p.targets) != 1 || !p.targets[0].when.IsTrue() {",
		"if p == nil || p.table != nil || len(p.targets) == 0 {", "-run=^TestAppendingToAField$ ./prove"},
	{"a Write method may keep what fmt.Fprint gives it", "internal/symex/format.go",
		"if keeps(c.n.mem, result, given.array) {",
		"if keeps(c.n.mem, result, given.array) && false {", "-run=^TestWrongRulesAboutBuffers$ ./prove"},
	{"append in a Write method takes what fmt.Fprint gives it to be done with", "internal/symex/format.go",
		"given.array.targets[0].obj.lent = true",
		"given.array.targets[0].obj.lent = false", "-run=^TestWriterThatKeepsWhatItAppendsTo$ ./prove"},
	{"U+FFFD is found only where it is written", "internal/symex/library.go",
		"if r.Kind() != term.KindConst || r.Value() == utf8.RuneError {",
		"if r.Kind() != term.KindConst {", "-run=^TestSearchingForARune$ ./prove"},
	{"text that isn't ASCII is searched for a character byte by byte", "internal/symex/library.go",
		"ok && isASCII(text) {",
		"ok && (isASCII(text) || true) {", "-run=^TestSearchingForARune$ ./prove"},

	{"code in a loop with two ways in never runs", "internal/symex/unfold.go",
		"if len(u.order) < len(made) {",
		"if false {", "-run=^TestLoopWithTwoWaysIn ./prove"},

	// Variables from outside the property.
	{"a row is read after its table has changed", "internal/symex/literal.go",
		"return !comesBefore(step, user)",
		"return false", "-run=^TestARowReadBeforeItsTableChanges ./prove"},
	{"pointers from a table differ each time it is read", "internal/symex/literal.go",
		"done[step] = true",
		"_ = step", "-run=^TestPointersFromOneTable ./prove"},
	{"a closure called to make a row changes nothing", "internal/symex/literal.go",
		"if keepsState(n, steps) {",
		"if keepsState(n, steps) && n == nil {", "-run=^TestARowMadeByAClosure ./prove"},
	{"what an outside value leads to never changes", "internal/symex/literal.go",
		"if _, ok := n.mem[obj]; ok ||",
		"if _, ok := n.mem[obj]; ok && n == nil ||", "-run=^TestValuesFromOutside ./prove"},
	{"a closure never changes a struct from outside it", "internal/symex/uses.go",
		"if bound == v && !u.readOnly(fn.FreeVars[i]) {",
		"if bound == v && !u.readOnly(fn.FreeVars[i]) && v == nil {", "-run=^TestValuesFromOutside ./prove"},
	{"a variable is read after changes that come later", "internal/symex/literal.go",
		"if reads && (isCall",
		"if reads && !reads && (isCall", "-run=^TestValuesFromOutside ./prove"},

	{"a subtest's function is only run once", "internal/symex/subtest.go",
		"if only != nil {",
		"if only != nil && v == nil {", "-run=^TestOnlyRowsThat ./prove"},
	{"a repeat of a subtest's name has no number", "internal/symex/subtest.go",
		"i >= 0 && isNumber(test[i+1:])",
		"i < 0 && isNumber(test[i+1:])", "-run=^TestOnlyRowsThat ./prove"},
	{"a space stays one in the name of a subtest", "internal/symex/subtest.go",
		"case slices.Contains(nameSpaces, r):",
		"case r != ' ' && slices.Contains(nameSpaces, r):", "-run=^TestOnlyRowsThat ./prove"},

	// The span of numbers that a term can be in.
	{"a sum that wraps round keeps its span", "internal/symex/span.go",
		"(a.high < 0) == (b.high < 0) && (high < 0) != (a.high < 0) {",
		"false {", "-run=^(TestProofSpanOfASum|TestNothingIsKnownOfASumThatMayNotFitIn64Bits) ./internal/symex"},

	// What the linker and the names of inputs can change.
	{"a variable that the linker sets keeps its first value", "internal/symex/shared.go",
		`s.Key == "-ldflags" && strings.Contains(s.Value, name+"=")`,
		`s.Key == "-ldflags" && strings.Contains(s.Value, name+"==")`, "-run=^TestFindsVariablesThatTheLinkerSets$ ./internal/symex"},
	{"a parameter's name can clash with whether another is nil", "internal/symex/value.go",
		`IsNil: in.variable(name+" is nil", term.Bool)}
	exists, same := in.exists, term.False()`,
		`IsNil: in.variable(name+"==nil", term.Bool)}
	exists, same := in.exists, term.False()`, "-run=CalledNil ./prove"},

	// Finding the source of a property.
	{"a proof is taken for an earlier one", "internal/locate/locate.go",
		"if isFile(start.Filename, at.File) && start.Line <= at.Line && at.Line <= end.Line {",
		"if isFile(start.Filename, at.File) || at.Line <= end.Line {", "-run=ProofIsNot|IsNotTaken ./prove"},
	{"a test built with -race is proved without it", "internal/locate/build.go",
		`case "-race", "-msan", "-asan":`,
		`case "-msan", "-asan":`, "-run=^TestLoadsTheFilesTheTestWasBuiltWith$ ./internal/locate"},

	// Bit-blasting formulas into clauses.
	{"mux picks the wrong one of two opposites", "internal/solve/solve.go",
		"return b.xor(c, y)",
		"return b.xor(c, x)", "-run=^TestGate ./internal/solve"},
	{"and rules out both inputs true", "internal/solve/solve.go",
		"b.s.AddClause(g, x.Not(), y.Not()) // x and y imply g",
		"b.s.AddClause(g.Not(), x.Not(), y.Not())", "-run=^TestGateIsWhatItsClausesSay$ ./internal/solve"},
	{"signed less-than flips one sign bit", "internal/solve/solve.go",
		"xs[top], ys[top] = xs[top].Not(), ys[top].Not()",
		"xs[top] = xs[top].Not()", "-run=^TestAgreesWithEval$ ./internal/solve"},
	{"unsigned less-than is less-or-equal", "internal/solve/solve.go",
		"carry := b.high\n",
		"carry := b.low()\n", "-run=^TestAbsFixedPropertyIsProved$ ./internal/solve"},
	{"a carry isn't always worked out", "internal/solve/solve.go",
		"{{x, y}, {x, z}, {y, z}}",
		"{{x, y}, {x, z}}", "-run=^TestGate ./internal/solve"},
	{"and of what rules out one input is that ruling", "internal/solve/solve.go",
		"	}\n	return y, true",
		"	}\n	return x, true", "-run=^TestGateOnAGate ./internal/solve"},
	{"xor with one input again gives that input", "internal/solve/solve.go",
		"made.x == in.y:\n			return made.y",
		"made.x == in.y:\n			return made.x", "-run=^TestGateOnAGate ./internal/solve"},
	{"a carry of a carry ignores that one is negated", "internal/solve/solve.go",
		"made.has(in[(i+1)%3], l.IsNeg())",
		"made.has(in[(i+1)%3], false)", "-run=^TestGateOnAGate ./internal/solve"},
	{"an and gate that is false has true inputs", "internal/solve/solve.go",
		`made.op == "and" && !l.IsNeg()`,
		`made.op == "and"`, "-run=^TestGateOnAGate ./internal/solve"},
	{"a question is answered as if it asserts what earlier ones did", "internal/solve/questions.go",
		"return !asserted[f] }",
		"return false }", "-run=^TestQuestionsGetTheAnswerThatEachWouldAlone$ ./internal/solve"},
	{"an and that is false has only false parts", "internal/solve/questions.go",
		"k == term.KindAnd && !f.isFalse",
		"k == term.KindAnd", "-run=^TestQuestionsStartFrom ./internal/solve"},
	{"multiplying drops the top bit", "internal/solve/solve.go",
		"for j := i; j < n; j++ {",
		"for j := i; j < n-1; j++ {", "-run=^TestMultiplicationWraps$ ./internal/solve"},

	// The SAT solver.
	{"propagation treats unassigned literals as false", "internal/sat/sat.go",
		"s.assign[l] != lFalse {",
		"s.assign[l] == lTrue {", "-run=^TestAgainstBruteForce$ ./internal/sat"},
	{"learnt clauses lose literals from earlier levels", "internal/sat/sat.go",
		"learnt = append(learnt, q)",
		"_ = q", "-run=^TestProofAClauseOfKnownVariablesIsKeptAsGiven$ ./internal/sat"},
	{"a solver that ran out of time relies on what it left unfinished", "internal/sat/sat.go",
		"if !s.late {",
		"if true {", "-run=^TestSolverThatIsLateStaysLate$ ./internal/sat"},

	// The checker of unsatisfiable answers.
	{"a lemma follows from itself", "internal/refute/refute.go",
		"if id >= limit {",
		"if id > limit {", "./internal/refute"},
	{"every lemma follows", "internal/refute/refute.go",
		"return conflict != none",
		"return true", "-run=^TestALemmaThatDoesNotFollowIsAFlaw$ ./internal/refute"},
	{"a hint may be the lemma itself", "internal/refute/refute.go",
		"if conflict != none || id >= limit {",
		"if conflict != none || id > limit {", "-run=^TestHintsThatAreWrongMakeNoDifference$ ./internal/refute"},
	{"a clause with one literal left contradicts", "internal/refute/refute.go",
		"case 1:\n\t\t\tk.makeTrue(last, id, &set)",
		"case 1:\n\t\t\tconflict = id\n\t\t\tk.makeTrue(last, id, &set)", "-run=^TestHintsThatAreWrongMakeNoDifference$ ./internal/refute"},
	{"answers to many questions aren't checked", "internal/solve/questions.go",
		"if len(r.ruledOut) > 0 && !",
		"if len(r.ruledOut) < 0 && !", "-run=^TestAnAnswerThatIsWrongDoesNotCheck$ ./internal/solve"},
	{"a literal that can't be true rules out every answer", "internal/sat/sat.go",
		"return s.value(l) == lFalse }) {",
		"return s.value(l) == lFalse }) {\n\t\t\ts.unsat = true", "-run=^TestSolvingForOneLiteralAtATime$ ./internal/refute"},
	{"a loop ends after more rounds than an input is long", "internal/symex/reach.go",
		"n.reach.Kind() != term.KindConst && !ex.canHappen(n)",
		"n.reach.Kind() != term.KindConst", "-run=^TestLoopsThatGoRoundMoreOftenThanAnInputIsLong$ ./prove"},
	{"unsupported code that some input reaches is skipped", "internal/symex/reach.go",
		"if e.mayHappen || !solve.IsImpossible(ex.t.opts.Deadline, ex.arriving(n)...) {",
		"if e.mayHappen || ex.arriving(n) == nil {", "-run=^TestUnsupportedCodeThatSomeInputReaches$ ./prove"},
	{"skipping unsupported code forgets the panics before it", "internal/symex/reach.go",
		"\t\tex.out = out\n",
		"\t\t_ = out\n", "-run=^TestRestOfCodeBesideAFunctionThatNoInputReaches$ ./prove"},
	{"a race before unsupported code isn't named", "internal/symex/reach.go",
		"e.Race = ex.raceSoFar()",
		"e.Race = nil", "-run=^TestRaceBeforeUnsupportedCodeIsNamed$ ./prove"},
	{"a race that can't happen is named", "internal/symex/reach.go",
		"conds := []*term.Term{ex.t.covered, s.When, ex.out.assume}",
		"conds := []*term.Term{ex.t.covered, ex.out.assume}", "-run=^TestUnsupportedCodeWithNoRaceBeforeItIsNamed$ ./prove"},
	{"storing a list stores more than its length", "internal/symex/memory.go",
		"tg.part(int(at), term.Ult(term.Int(64, int64(i)), count))",
		"tg.part(int(at), term.True())", "-run=^TestTextWrittenAfterMore$ ./prove"},
	{"a refutation there is no time to read is accepted", "internal/refute/refute.go",
		"if k == nil {\n\t\treturn ErrLate",
		"if k == nil {\n\t\treturn nil", "-run=^TestRefutationThatThereIsNoTimeToCheckIsNotAccepted$ ./internal/refute"},

	// The log.
	{"code that redirects the log is ignored", "internal/symex/log.go",
		"if by := redirectsLog(c.callee.Pkg); by != \"\" {",
		"if by := redirectsLog(c.callee.Pkg); by == \"nothing\" {", "-run=^TestLogThatCodeMayReadIsUnsupported$ ./internal/symex"},
	{"log.SetOutput may be given any writer", "internal/symex/log.go",
		"return to.X.Type().String() == \"*os.File\"",
		"return to.X != nil", "-run=^TestLogThatCodeMayReadIsUnsupported$ ./internal/symex"},
	{"io.Discard may be changed", "internal/symex/log.go",
		"g.String() == \"io.Discard\" && isNeverSet(g)",
		"g.String() == \"io.Discard\"", "-run=^TestLogThatCodeMayReadIsUnsupported$ ./internal/symex"},
	{"the log prints anything", "internal/symex/log.go",
		"ex.printsQuietly(c.n, c.name, arg, c.pos())",
		"_ = arg", "-run=^TestLogThatMatters$ ./prove"},
	{"the log reads nothing", "internal/symex/log.go",
		"c.n.mem.used(target{when: term.True(), obj: obj}, reads)",
		"_ = obj", "-run=^TestLogReadsWhatGoroutinesMayChange$ ./prove"},
	{"log.Fatal is ignored", "internal/symex/log.go",
		"case \"Fatal\":\n\t\tex.limitAt(c.n, term.True(), Site{",
		"case \"Fatal\":\n\t\tex.limitAt(c.n, term.False(), Site{", "-run=^TestLogThatMatters$ ./prove"},
	{"log.Panic doesn't panic", "internal/symex/log.go",
		"ex.panicWith(c.n, term.True(), c.pos(), c.name+\" is called\", with)",
		"ex.panicWith(c.n, term.False(), c.pos(), c.name+\" is called\", with)", "-run=^TestLogThatMatters$ ./prove"},
	{"a recheck fills the log", "internal/verdict/hush.go",
		"log.SetOutput(nowhere{})",
		"_ = nowhere{}", "-run=^TestRecheckWritesNothingToTheLog$ ./prove"},

	// The limit on memory.
	{"garbage counts as memory in use", "internal/heap/heap.go",
		"full := inUse() >= limit/4*3",
		"full := true", "-run=^TestGarbageDoesNotCount$ ./internal/heap"},

	// Rechecking proofs by running them.
	{"int16 inputs aren't rechecked", "internal/verdict/recheck.go",
		"case reflect.Int8, reflect.Uint8, reflect.Int16, reflect.Uint16:",
		"case reflect.Int8, reflect.Uint8, reflect.Uint16:", "-run=^TestProofIsRunOnEveryNegativeInputToo$ ./internal/verdict"},
	{"a recheck that returns false passes", "internal/verdict/recheck.go",
		"case !returned:",
		"case !returned && prop.IsNil():", "-run=^TestProofThatRunningTheCodeOnEveryInputContradictsIsAnInternalError$ ./internal/verdict"},
	{"a proof about wide inputs isn't rechecked", "internal/verdict/small.go",
		"if why := disagreement(prop, args); why != \"\" {",
		"if why := disagreement(prop, args); why == \"never\" {", "-run=^TestWrongProofsAreCaughtByRunningThemOnSmallInputs$ ./internal/verdict"},
	{"a recheck never uses the code's own numbers", "internal/verdict/small.go",
		"!v.Sort().IsBool() && len(used) > 0",
		"!v.Sort().IsBool() && len(used) < 0", "-run=^TestNumbersThatTheCodeUsesAreTried$ ./internal/verdict"},
	{"a recheck never starts from what Given allows", "internal/verdict/small.go",
		"case n%2 == 0 && len(known) > 0:",
		"case n%2 == 2 && len(known) > 0:", "-run=^TestInputsLikeOneThatGivenAllowsAreTried$ ./internal/verdict"},
	{"a recheck runs inputs that may never finish", "internal/verdict/small.go",
		"if s.limits.EvalAll(s.env)[0] == 1 {",
		"if s.limits.EvalAll(s.env)[0] == 2 {", "-run=^TestInputsThatMayNeverFinishForSomeRowOrChoiceAreNotRun$ ./internal/verdict"},
	{"formulas may rule out what Go does", "internal/verdict/compare.go",
		"if steps.EvalAll(s.env)[did] == 1 ||",
		"if steps.EvalAll(s.env)[did] <= 1 ||", "-run=^TestFormulas ./internal/verdict"},
	{"a recheck never points inside another input", "internal/verdict/small.go",
		"p.Path[0] < s.room[p.Of]",
		"p.Path[0] < 0", "-run=^TestPointersInsideOtherInputsAreTried$ ./internal/verdict"},
	{"conversions extend the wrong sign, in random tests", "internal/symex/symex.go",
		"to.Width(), !isUnsigned(in.X.Type()))",
		"to.Width(), isUnsigned(in.X.Type()))", "-run=^TestNoFalseClaimIsProved$ ./internal/claims -claims.count=240"},
	{"a proof of only short inputs passes after giving up", "internal/verdict/within.go",
		"if v.Outcome != Proved || upTo == 0 {",
		"if v.Outcome != Proved || upTo >= 0 {", "-run=^TestGivingUpSaysHowLongAnInputIsProved$ ./prove"},
	{"a proof of only short text passes after giving up", "internal/verdict/within.go",
		"upTo = v.TextUpTo",
		"upTo = v.UpTo", "-run=^TestGivingUpOnTextSaysHowLongATextIsProved$ ./prove"},
	{"nothing asks whether an input is past a limit", "internal/verdict/verdict.go",
		"term.Or(pastLimit, isBroken))",
		"isBroken)", "-run=^TestInputPastALimitCannotBeProvedAndIsShown$ ./internal/verdict"},
	{"the callers that runtime.Callers finds are all zero", "internal/symex/library.go",
		`ex.t.unknownOf("caller", term.BV(64))`,
		"term.Int(64, 0)", "-run=^TestRuleAboutTheCallStack$ ./prove"},
	{"a table that init fills in can't change later", "internal/symex/uses.go",
		"return isInitOf(instr.Parent(), g.Pkg) && isSettableByInit(g)",
		"return isSettableByInit(g)", "-run=^TestUnsupported$ ./internal/symex"},
	{"a function inside init can't run later", "internal/symex/shared.go",
		"fn.Pkg == pkg && fn.Parent() == nil && ",
		"fn.Pkg == pkg && ", "-run=^TestUnsupported$ ./internal/symex"},
	{"a variable that sync.Once sets is set whether or not Do is called", "internal/symex/once.go",
		"return do.Dominates(at)",
		"return true", "-run=^TestVariablesThatMayNotHoldWhatOnceSets$ ./internal/symex"},
	{"a variable that sync.Once sets is set before Do is called", "internal/symex/once.go",
		"slices.Index(at.Instrs, instr) >",
		"slices.Index(at.Instrs, instr) !=", "-run=^TestVariablesThatMayNotHoldWhatOnceSets$ ./internal/symex"},
	{"a sync.Once has only its last call to Do", "internal/symex/once.go",
		"ok && isFirst && ",
		"(isFirst || !isFirst) && ok && ", "-run=^TestVariablesThatMayNotHoldWhatOnceSets$ ./internal/symex"},
	{"a function that sync.Once calls may set anything", "internal/symex/once.go",
		"if len(s.vars) == 0 || ",
		"if len(s.vars) == 0 || false && ", "-run=^TestVariablesThatMayNotHoldWhatOnceSets$ ./internal/symex"},
	{"nothing can need what sync.Once sets while the package starts", "internal/symex/shared.go",
		"fn == nil || fn.Pkg == nil || fn.Pkg == pkg || ",
		"", "-run=^TestVariablesThatMayNotHoldWhatOnceSets$ ./internal/symex"},
	{"nothing needs what sync.Once sets while an init sets what that reads", "internal/symex/shared.go",
		"isOver := instr != last && ",
		"isOver := ", "-run=^TestSyncOnceThatRunsHalfwayThroughInit$ ./internal/symex"},
	{"another package calls nothing that it is given while the package starts", "internal/symex/shared.go",
		"return !isBasic",
		"return false && !isBasic", "-run=^TestVariablesThatMayNotHoldWhatOnceSets$ ./internal/symex"},
	{"appending to a shared slice always copies it", "internal/symex/shared.go",
		"term.Eq(s.len, s.cap).IsTrue()",
		"term.Eq(s.len, s.len).IsTrue()", "-run=^TestAppendingToASharedSlice ./internal/symex"},
	{"appending nothing to a shared slice copies it", "internal/symex/uses.go",
		"call.Call.Args[1] != v && u.readOnly(call)",
		"call.Call.Args[1] != v", "-run=^TestAppendingToASharedSlice ./internal/symex"},
	{"what init gives the address of an element does nothing with it", "internal/symex/uses.go",
		"case *ssa.UnOp, *ssa.DebugRef:\n\t\t\treturn false\n\t\t}\n\t\treturn true",
		"case *ssa.UnOp, *ssa.DebugRef:\n\t\t\treturn false\n\t\t}\n\t\treturn false", "-run=^TestUnsupported$ ./internal/symex"},
	{"what init sets along with a table can't change later", "internal/symex/shared.go",
		"if !(&uses{",
		"if false && !(&uses{", "-run=^TestUnsupported$ ./internal/symex"},
	{"no character past the known ones can be printed", "internal/symex/quote.go",
		"return term.Ite(isUnsure, ex.t.printable[which], result)",
		"return result", "-run=^TestQuotingCharactersThatMayBePrintable$ ./prove"},
	{"a byte that is no character is quoted as one", "internal/symex/quote.go",
		"choose(term.Not(isValid),",
		"choose(term.False(),", "-run=^TestSprintfWritesWhatGoWrites$ ./internal/symex"},
	{"a regular expression tries the later way first", "internal/symex/regexp.go",
		"follow(in.Out, captures)\n\t\t\tfollow(in.Arg, captures)",
		"follow(in.Arg, captures)\n\t\t\tfollow(in.Out, captures)", "-run=^TestExpressionsMatchWhatGoSaysTheyDo$ ./internal/symex"},
	{"a match may start inside a character", "internal/symex/regexp.go",
		"all(begins[i], m.exist[i], m.isWide(i, w))",
		"all(begins[i], m.exist[i])", "-run=^TestExpressionsMatchWhatGoSaysTheyDo$ ./internal/symex"},
	{"an empty match right after another is replaced too", "internal/symex/regexp.go",
		"replaces := term.Or(ends, isEmpty)\n\t\tmost := i + len(with)*i",
		"replaces := term.Or(ends, isEmpty)\n\t\tif i > 0 {\n\t\t\twriteAt(text, instead, size, term.And(ends, isEmpty), 0, i+len(with)*i)\n\t\t\tsize = term.Ite(term.And(ends, isEmpty), term.Add(size, term.Int(64, int64(len(with)))), size)\n\t\t}\n\t\tmost := i + len(with)*i", "-run=^TestExpressionsMatchWhatGoSaysTheyDo$ ./internal/symex"},
	{"a group that is never tried isn't in the result", "internal/symex/regexp.go",
		"make([]*term.Term, 2+2*groups)",
		"make([]*term.Term, m.prog.NumCap)", "-run=^TestExpressionsMatchWhatGoSaysTheyDo$ ./internal/symex"},
	{"a regular expression made before a property can't change", "internal/symex/literal.go",
		"ok || isExpression(obj)",
		"ok", "-run=^TestExpressionsFromOutsideAPropertyThatChangeFirst$ ./prove"},
	{"a nil regular expression can be used", "internal/symex/regexp.go",
		"ex.panicAt(c.n, p.isNil, c.pos(), \"nil pointer dereference\")",
		"", "-run=^TestRegularExpressionsThatSomeTextBreaks$ ./prove"},
	{"no input can be a regular expression that the code uses", "internal/symex/inner.go",
		"if s.seen[at.obj][key] || isZone(at.obj) {",
		"if s.seen[at.obj][key] || isZone(at.obj) || isExpression(at.obj) {", "-run=^TestInputsThatMayHoldAnExpression$ ./prove"},
	{"a regular expression can be copied", "internal/symex/append.go",
		"if isExpression(tg.obj) {",
		"if false {", "-run=^TestExpressionsThatMayChange$ ./internal/symex"},
	{"a regular expression in a variable can't change", "internal/symex/shared.go",
		"tg.obj.fixed == nil || isExpression(tg.obj)",
		"tg.obj.fixed == nil", "-run=^TestExpressionsThatMayChange$ ./internal/symex"},
	{"text that is left out isn't mentioned", "internal/verdict/verdict.go",
		"proved.TextUpTo = q.tr.MaxTextLength",
		"proved.TextUpTo = 0", "-run=^TestMaxTextLength ./prove"},
	{"MaxTextLength hides that slices may be longer", "internal/verdict/verdict.go",
		"longOther = term.And(longOther, term.Not(longText))",
		"longOther = term.False()", "-run=^TestMaxTextLength ./prove"},
	{"longer text than is covered is not counted as too long", "internal/symex/value.go",
		"term.Sgt(length, term.Int(64, int64(b.most))), b.most, b.ofText",
		"term.Sgt(length, term.Int(64, int64(max(b.most, in.maxLength)))), b.most, b.ofText", "-run=^TestMaxTextLength ./prove"},
	{"Given skips inputs outside a recheck too", "prove/prove.go",
		"if !cond && verdict.Rechecking() {",
		"if !cond {", "-run=^TestGivenCalledOutsideAProofDoesNothingEvenWhileOneIsRunning$ ./internal/verdict"},

	// Running proofs for coverage.
	{"a run for coverage that returns false passes", "internal/verdict/coverage.go",
		"case !returned:",
		"case !returned && prop.IsNil():", "-run=^TestProofThatARunForCoverageContradictsIsAnInternalError$ ./internal/verdict"},
	{"coverage forgets when a function is called", "internal/symex/arrive.go",
		"a.called = term.And(before, ex.survives(n))",
		"a.called = before", "-run=^TestCoverage ./prove"},
	{"coverage leaves out branches with no block", "internal/symex/arrive.go",
		"a.add(ex, way{n.block, ifTrue}, term.And(reached, cond))",
		"_ = cond", "-run=^TestCoverage ./prove"},

	{"a map literal sets its entries in order", "internal/symex/map.go",
		"return term.And(here, ex.t.unknown(\"order\"))", "return here", "-run=^TestWhichOfTwoEqualKeys ./prove"},

	{"%T writes the name of a generic type as Go code does", "internal/symex/format.go",
		"t.TypeArgs().Len() > 0 || t.Obj().Parent() == nil",
		"t.Obj().Parent() == nil", "-run=^TestTypeNames ./prove"},
	{"%T writes the name of a type inside a generic function without its type arguments", "internal/symex/format.go",
		"t.TypeArgs().Len() > 0 || t.Obj().Parent() == nil",
		"t.TypeArgs().Len() > 0", "-run=^TestTypeNames ./prove"},

	// Goroutines.
	{"a goroutine can read what another changes", "internal/symex/threads.go",
		"\t\treturn later != reads && later != looks\n",
		"\t\treturn false\n", "-run=^TestEveryUseOfAVariableIsNoticed$ ./internal/symex"},
	{"a goroutine can change what another reads", "internal/symex/threads.go",
		"\tcase writes, swaps:\n\t\treturn true\n",
		"\tcase writes, swaps:\n\t\treturn later == writes\n", "-run=^TestEveryUseOfAVariableIsNoticed$ ./internal/symex"},
	{"goroutines can use parts of one variable", "internal/symex/threads.go",
		"slices.Equal(a.path[:shared], b.path[:shared])",
		"slices.Equal(a.path[:shared], b.path)", "-run=^TestEveryUseOfAVariableIsNoticed$ ./internal/symex"},
	{"Done covers what the goroutine does after it", "internal/symex/threads.go",
		"later.after = max(r.after, ended.after)",
		"later.after = len(r.uses)", "-run=^TestGoroutinesAreCoveredInEveryOrder$ ./internal/symex"},
	{"waiting for some goroutines waits for all", "internal/symex/threads.go",
		"r.when = term.And(r.when, term.Not(ended.when))",
		"r.when = term.False()", "-run=^TestGoroutinesAreCoveredInEveryOrder$ ./internal/symex"},
	{"a goroutine may be left running", "internal/symex/threads.go",
		"When:   term.And(r.when, term.Not(term.Or(anyFires(o.panics), anyFires(o.limits)))),",
		"When:   term.False(),", "-run=^TestGoroutinesThatMayGoWrong$ ./prove"},
	{"what a goroutine waited for is over for the code around it", "internal/symex/threads.go",
		"after.running = slices.Concat(outer.running,",
		"after.running = slices.Concat(outer.running[:0],", "-run=^TestGoroutinesAreCoveredInEveryOrder$ ./internal/symex"},
	{"append takes spare capacity that goroutines share", "internal/symex/append.go",
		"used[tg.obj] || n.mem.threads() != nil && n.mem.mayBeInUse(tg.obj)",
		"used[tg.obj]", "-run=^TestGoroutinesThatMayGoWrong$ ./prove"},
	{"append forgets that elements may point at each other", "internal/symex/append.go",
		"n.mem.without(replaced), elems...)",
		"n.mem.without(replaced))", "-run=^TestAppendToASliceThatItsElementsPointInto$ ./prove"},
	{"the first goroutine started fails first", "internal/symex/group.go",
		"replaces = term.Or(replaces, ex.t.unknown(\"fails first\"))",
		"_ = both", "-run=^TestGoroutinesAreCoveredInEveryOrder$ ./internal/symex"},
	{"a panic in a goroutine is forgotten", "internal/symex/threads.go",
		"panics, limits := slices.Clone(ex.out.panics[first:]),",
		"panics, limits := []Site(nil),", "-run=^TestGoroutinesThatMayGoWrong$ ./prove"},
	{"a group's context never ends", "internal/symex/group.go",
		"over = term.Or(over, ex.t.unknown(\"is over\"))",
		"_ = 0", "-run=^TestContextOfAGroupMayEndAtAnyTime$ ./prove"},
	{"a WaitGroup can count to any number", "internal/symex/group.go",
		"term.Not(term.Eq(sum, term.SignExt(term.Trunc(sum, 32), 64)))",
		"term.False()", "-run=^TestGoroutinesThatMayGoWrong$ ./prove"},
	{"a goroutine that reads a table goes unnoticed", "internal/symex/memory.go",
		"m.used(target{when: term.True(), obj: p.tableObject()}, reads)",
		"_ = 0", "-run=^TestGoroutinesThatUsePointersInsideOtherInputs$ ./prove"},
	{"any goroutine can add to a group with a limit", "internal/symex/group.go",
		"if v.watch.limits[tg.obj].by != v.current() {",
		"if v.watch.limits[tg.obj].by != v.current() && false {", "-run=^TestGoroutinesAreCoveredInEveryOrder$ ./internal/symex"},
	{"a copy of a group has no limit", "internal/symex/group.go",
		"if !c.n.mem.threads().watch.limits[tg.obj].group.sameVariable(group) {",
		"if false {", "-run=^TestGoroutinesThatMayGoWrong$ ./prove"},
	{"a goroutine can wait for itself", "internal/symex/group.go",
		"term.Not(term.Eq(c.n.mem.peek(at).(*term.Term), term.Int(64, 0)))",
		"term.False()", "-run=^TestGoroutinesAreCoveredInEveryOrder$ ./internal/symex"},

	// Mocks and mutexes.
	{"any type's String method is taken to change nothing, as time.Time's does", "internal/symex/quiet.go",
		`method.Pkg().Path() == "time" && fn.Signature.Recv() != nil`,
		`fn.Signature.Recv() != nil`, "-run=^TestUsesOfMocksThatAreNotSupported$ ./prove"},
	{"a mock takes any function for a matching one", "internal/symex/mocks.go",
		"term.Or(accepts, term.And(when, ex.asked(",
		"term.Or(accepts, term.Or(when, ex.asked(", "-run=^TestMocksDoWhatTestifyDoes$ ./prove"},
	{"a mock ignores that an argument is mock.Anything", "internal/symex/mocks.go",
		"isAny := term.Or(d.sameHeld(looks, plain, anything), d.sameHeld(looks, got, anything))",
		"isAny := d.sameHeld(looks, plain, anything)", "-run=^TestMocksDoWhatTestifyDoes$ ./prove"},
	{"a mock ignores arguments that are missing", "internal/symex/mocks.go",
		"for i := range max(len(want), len(got)) {",
		"for i := range min(len(want), len(got)) {", "-run=^TestCodeThatUsesAMockWrongly$ ./prove"},
	{"a mock lets AnythingOfType be given nil", "internal/symex/mocks.go",
		"ex.panicAt(n, term.And(h.when, got.isNil), c.pos(),",
		"ex.panicAt(n, term.False(), c.pos(),", "-run=^TestCodeThatUsesAMock ./prove"},
	{"a mock's failure is a function", "internal/symex/mocks.go",
		"if ok && h.typ != mockFailure &&",
		"if ok &&", "-run=^TestCodeThatUsesAMock$ ./prove"},
	{"a mock prints any argument quietly", "internal/symex/mocks.go",
		"\t\t\tuser.printsQuietly(c.n, \"a mock\", printed(arg.(*interfaceVal)), userPos)\n",
		"\t\t\t_, _, _ = arg, user, userPos\n", "-run=^TestUsesOfMocks ./prove"},
	{"a mock's failure is never a string", "internal/symex/defer.go",
		"if _, ok := x.of(mockFailure); ok &&",
		"if _, ok := x.of(mockFailure); false && ok &&", "-run=^TestUsesOfMocks ./prove"},
	{"a locked mutex can be locked", "internal/symex/mutex.go",
		"\tex.limitAt(n, inTheWay, Site{",
		"\tex.limitAt(n, term.False(), Site{", "-run=^TestGoroutinesThatMayGoWrong$ ./prove"},
	{"a mutex can be locked while goroutines take turns", "internal/symex/mutex.go",
		"\tex.limitAt(n, others, Site{",
		"\tex.limitAt(n, term.False(), Site{", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"a swap always happens", "internal/symex/mutex.go",
		"isSame := term.Eq(was, arg(1))",
		"isSame := term.True()", "-run=^TestAtomicFunctions$ ./prove"},

	// Goroutines that take turns.
	{"only the first order counts", "internal/symex/turns.go",
		"mem[obj] = ite(first, x, y)", "mem[obj] = x", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"a goroutine can have two turns", "internal/symex/turns.go",
		"limit(run.goesTwice(v.watch.contested),", "limit(term.False(),", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"RLock is as good as Lock", "internal/symex/turns.go",
		"(!done.isShared || !got.isShared)", "(!done.isShared || got.isShared)", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"goroutines that are over still wait for their turn", "internal/symex/turns.go",
		"isRunning && !slices.Contains(now.ahead, t)", "isRunning && false || !slices.Contains(now.ahead, t)", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"what others add is forgotten in other orders", "internal/symex/turns.go",
		"limit(th.isOff,", "limit(term.False(),", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"only some that took turns may be waited for", "internal/symex/turns.go",
		"limit(term.And(r.when, isLate),", "limit(term.And(isLate, term.False()),", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"goroutines can wait for each other's mutex", "internal/symex/mutex.go",
		"\t\tex.limitAt(n, now.holds(), Site{", "\t\tex.limitAt(n, term.False(), Site{", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"only the first run of a goroutine locks a mutex", "internal/symex/mutex.go",
		"slices.ContainsFunc(r.runs(), ", "slices.ContainsFunc(r.runs()[:1], ", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"Done can be left out in some orders", "internal/symex/turns.go",
		"range slices.Concat(r.counted, run.counted)", "range run.counted", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"a variable goes back to what it held when the first goroutine started", "internal/symex/turns.go",
		"v != nil {\n\t\t\theld =", "v != nil && held == nil {\n\t\t\theld =", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"no goroutine finds the array of another", "internal/symex/threads.go",
		"older = append(older, pointerTo(known))", "_ = known", "-run=^TestGoroutinesThatTakeTurnsWrongly$ ./prove"},
	{"whatever is put together is a sum", "internal/symex/alike.go",
		"ok && j.kind == kind {", "ok && (j.kind == kind || kind == term.KindAdd) {", "-run=^TestAlikeTellsSumsFromTheRest$ ./internal/symex"},
	{"totals that differ are taken to be the same", "internal/symex/alike.go",
		"al.given(c.b, c.cond, false)}", "al.given(c.b, c.cond, true)}", "-run=^TestAlikeTermsAreEqual$ ./internal/symex"},

	// Whether the test is built from the source that the proof reads.
	{"-overlay is allowed", "internal/locate/build.go",
		`[]string{"overlay", "modfile", "toolexec"}`, `[]string{"modfile", "toolexec"}`, "-run=^TestSettingsThatChangeWhatTheTestIsBuiltFrom$ ./internal/locate"},
	{"source may change after the test is built", "internal/locate/build.go",
		"if file.ModTime().After(b.at) {", "if file.ModTime().Before(time.Time{}) {", "-run=^TestSourceThatTheTestIsNotBuiltFrom$ ./internal/locate"},
	{"only the last -gcflags counts", "internal/locate/build.go",
		`all := flagValues(args, "gcflags")`, "var all []string", "-run=^TestSettingsThatChangeWhatTheTestIsBuiltFrom$ ./internal/locate"},
	{"functions that the compiler replaces are followed", "internal/symex/library.go",
		"case \"crypto/internal/constanttime.boolToUint8\":", "case \"boolToUint8\":", "-run=^TestFunctionsThatTheCompilerReplaces$ ./prove"},
	{"a function is read before its package is in SSA form", "internal/symex/reach.go",
		"if !hasSource(fn) { // asked first", "if false { // asked first", "-run=^TestCallsAreReadOnceTheirPackageIsInSSAForm$ ./internal/symex"},
	{"strings.Compare takes text that is the same to be in order", "internal/symex/string.go",
		"term.Int(64, 0), term.Int(64, 1))\n\treturn", "term.Int(64, 1), term.Int(64, 1))\n\treturn", "-run=^TestComparingText$ ./prove"},
	{"a slice may be shorter than the array it is turned into", "internal/symex/slice.go",
		"ex.panicAt(n, term.Not(fits), pos,", "ex.panicAt(n, term.False(), pos,", "-run=^TestTurningASliceIntoAnArray$ ./prove"},
	{"a slice turned into an array is read before every call", "internal/symex/order.go",
		"isCopy { // the slice", "false && isCopy { // the slice", "-run=^TestPropertyThatDependsOnWhenAVariableIsReadIsNotProved$ ./prove"},
	{"no test is running", "internal/symex/shared.go",
		`if g.String() == "testing.testBinary" {`,
		"if false {", "-run=^TestWhetherATestIsRunning ./prove"},
	{"a function made along with a package-level variable never changes it", "internal/symex/shared.go",
		"if keepsState {",
		"if false && keepsState {", "-run=^TestPackageLevelVariablesThatAreMadeTogether$ ./prove"},
	{"what is made along with a package-level variable never changes it", "internal/symex/shared.go",
		"others = append(others, other)",
		"_ = other", "-run=^TestPackageLevelVariablesThatAreMadeTogether$ ./prove"},
	{"panic(nil) always holds an error", "internal/symex/symex.go",
		"!v.isNil.IsFalse() && !nilPanicHoldsError()", "false && !nilPanicHoldsError()", "-run=^TestPanicWithNil ./internal/symex"},
	{"regexp.MustCompile panics with an error", "internal/symex/regexp.go",
		"ex.panicSaying(c.n, term.True(), c.pos(), err.Error())",
		"ex.panicAt(c.n, term.True(), c.pos(), err.Error())", "-run=^TestLibraryPanicsHoldText$ ./prove"},
	{"errors.As panics with an error", "internal/symex/errors.go",
		"ex.panicSaying(n, term.And(term.Not(err.isNil), p.isNil), in.Pos(), needsPointer)",
		"ex.panicAt(n, term.And(term.Not(err.isNil), p.isNil), in.Pos(), needsPointer)", "-run=^TestLibraryPanicsHoldText$ ./prove"},
}

// part and parts split the bugs between runs that can go at the same time:
// this run tries every parts-th bug, starting at part.
var (
	part  = flag.Int("mutants.part", 0, "which of the parts to run, from 0")
	parts = flag.Int("mutants.parts", 1, "how many parts the bugs are split into")
)

func TestEveryPlantedBugIsCaught(t *testing.T) {
	t.Parallel()
	require.True(t, 0 <= *part && *part < *parts, "-mutants.part must be from 0 to one less than -mutants.parts")
	root, ctx := moduleRoot(t), untilStopped(t)
	env := slices.Clip(append(os.Environ(), ownCache(t)...))
	// Copies are used again, as Go then only compiles what a bug changes.
	copies := make(chan string, runtime.GOMAXPROCS(0))
	for range cap(copies) {
		copies <- copyOf(t, root)
	}
	for i, m := range mutants {
		if i%*parts != *part {
			continue
		}
		t.Run(m.name, func(t *testing.T) {
			t.Parallel()
			dir := <-copies
			t.Cleanup(func() { copies <- dir }) // after plant's, which takes the bug out
			plant(t, dir, m)

			args := append([]string{"test", "-count=1", "-failfast", "-vet=off"}, strings.Fields(m.tests)...)
			cmd := exec.CommandContext(ctx, "go", args...)
			cmd.WaitDelay = time.Second // for what it started itself
			cmd.Dir = dir
			cmd.Env = append(env, "TMPDIR="+t.TempDir()) // for files left by a test that crashes
			out, err := cmd.CombinedOutput()
			require.NoError(t, ctx.Err(), "stopped before the end")
			require.Error(t, err, "no test catches it")
			require.NotRegexp(t, `\[(build|setup) failed\]`, string(out))
		})
	}
}

// untilStopped returns a context that ends if the run is interrupted or about to run out
// of time, so that the test still gets to remove what it made.
func untilStopped(t *testing.T) context.Context {
	t.Helper()
	ctx, stop := signal.NotifyContext(t.Context(), os.Interrupt, syscall.SIGTERM)
	t.Cleanup(stop)
	if deadline, ok := t.Deadline(); ok {
		ctx, stop = context.WithDeadline(ctx, deadline.Add(-20*time.Second))
		t.Cleanup(stop)
	}
	return ctx
}

// ownCache returns the setting that gives the go command a build cache for this run
// alone, which is removed after it. Every bug makes Go compile much of the module
// again, which would add some 2 GB to the user's own cache each time. GitHub's machines
// are thrown away, and their cache starts with Go's library in it, so they use that.
func ownCache(t *testing.T) []string {
	t.Helper()
	if os.Getenv("CI") != "" {
		return nil
	}
	parent, err := os.UserCacheDir()
	require.NoError(t, err)
	const name = "proofs-mutants-*"
	left, err := filepath.Glob(filepath.Join(parent, name)) // by runs that were killed
	require.NoError(t, err)
	for _, dir := range left {
		if info, err := os.Stat(dir); err == nil && time.Since(info.ModTime()) > time.Hour {
			assert.NoError(t, os.RemoveAll(dir))
		}
	}
	dir, err := os.MkdirTemp(parent, name)
	require.NoError(t, err)
	t.Cleanup(func() { assert.NoError(t, os.RemoveAll(dir)) })
	return []string{"GOCACHE=" + dir}
}

// copyOf returns a copy of the module at root.
func copyOf(t *testing.T, root string) string {
	t.Helper()
	dir := t.TempDir()
	entries, err := os.ReadDir(root)
	require.NoError(t, err)
	for _, e := range entries {
		from, to := filepath.Join(root, e.Name()), filepath.Join(dir, e.Name())
		switch {
		case e.Name() == ".git":
		case e.IsDir():
			require.NoError(t, os.CopyFS(to, os.DirFS(from)))
		default:
			src, err := os.ReadFile(from)
			require.NoError(t, err)
			require.NoError(t, os.WriteFile(to, src, 0o600))
		}
	}
	return dir
}

// plant puts m's bug in the copy of the module in dir until the test ends.
func plant(t *testing.T, dir string, m mutant) {
	t.Helper()
	path := filepath.Join(dir, m.file)
	src, err := os.ReadFile(path)
	require.NoError(t, err)
	require.Equal(t, 1, strings.Count(string(src), m.from), "the code the bug replaces is no longer there once")
	require.NoError(t, os.WriteFile(path, []byte(strings.Replace(string(src), m.from, m.to, 1)), 0o600))
	t.Cleanup(func() { assert.NoError(t, os.WriteFile(path, src, 0o600)) })
}

func moduleRoot(t *testing.T) string {
	t.Helper()
	out, err := exec.Command("go", "env", "GOMOD").Output()
	require.NoError(t, err)
	return filepath.Dir(strings.TrimSpace(string(out)))
}
