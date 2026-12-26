// Package symex turns Go functions into formulas by symbolic execution.
//
// Instead of running a function on real numbers, symex steps through its
// code with unknowns. Given
//
//	func Abs(x int) int {
//		if x < 0 {
//			return -x
//		}
//		return x
//	}
//
// it does not pick a value for x. It records that the first return happens
// when x < 0 and gives -x, and the second happens otherwise and gives x, and
// builds the formula "if x < 0 then -x else x". That formula covers every
// possible x at once, which is what lets the solver reason about all inputs.
//
// symex reads the function in SSA form (from golang.org/x/tools/go/ssa),
// where Go code is broken into simple steps, each value is assigned exactly
// once, and control flow is explicit blocks joined by jumps and branches.
//
// Besides the result, symex records when the code would panic (dividing by
// zero, a negative shift, an explicit panic call), the conditions given to
// prove.Given, and, for loops, when the code would need more iterations
// than it was allowed to unroll.
//
// Code outside the supported subset is reported as an *UnsupportedError
// rather than guessed at.
package symex

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"time"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/heap"
	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/term"
)

// DefaultMaxIterations is how many times each loop is unrolled unless
// Options says otherwise.
const DefaultMaxIterations = 16

// DefaultMaxLength is how many elements each slice of unknown length has
// room for unless Options says otherwise.
const DefaultMaxLength = 8

// Options tunes a translation.
type Options struct {
	// MaxIterations is how many times each loop may go round before the
	// translation gives up on that path. Zero means DefaultMaxIterations.
	MaxIterations int
	// MaxLength is how many elements to keep track of in each slice of
	// unknown length, and of values in a row in a type that contains
	// itself. Zero means DefaultMaxLength, and DefaultMaxNested in types
	// that contain themselves by way of a slice or map.
	MaxLength int
	// MaxTextLength is MaxLength for the bytes of strings. Zero means the same
	// as MaxLength.
	MaxTextLength int
	// Package is the path of the package that the proof is in, if that isn't the
	// function's own. Fields that it can't use aren't covered.
	Package string
	// Deadline is when to give up, with a *TooSlowError. Zero means never.
	Deadline time.Time
	// MayFuse says that Go may work out x*y + z for floats as if with one
	// rounding, which depends on the processor.
	MayFuse bool
	// Test is the name of the test that is running, if it is known. It must be
	// that of the *testing.T that package prove was given.
	Test string
	// Arrivals asks for Translation.Arrivals.
	Arrivals bool
}

// Translation is a function turned into a formula.
type Translation struct {
	// Params describes the parameters, in order.
	Params []Input
	Rows   []Row // which rows of tables around the property it uses
	// Vars holds every variable, whether or not the formulas below use it.
	Vars []*term.Term
	// Choices holds those of Vars that aren't part of the input, but say which
	// way the code goes where Go doesn't promise one. See Guesses.
	Choices []*term.Term
	// Result is the function's return value in terms of those variables. It is
	// meaningless for inputs where the function panics or a loop runs too
	// long.
	Result *term.Term
	// Assumptions holds when every prove.Given the code reached was
	// given true. Inputs that break an assumption are not counted.
	Assumptions *term.Term
	// Meanings says what those of Choices that stand for something do.
	Meanings Meanings
	// Asked is what the translation asked the solver. It left out code that this says can't
	// be reached, so no proof can be relied on before Asked.Check.
	Asked *solve.Questions
	// Panics lists every place the code can panic, each with the formula
	// for when it does.
	Panics []Site
	// ReturnsNothing says that Result is just true, as the function has no
	// result.
	ReturnsNothing bool
	// Checks lists every prove.Check, each with when the code gets to it.
	Checks []Site
	// Limits lists where the translation gives up for some inputs, such as
	// a loop that needs more iterations than were unrolled. For those
	// inputs it says nothing.
	Limits []Site
	// LongInputs lists the slices and strings in Params, each with when it
	// is longer than Options.MaxLength or Options.MaxTextLength.
	LongInputs []Site
	// MaxLength is Options.MaxLength, or zero if it wasn't set.
	MaxLength int
	// MaxTextLength is Options.MaxTextLength, or zero if it wasn't set.
	MaxTextLength int
	// PastText is the longest constant that the code compares with a string
	// that is only followed for fewer bytes, or empty if there is none.
	PastText string
	// Guesses lists where the code goes on in a way Go doesn't promise,
	// such as an append finding spare capacity. The formulas cover every
	// way, so what they say may not be what running the code does.
	Guesses []Site
	// Elsewhere lists when each pointer in Params points at something that isn't
	// in the inputs, such as a package-level variable, and when each interface
	// holds something that only its own package can make.
	Elsewhere []Site

	// Arrivals says when each piece of code is reached, if Options.Arrivals is set.
	Arrivals []*Arrival

	// Logs is whether the code may write to the standard logger of package log.
	Logs bool

	// Calls lists the calls that the code makes, in the order it starts them.
	Calls []*Call
	made  []made // see MadeBy
}

// Input describes an unknown value given to the function, by the variables
// that make it up.
type Input struct {
	Name string // what to call it to the user, such as "o.Addr.Zip" or "a[2]"

	// Var is the value itself, if it is an integer or bool.
	Var *term.Term
	// Parts describes a struct's fields or an array's elements, in order. For
	// a slice or string, it is the elements or bytes it has room for, of
	// which the first Len are real.
	Parts []Input
	// Keys and Parts are the keys and values of the entries that a map has
	// room for, of which the first Len are real.
	Keys  []Input
	Len   *term.Term // a slice's, string's or map's length
	IsNil *term.Term // whether a slice, map, pointer, interface or function is nil
	// Unseen says that nothing else is known of the value, as the code doesn't look
	// at it. Then IsNil is only set for an interface or a function.
	Unseen bool
	// SameAs is for a pointer. The last that holds says which other pointer it
	// is equal to, if any does.
	SameAs []SameAs
	// Inside is for a pointer that may point inside something else, rather than
	// at a variable of its own that Parts describes. It is nil if none of the
	// code could tell.
	Inside *Insides
}

// Insides are the parts of other things that a pointer may point at.
type Insides struct {
	Spot  *term.Term // which of Parts it points at, counting from 1, or 0 for none
	Parts []Inside
}

func (in *Insides) is(spot int) *term.Term {
	return term.Eq(in.Spot, term.Const(in.Spot.Sort(), uint64(spot)))
}

// Inside is a part of something that another pointer or a slice leads to.
type Inside struct {
	Text string // how to write a pointer to it, such as "&h.Items[1]"
	// Of is the pointer or slice in the inputs that leads to it, and Path the
	// fields and elements from there. Of is empty if it isn't in the inputs.
	Of   string
	Path []int
}

// SameAs is when a pointer is equal to the one called Name, which comes before
// it in the inputs.
type SameAs struct {
	When *term.Term
	Name string
}

// Site is a place in the code where something can happen, and when.
type Site struct {
	When   *term.Term
	Pos    token.Position
	Reason string
	Remedy string // for a limit, what the user can do about it
	OfText bool   // for a long input, whether it is a string

	IsCheck  bool      // a prove.Check that fails, listed among the panics as it stops the code too
	Compared *Compared // what the check asks about, if that can be shown

	By *Call // the call that was being followed, or nil if it is in the property itself

	BeforeACall bool // for a panic, whether Go may make a call in the same statement first
	IsRace      bool // for a limit, whether it is that goroutines may use a variable at the same time

	// For a panic that a deferred call may follow: its value, and what each
	// variable held.
	with *interfaceVal
	mem  memory
}

const (
	longInputRemedy      = "say how long to cover with prove.MaxLength, or limit the length with prove.Given"
	longTextRemedy       = "say how long to cover with prove.MaxTextLength, or limit the length with prove.Given"
	moreIterationsRemedy = "limit the inputs with prove.Given, or raise the limit with prove.MaxIterations"
	maxLengthRemedy      = "limit the length with prove.Given, or raise the limit with prove.MaxLength"
)

// The prove.Given function, recognised by name so this package needn't
// import package prove.
const (
	assumePkg  = "github.com/lordtatty/proofs/prove"
	assumeName = "Given"
)

// UnsupportedError reports Go code that symex can't translate yet.
type UnsupportedError struct {
	Pos  token.Position // where in the source, if known
	What string         // what was found, such as "operator /"

	NoSource bool // a function is called whose source wasn't loaded

	By *Call // the call that was being followed, or nil if it is in the property itself

	// Race is a data race that the code may have before it gets this far, or nil. It is
	// more likely to be a mistake in the code than this is.
	Race *Site

	mayHappen bool // some input may get as far as this, as far as instructionIfReached can tell
}

func (e *UnsupportedError) Error() string {
	if e.Pos.IsValid() {
		return fmt.Sprintf("%v: unsupported: %s", e.Pos, e.What)
	}
	return "unsupported: " + e.What
}

// Translate turns fn into a formula. fn must return one value or none. The
// error is an *UnsupportedError or a *TooSlowError.
func Translate(fn *ssa.Function, opts Options) (tr *Translation, err error) {
	defer returnGivingUp(&tr, &err)
	if !hasSource(fn) {
		return nil, noSource(fn, fn, fn.Pos())
	}
	return linked(opts, func(t *translator) (*Translation, []*inputs) { return t.property(fn, opts) }, fn), nil
}

// property is Translate, with only the links between inputs that t has.
func (t *translator) property(fn *ssa.Function, opts Options) (*Translation, []*inputs) {
	in := t.inputs(fn)
	params, args := in.params(paramNames(fn))
	t.covered = in.covered()
	if fn.Signature.Results().Len() > 1 {
		unsupported(fn, fn.Pos(), "function must return at most one value: "+fn.Name())
	}
	prop := t.captured(fn, in.mem)
	t.link(in, prop)
	in.mem.allowThreads()
	out := t.call(prop, args, in.mem, nil)
	result, ok := out.result.(*term.Term)
	if fn.Signature.Results().Len() == 0 { // it says what is right with prove.Check
		result, ok = term.True(), true
	}
	if !ok {
		unsupported(fn, fn.Pos(), "function must return an integer or bool: "+fn.Name())
	}
	out.checks = append(out.checks, checksWritten(fn)...)
	out.limits = append(out.limits, out.leftRunning(fn)...)
	tr := t.translation(params, in, out, result, opts)
	tr.ReturnsNothing = fn.Signature.Results().Len() == 0
	return tr, []*inputs{in}
}

// returnGivingUp, when deferred, returns a panic with an *UnsupportedError or
// a *TooSlowError as err. Giving up deep inside an inlined call is easiest by
// unwinding straight out.
func returnGivingUp(tr **Translation, err *error) {
	switch r := recover().(type) {
	case nil:
	case *UnsupportedError:
		*tr, *err = nil, r
	case *TooSlowError:
		*tr, *err = nil, r
	default:
		panic(r)
	}
}

func newTranslator(opts Options) *translator {
	if opts.MaxIterations <= 0 {
		opts.MaxIterations = DefaultMaxIterations
	}
	deepest := opts.MaxLength
	if opts.MaxLength <= 0 {
		opts.MaxLength, deepest = DefaultMaxLength, DefaultMaxNested
	}
	t := &translator{
		opts: opts, deepest: deepest, began: time.Now(), zones: newZones(), shared: map[*ssa.Global]*object{}, spans: newSpans(), products: map[*term.Term]bool{}, printable: map[int]*term.Term{}, shares: map[*term.Term]share{}, tables: map[place]*table{},
		outside: &node{reach: term.True(), env: env{}, mem: memory{}}, outsideDone: map[ssa.Instruction]bool{},
		seen: map[*ssa.Alloc]*object{}, seenMem: memory{}, links: newLinks(),
		readings: map[ast.Node]readings{}, beforeCalls: map[*ssa.Function]map[token.Pos]bool{}, earlyReads: map[*ssa.Call][]earlyRead{},
	}
	t.asked = solve.NewQuestions(opts.Deadline)
	t.dates = newCalendar(t.giveUpIfLate)
	if opts.Arrivals {
		t.arrivals = newArrivals()
	}
	return t
}

// inputs returns what makes the unknown values fn is called with.
func (t *translator) inputs(fn *ssa.Function) *inputs {
	text := bound{most: t.opts.MaxLength, kind: "string", unit: "bytes", remedy: longInputRemedy, ofText: true}
	if t.opts.MaxTextLength > 0 {
		text.most, text.remedy = t.opts.MaxTextLength, longTextRemedy
	}
	pkg := t.opts.Package
	if pkg == "" && fn.Pkg != nil {
		pkg = fn.Pkg.Pkg.Path()
	}
	return &inputs{fn: fn, pkg: pkg, maxLength: t.opts.MaxLength, maxNested: t.deepest, texts: text, mem: memory{}, exists: term.True(), assume: term.True(), spans: t.spans, zones: t.zones, links: t.links, branching: map[types.Type]bool{}, giveUpIfLate: t.giveUpIfLate}
}

// translation describes result, which out led to when called with in.
func (t *translator) translation(params []Input, in *inputs, out outcome, result *term.Term, opts Options) *Translation {
	for _, e := range in.errors {
		for _, s := range e.long {
			if e.read {
				in.long = append(in.long, s)
			} else {
				in.assume = term.And(in.assume, term.Not(s.When)) // any text will do
			}
		}
	}
	vars := slices.Concat(in.vars, t.vars)
	for _, r := range t.rows {
		vars = append(vars, r.Index)
		in.assume = term.And(in.assume, r.covered())
	}
	return &Translation{
		Params:        params,
		Rows:          t.rows,
		Vars:          vars,
		Choices:       t.vars,
		Result:        result,
		Assumptions:   term.And(in.assume, out.assume),
		Meanings:      t.dates.means,
		Asked:         t.asked,
		Panics:        out.panics,
		Checks:        out.checks,
		Limits:        out.limits,
		LongInputs:    in.long,
		MaxLength:     max(opts.MaxLength, 0),
		MaxTextLength: max(opts.MaxTextLength, 0),
		PastText:      t.pastText,
		Guesses:       out.guesses,
		Elsewhere:     in.elsewhere,
		Arrivals:      t.arrivals.all(),
		Calls:         t.calls,
		Logs:          t.logs,
		made:          t.made,
	}
}

// translator holds state shared across one Translate, including inlined calls.
type translator struct {
	opts      Options
	deepest   int                     // see inputs.maxNested
	stack     []*ssa.Function         // functions being translated, to spot recursion
	callers   []frame                 // where each function in stack but the last is waiting
	vars      []*term.Term            // unknowns that aren't part of the input
	shared    map[*ssa.Global]*object // see sharedVar
	setting   []*ssa.Global           // the package-level variables whose first values this works out, if any
	spans     *spans                  // which numbers each term can be
	zones     *zones                  // the time zones that times may be in
	dates     *calendar               // what is known of days and years
	defers    int                     // how many functions in stack use defer
	covered   *term.Term              // which inputs a proof has to cover, before any prove.Given
	tables    map[place]*table        // those that the property uses a row of
	rows      []Row                   // the same, in the order they were found
	outside   *node                   // what those tables led to, in the functions around the property
	products  map[*term.Term]bool     // which floats may be a product, see mayBeProduct
	shares    map[*term.Term]share    // floats known to be an integer over a power of ten
	printable map[int]*term.Term      // whether each character, numbered as in exact, can be printed, where that isn't worked out
	spelled   []spelled               // the numbers written in base 10 so far
	readings  map[ast.Node]readings   // see readingsAround
	arrivals  *arrivals               // nil unless Options.Arrivals is set
	began     time.Time               // when this started
	asked     *solve.Questions        // what canHappen asks; see checkAnswers
	props     []closure               // what is being proved
	outsiders []region                // what a pointer in the inputs may point at that isn't in them
	links     *links                  // which pointers in the inputs may point inside something else
	calls     []*Call                 // those followed so far, in the order they started
	calling   *Call                   // the last of them that hasn't ended, if any
	made      []made                  // the values worked out so far, in order
	pastText  string                  // see Translation.PastText
	logs      bool                    // whether the code may write to the log
	guessing  string                  // what calls code that Go may never run, which mustn't narrow the inputs or check anything; see applied

	rowsLeft    map[ssa.Value][]int                  // which rows each of these may pick, where the test's name rules some out
	outsideDone map[ssa.Instruction]bool             // what has been carried out in outside
	seen        map[*ssa.Alloc]*object               // the variables around the property that it uses
	seenMem     memory                               // what they hold
	earlyReads  map[*ssa.Call][]earlyRead            // those worked out so far
	beforeCalls map[*ssa.Function]map[token.Pos]bool // where what is done comes before a call; see beforeACall
}

// giveUpIfLate unwinds, for returnGivingUp, if the deadline has passed or there
// is too little memory left.
func (t *translator) giveUpIfLate() {
	if heap.IsFull() {
		t.giveUp(solve.ErrOutOfMemory)
	}
	if sat.Passed(t.opts.Deadline) {
		t.giveUp(solve.ErrOutOfTime)
	}
}

func (t *translator) giveUp(why error) {
	panic(&TooSlowError{Calls: t.calls, Took: time.Since(t.began), Why: why})
}

// unknown returns a new bool that Go doesn't promise either way, such as
// whether an append finds spare capacity.
func (t *translator) unknown(name string) *term.Term { return t.unknownOf(name, term.Bool) }

// unknownOf is unknown for a value of another sort.
func (t *translator) unknownOf(name string, s term.Sort) *term.Term {
	v := term.Var(fmt.Sprintf("%s#%d", name, len(t.vars)), s)
	t.vars = append(t.vars, v)
	return v
}

// outcome is everything a function call can lead to.
type outcome struct {
	result  value  // nil if the function returns nothing; a compositeVal if it returns several values
	mem     memory // what each variable holds afterwards
	assume  *term.Term
	panics  []Site
	checks  []Site
	limits  []Site
	guesses []Site
}

// call translates c applied to args, starting with mem. Conditions in the
// outcome are relative to the call happening at all; the caller adds its own.
//
// stoppable is as in node, if this is a deferred call.
func (t *translator) call(c closure, args []value, mem memory, stoppable *object) outcome {
	fn := c.fn
	t.stack = append(t.stack, fn)
	defer func() { t.stack = t.stack[:len(t.stack)-1] }()

	most := t.maxIterations(fn)
	g := unfold(fn, most, t.giveUpIfLate)
	ex := &exec{t: t, fn: fn, out: outcome{assume: term.True()}, stoppable: stoppable}

	if usesDefer(fn) {
		mem = maps.Clone(mem)
		ex.deferred = &object{name: "defers"}
		mem[ex.deferred] = &deferVal{}
		t.defers++
		defer func() { t.defers-- }()
	}
	entryEnv := env{}
	for i, p := range fn.Params {
		entryEnv[p] = args[i]
	}
	for i, v := range fn.FreeVars {
		entryEnv[v] = c.free[i]
	}
	for _, n := range g.order {
		ex.run(n, entryEnv, mem)
	}
	for _, e := range g.exits {
		taken := ex.takes(e)
		if taken.IsFalse() {
			continue
		}
		ex.out.limits = append(ex.out.limits, Site{
			When:   ex.unlessStopped(taken),
			Pos:    position(fn, loopPos(e.to)),
			Reason: fmt.Sprintf("loop runs more than %d times", most),
			Remedy: moreIterationsRemedy,
		})
	}
	if ex.deferred != nil {
		ex.afterPanics(g.order[0])
	}
	ex.leave(mem)
	for _, sites := range [][]Site{ex.out.panics, ex.out.limits, ex.out.guesses} {
		for i := range sites {
			if sites[i].By == nil { // not in a call that fn made
				sites[i].By = t.calling
			}
		}
	}
	return ex.out
}

// env maps SSA values to their formulas at one point in the code.
type env map[ssa.Value]value

// exec runs one call of a function over its unfolded graph.
type exec struct {
	t   *translator
	fn  *ssa.Function
	out outcome

	returns  []*node // nodes ending in a return, in order
	deferred *object // holds the calls that fn has deferred, or nil if it never does

	stoppable *object // as in node, if this is a deferred call

	checked map[*ssa.Call]*Compared // the last of each call whose result prove.Check is given

	noPanic, noLimit noneOf // for unlessStopped
}

// leave works out the call's result and final memory by combining those of
// every return. mem is the memory the call started with.
func (ex *exec) leave(mem memory) {
	if len(ex.returns) == 0 {
		// It always panics or loops too long, so any result will do.
		ex.out.mem, ex.out.result = mem, zeroResult(ex.fn, ex.fn.Signature, ex.fn.Pos())
		return
	}
	var conds []*term.Term
	var mems []memory
	var vals []value
	for _, n := range ex.returns {
		conds = append(conds, n.reach)
		mems = append(mems, n.mem)
		var results []value
		for _, r := range n.block.Instrs[len(n.block.Instrs)-1].(*ssa.Return).Results {
			results = append(results, ex.value(n, r))
		}
		vals = append(vals, asOne(results))
	}
	ex.out.mem = mergedMemory(conds, mems)
	ex.out.result = firstWhere(conds, vals)
}

// zeroResult returns the zero values of sig's results, as asOne does.
func zeroResult(fn *ssa.Function, sig *types.Signature, pos token.Pos) value {
	var zeros []value
	for r := range sig.Results().Variables() {
		zeros = append(zeros, zeroValue(fn, r.Type(), pos))
	}
	return asOne(zeros)
}

// asOne returns a function's results as the single value a call to it has.
func asOne(results []value) value {
	switch len(results) {
	case 0:
		return nil
	case 1:
		return results[0]
	}
	return &compositeVal{parts: results}
}

// run handles one node: works out when it is reached and with which
// values, then steps through its instructions.
func (ex *exec) run(n *node, entryEnv env, entryMem memory) {
	if len(n.in) == 0 {
		n.reach = term.True()
		n.env = entryEnv
		n.mem = maps.Clone(entryMem)
	} else {
		ex.merge(n)
		ex.stopLoop(n)
	}
	if n.reach.IsFalse() {
		return
	}

	ex.t.arrivals.at(ex, n)
	for _, instr := range n.block.Instrs {
		if _, ok := instr.(*ssa.Phi); ok {
			continue // handled by merge
		}
		ex.t.giveUpIfLate()
		ex.instructionIfReached(n, instr)
		ex.placeUses(n, instrPos(instr))
		if n.reach.IsFalse() {
			return
		}
	}
	ex.t.arrivals.leaving(ex, n)
}

// takes is when control takes e. It is never if only inputs that are too long
// could do so.
func (ex *exec) takes(e *edge) *term.Term {
	if e.from.reach.IsFalse() {
		return e.from.reach
	}
	choice := e.choice()
	if !choice.IsFalse() && !ex.t.spans.truthOf(choice).canBeTrue {
		ex.limitAt(e.from, choice, Site{
			Pos:    position(ex.fn, loopPos(e.to)),
			Reason: "code runs for longer inputs than are covered",
			Remedy: maxLengthRemedy,
		})
		return term.False()
	}
	return term.And(e.from.reach, choice)
}

// merge combines the values arriving along each incoming edge. Where
// they differ, the result is an if-then-else on which edge was taken.
// Phi nodes pick the value for the edge they arrived on.
func (ex *exec) merge(n *node) {
	var in []*edge // the edges that can be taken
	var conds []*term.Term
	n.reach = term.False()
	for _, e := range n.in {
		if c := ex.takes(e); !c.IsFalse() {
			in = append(in, e)
			conds = append(conds, c)
			n.reach = term.Or(n.reach, c)
		}
	}
	if len(in) == 0 {
		return
	}

	n.env = env{}
	first := in[0].from.env
	for k := range first {
		ex.t.giveUpIfLate()
		vals := make([]value, len(in))
		ok := true
		for i, e := range in {
			v, found := e.from.env[k]
			if !found {
				ok = false
				break
			}
			vals[i] = v
		}
		if ok {
			n.env[k] = firstWhere(conds, vals)
		}
	}

	mems := make([]memory, len(in))
	for i, e := range in {
		mems[i] = e.from.mem
	}
	n.mem = mergedMemory(conds, mems)

	for _, instr := range n.block.Instrs {
		phi, isPhi := instr.(*ssa.Phi)
		if !isPhi {
			break
		}
		vals := make([]value, len(in))
		for i, e := range in {
			vals[i] = ex.valueIn(e.from.env, phi.Edges[predIndex(n.block, e.from.block)])
		}
		n.env[phi] = firstWhere(conds, vals)
		ex.t.makes(n.env[phi])
	}
}

// instruction translates one SSA instruction.
func (ex *exec) instruction(n *node, instr ssa.Instruction) {
	ex.sharedVarsUsed(n, instr)
	if ex.acted(n, instr) {
		return
	}
	for _, valueOf := range []func(*node, ssa.Instruction) (value, bool){ex.operation, ex.memory, ex.collection} {
		if v, ok := valueOf(n, instr); ok {
			n.env[instr.(ssa.Value)] = v
			ex.t.makes(v)
			return
		}
	}
	unsupported(ex.fn, instrPos(instr), feature(instr))
}

// sharedVarsUsed sets up the package variables instr uses, so that the
// translation can give up at instr if one can't be.
func (ex *exec) sharedVarsUsed(n *node, instr ssa.Instruction) {
	for _, v := range instr.Operands(nil) {
		if g, ok := (*v).(*ssa.Global); ok {
			if _, known := n.env[g]; !known {
				ex.sharedVar(g, instrPos(instr))
			}
		}
	}
}

// acted translates instr if it is one that does something rather than give
// a value, and reports whether it was.
func (ex *exec) acted(n *node, instr ssa.Instruction) bool {
	switch in := instr.(type) {
	case *ssa.Jump, *ssa.If, *ssa.DebugRef:
		// Control flow is handled by the unfolded graph's edges.
	case *ssa.Defer:
		ex.postpone(n, in)
	case *ssa.Go:
		ex.started(n, in)
	case *ssa.RunDefers:
		ex.runDeferred(n)
	case *ssa.Return:
		ex.returns = append(ex.returns, n)
	case *ssa.Panic:
		ex.panicWith(n, term.True(), in.Pos(), panicReason(in), ex.panicValue(n, in))
	case *ssa.Call:
		if !ex.makesUnseenMessage(in) {
			ex.noteChecked(n, in)
			ex.call(n, in)
		}
	case *ssa.Store:
		at := ex.dereferenced(n, in.Addr, in.Pos())
		ex.follow(n, at, in.Pos())
		n.mem.store(at, ex.value(n, in.Val))
	case *ssa.MapUpdate:
		ex.setEntry(n, in)
	case *ssa.MakeInterface:
		if !ex.isUnseenPanicValue(in) {
			n.env[in] = holding(in.X.Type(), ex.value(n, in.X))
		}
	default:
		return false
	}
	return true
}

// operation returns the value of instr if it computes one from others.
func (ex *exec) operation(n *node, instr ssa.Instruction) (value, bool) {
	switch in := instr.(type) {
	case *ssa.BinOp:
		return ex.binOp(n, in), true
	case *ssa.UnOp:
		return ex.unOp(n, in), true
	case *ssa.Convert:
		return ex.convert(n, in), true
	case *ssa.ChangeType:
		return ex.value(n, in.X), true // same bits, different named type
	case *ssa.ChangeInterface:
		return ex.value(n, in.X), true
	case *ssa.TypeAssert:
		return ex.asserted(n, in), true
	case *ssa.MakeClosure:
		var free []value
		for _, v := range in.Bindings {
			free = append(free, ex.value(n, v))
		}
		return funcOf(in.Fn.(*ssa.Function), free...), true
	}
	return nil, false
}

// memory returns the value of instr if it makes a variable, or finds one or
// a part of one.
func (ex *exec) memory(n *node, instr ssa.Instruction) (value, bool) {
	switch in := instr.(type) {
	case *ssa.Alloc:
		obj := &object{name: in.Comment}
		n.mem[obj] = zeroValue(ex.fn, in.Type().Underlying().(*types.Pointer).Elem(), in.Pos())
		return pointerTo(obj), true
	case *ssa.FieldAddr:
		return ex.dereferenced(n, in.X, in.Pos()).field(in.Field), true
	case *ssa.IndexAddr:
		if _, isSlice := in.X.Type().Underlying().(*types.Slice); isSlice {
			return ex.slotAt(n, ex.value(n, in.X).(*sliceVal), in.Index, in.Pos()), true
		}
		return ex.elementAddr(n, in), true
	case *ssa.Field:
		return ex.seen(n, ex.value(n, in.X).(*compositeVal).parts[in.Field], in.Type(), in.Pos()), true
	case *ssa.Extract:
		return ex.value(n, in.Tuple).(*compositeVal).parts[in.Index], true
	case *ssa.Index:
		if isString(in.X.Type()) {
			return ex.stringByte(n, in), true
		}
		return ex.element(n, in), true
	}
	return nil, false
}

// collection returns the value of instr if it makes, reads or ranges over a
// slice, string or map.
func (ex *exec) collection(n *node, instr ssa.Instruction) (value, bool) {
	switch in := instr.(type) {
	case *ssa.MakeSlice:
		return ex.madeSlice(n, in), true
	case *ssa.Slice:
		return ex.sliceOf(n, in), true
	case *ssa.SliceToArrayPointer:
		return ex.arrayOf(n, in), true
	case *ssa.MakeMap:
		obj := &object{name: "map"}
		n.mem[obj] = emptyMap()
		return pointerTo(obj), true
	case *ssa.Lookup:
		return ex.lookup(n, in), true
	case *ssa.Range:
		return ex.rangeOver(n, in), true
	case *ssa.Next:
		return ex.next(n, in), true
	}
	return nil, false
}

// feature names the part of Go that instr, which isn't translated, belongs to.
func feature(instr ssa.Instruction) string {
	switch instr.(type) {
	case *ssa.MakeChan, *ssa.Send, *ssa.Select:
		return "channels"
	}
	return fmt.Sprintf("instruction %q", instr)
}

func (ex *exec) value(n *node, v ssa.Value) value { return ex.valueIn(n.env, v) }

func (ex *exec) values(n *node, vs []ssa.Value) []value {
	vals := make([]value, len(vs))
	for i, v := range vs {
		vals[i] = ex.value(n, v)
	}
	return vals
}

// scalar is value for a v known to be an integer or bool.
func (ex *exec) scalar(n *node, v ssa.Value) *term.Term {
	tm, ok := ex.value(n, v).(*term.Term)
	if !ok {
		unsupported(ex.fn, v.Pos(), "type "+v.Type().String())
	}
	return tm
}

// dereferenced returns the pointer v about to be followed by the code at
// pos, recording that the code panics when it is nil.
func (ex *exec) dereferenced(n *node, v ssa.Value, pos token.Pos) *pointerVal {
	p := ex.value(n, v).(*pointerVal)
	ex.panicAt(n, p.isNil, pos, "nil pointer dereference")
	return p
}

// elementAddr handles &a[i], where a is a pointer to an array.
func (ex *exec) elementAddr(n *node, in *ssa.IndexAddr) value {
	array := ex.dereferenced(n, in.X, in.Pos())
	size := arrayLen(ex.fn, in.X.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Array), in.Pos())
	return array.element(ex.index(n, in.Index, term.Int(64, int64(size)), in.Pos()), size)
}

// element handles a[i], where a is an array held in no variable.
func (ex *exec) element(n *node, in *ssa.Index) value {
	array, ok := ex.value(n, in.X).(*compositeVal)
	if !ok {
		unsupported(ex.fn, in.Pos(), "indexing type "+in.X.Type().String())
	}
	i := ex.index(n, in.Index, term.Int(64, int64(len(array.parts))), in.Pos())
	if len(array.parts) == 0 { // any index panics
		return zeroValue(ex.fn, in.Type(), in.Pos())
	}
	conds := make([]*term.Term, len(array.parts))
	for k := range conds {
		conds[k] = term.Eq(i, term.Int(64, int64(k)))
	}
	return ex.seen(n, firstWhere(conds, array.parts), in.Type(), in.Pos())
}

func instrPos(instr ssa.Instruction) token.Pos {
	if v, ok := instr.(ssa.Value); ok {
		return sourcePos(v)
	}
	return instr.Pos()
}

// sourcePos picks a source position for v. One that isn't written out, such
// as the read through p in p.ValueMethod(), takes that of its first use.
func sourcePos(v ssa.Value) token.Pos {
	if c, ok := v.(*ssa.MakeClosure); ok {
		return c.Fn.Pos()
	}
	if v.Pos().IsValid() {
		return v.Pos()
	}
	for _, user := range *v.Referrers() {
		if user.Pos().IsValid() {
			return user.Pos()
		}
	}
	return v.Parent().Pos()
}

func (ex *exec) valueIn(e env, v ssa.Value) value {
	if c, ok := v.(*ssa.Const); ok {
		return ex.constant(c)
	}
	if fn, ok := v.(*ssa.Function); ok {
		return funcOf(fn)
	}
	val, ok := e[v]
	if g, isShared := v.(*ssa.Global); isShared && !ok {
		return ex.sharedVar(g, g.Pos())
	}
	if !ok {
		unsupported(ex.fn, v.Pos(), fmt.Sprintf("value %s (%T)", v.Name(), v))
	}
	return val
}

func (ex *exec) constant(c *ssa.Const) value {
	if c.Value == nil {
		return zeroValue(ex.fn, c.Type(), c.Pos())
	}
	if isString(c.Type()) {
		return constantString(ex.fn, constant.StringVal(c.Value), c.Pos())
	}
	if f, ok := formatOf(c.Type()); ok {
		return floatConstant(f, c.Value)
	}
	s := sortOf(ex.fn, c.Type(), c.Pos())
	if s.IsBool() {
		return term.Const(term.Bool, boolBit(constant.BoolVal(c.Value)))
	}
	if v, ok := constant.Int64Val(c.Value); ok {
		return term.Int(s.Width(), v)
	}
	v, _ := constant.Uint64Val(c.Value)
	return term.Const(s, v)
}

// panicAt records that the code panics when n is reached and cond holds.
func (ex *exec) panicAt(n *node, cond *term.Term, pos token.Pos, reason string) {
	ex.panicWith(n, cond, pos, reason, holding(runtimeError, nil))
}

// panicWith is panicAt for a panic with a value.
func (ex *exec) panicWith(n *node, cond *term.Term, pos token.Pos, reason string, with *interfaceVal) {
	if cond.IsFalse() {
		return
	}
	site := Site{When: term.And(n.reach, cond), Pos: position(ex.fn, pos), Reason: reason, BeforeACall: ex.t.beforeACall(ex.fn, pos)}
	if ex.t.defers > 0 {
		site.with, site.mem = with, maps.Clone(n.mem)
	}
	ex.out.panics = append(ex.out.panics, site)
}

// panicValue returns what recover would, for an explicit panic. That is an
// error from package runtime for panic(nil).
func (ex *exec) panicValue(n *node, in *ssa.Panic) *interfaceVal {
	if ex.t.defers == 0 {
		return nil
	}
	v := ex.value(n, in.X).(*interfaceVal)
	if !v.isNil.IsFalse() && !nilPanicHoldsError() {
		unsupported(ex.fn, in.Pos(), "a panic that may hold nil, with the setting panicnil=1")
	}
	return iteInterface(v.isNil, holding(runtimeError, nil), v)
}

// nilPanicHoldsError reports whether recover gives an error after panic(nil),
// as it does unless GODEBUG or a go:debug line asks for what older Go did.
func nilPanicHoldsError() (holds bool) {
	defer func() { holds = recover() != nil }()
	panic(nil)
}

// arrivesAt is when the code gets as far as the current instruction in n
// without having panicked or gone past a limit. Values computed after
// either are made up, so a prove.Given must not rule inputs out by them.
func (ex *exec) arrivesAt(n *node) *term.Term { return ex.unlessStopped(n.reach) }

// unlessStopped is when cond holds and no panic or limit so far has.
func (ex *exec) unlessStopped(cond *term.Term) *term.Term {
	return all(cond, ex.noPanic.of(ex.out.panics), ex.noLimit.of(ex.out.limits))
}

// noneOf works out when none of a list of sites happens. Code can have thousands
// and asks again after nearly every one, so it keeps what it worked out before.
type noneOf struct {
	whens []*term.Term // when each site happened, the last time
	none  []*term.Term // when no site up to and including that one happens
}

func (o *noneOf) of(sites []Site) *term.Term {
	none := term.True()
	for i, s := range sites {
		if i == len(o.whens) || o.whens[i] != s.When {
			o.whens = append(o.whens[:i], s.When)
			o.none = append(o.none[:i], term.And(none, term.Not(s.When)))
		}
		none = o.none[i]
	}
	return none
}

// limitAt records that the translation says nothing when n is reached and
// cond holds; site says where and why.
func (ex *exec) limitAt(n *node, cond *term.Term, site Site) {
	if cond.IsFalse() {
		return
	}
	site.When = ex.unlessStopped(term.And(n.reach, cond))
	ex.out.limits = append(ex.out.limits, site)
}

func (ex *exec) binOp(n *node, in *ssa.BinOp) value {
	switch in.Op {
	case token.EQL:
		return ex.equal(n, in.Pos(), in.X.Type(), ex.value(n, in.X), ex.value(n, in.Y))
	case token.NEQ:
		return term.Not(ex.equal(n, in.Pos(), in.X.Type(), ex.value(n, in.X), ex.value(n, in.Y)))
	}
	if isString(in.X.Type()) {
		return ex.stringOp(n, in)
	}
	x, y := ex.scalar(n, in.X), ex.scalar(n, in.Y)
	if f, ok := formatOf(in.X.Type()); ok {
		return ex.floatOp(n, in, f, x, y)
	}
	return ex.intOp(n, in, x, y)
}

// intOp is binOp for integers, other than == and !=.
func (ex *exec) intOp(n *node, in *ssa.BinOp, x, y *term.Term) value {
	unsigned := isUnsigned(in.X.Type())
	if op, ok := intOps[in.Op]; ok {
		return op(x, y)
	}
	if ops, ok := comparisons[in.Op]; ok {
		return pick(unsigned, ops[0], ops[1])(x, y)
	}
	switch in.Op {
	case token.QUO, token.REM:
		ex.panicAt(n, term.Eq(y, term.Const(y.Sort(), 0)), in.Pos(), "integer divide by zero")
		return divided(in.Op, unsigned, x, y)
	case token.SHL, token.SHR:
		return ex.shift(n, in, x, y, unsigned)
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("operator %v", in.Op))
	return nil
}

// intOps are the operators on integers that don't depend on their sign.
var intOps = map[token.Token]func(x, y *term.Term) *term.Term{
	token.ADD:     term.Add,
	token.SUB:     term.Sub,
	token.MUL:     term.Mul,
	token.AND:     term.BvAnd,
	token.OR:      term.BvOr,
	token.XOR:     term.BvXor,
	token.AND_NOT: func(x, y *term.Term) *term.Term { return term.BvAnd(x, term.BvNot(y)) },
}

// comparisons are the ordering operators: for unsigned integers, then signed.
var comparisons = map[token.Token][2]func(x, y *term.Term) *term.Term{
	token.LSS: {term.Ult, term.Slt},
	token.LEQ: {term.Ule, term.Sle},
	token.GTR: {term.Ugt, term.Sgt},
	token.GEQ: {term.Uge, term.Sge},
}

// divided is x / y for QUO, or x % y for REM, where y isn't 0.
func divided(op token.Token, unsigned bool, x, y *term.Term) *term.Term {
	switch {
	case op == token.QUO && unsigned:
		return term.Udiv(x, y)
	case op == token.QUO:
		return term.Sdiv(x, y)
	case unsigned:
		return term.Urem(x, y)
	default:
		return term.Srem(x, y)
	}
}

// shift handles x << y and x >> y, where y may be any integer type. A
// negative y panics, as in Go; a y at least x's width shifts everything out.
func (ex *exec) shift(n *node, in *ssa.BinOp, x, y *term.Term, unsigned bool) *term.Term {
	wx, wy := x.Sort().Width(), y.Sort().Width()
	if !isUnsigned(in.Y.Type()) {
		ex.panicAt(n, term.Slt(y, term.Int(wy, 0)), in.Pos(), "negative shift amount")
	}
	var count *term.Term
	switch {
	case wy == wx:
		count = y
	case wy < wx:
		count = term.ZeroExt(y, wx)
	default:
		tooFar := term.Uge(y, term.Const(y.Sort(), uint64(wx)))
		count = term.Ite(tooFar, term.Const(x.Sort(), uint64(wx)), term.Trunc(y, wx))
	}
	switch {
	case in.Op == token.SHL:
		return term.Shl(x, count)
	case unsigned:
		return term.Lshr(x, count)
	default:
		return term.Ashr(x, count)
	}
}

func (ex *exec) unOp(n *node, in *ssa.UnOp) value {
	if in.Op == token.MUL {
		return ex.loaded(n, ex.dereferenced(n, in.X, sourcePos(in)), in.Type(), in.Pos())
	}
	if in.Op == token.ARROW {
		unsupported(ex.fn, in.Pos(), "channels")
	}
	x := ex.scalar(n, in.X)
	switch in.Op {
	case token.SUB:
		if f, ok := formatOf(in.Type()); ok {
			return f.Neg(x)
		}
		return term.Neg(x)
	case token.NOT:
		return term.Not(x)
	case token.XOR:
		return term.BvNot(x)
	}
	unsupported(ex.fn, in.Pos(), fmt.Sprintf("operator %v", in.Op))
	return nil
}

// convert handles conversions between integer types, such as int8(x), and
// between strings and byte slices.
func (ex *exec) convert(n *node, in *ssa.Convert) value {
	if isString(in.X.Type()) || isString(in.Type()) {
		return ex.convertString(n, in)
	}
	if isFloat(in.X.Type()) || isFloat(in.Type()) {
		return ex.convertFloat(n, in, ex.scalar(n, in.X))
	}
	from := sortOf(ex.fn, in.X.Type(), in.Pos())
	to := sortOf(ex.fn, in.Type(), in.Pos())
	if from.IsBool() || to.IsBool() {
		unsupported(ex.fn, in.Pos(), "conversion "+in.String())
	}
	return term.Resize(ex.scalar(n, in.X), to.Width(), !isUnsigned(in.X.Type()))
}

// called inlines a call to another function: its formula is built with the
// arguments' formulas in place of its parameters, and its panics,
// assumptions and limits count only when this call is reached.
func (ex *exec) called(n *node, in *ssa.Call) {
	if b, ok := in.Call.Value.(*ssa.Builtin); ok {
		n.env[in] = ex.builtin(n, in, b.Name())
		return
	}
	n.env[in] = ex.followed(n, in, ex.value(n, in.Call.Value), ex.values(n, in.Call.Args))
}

// followed calls callee as part of in, and returns its result. callee is a
// function, or what a method is called on.
func (ex *exec) followed(n *node, in ssa.CallInstruction, callee value, args []value) value {
	if in.Common().IsInvoke() {
		return ex.invoked(n, in, callee.(*interfaceVal), in.Common().Method, args)
	}
	return ex.calledValue(n, in, callee.(*funcVal), args)
}

// applied handles a call to c, as part of in: one to prove.Given adds its
// condition to the assumptions, one to prove.Check is a claim to prove, and any
// other is followed.
func (ex *exec) applied(n *node, in ssa.CallInstruction, c closure, args []value) value {
	callee := c.fn
	if callee.Pkg != nil && callee.Pkg.Pkg.Path() == assumePkg && callee.Name() == assumeName {
		if ex.t.guessing != "" {
			unsupported(ex.fn, in.Pos(), ex.t.guessing+" that calls prove.Given")
		}
		ex.out.assume = term.And(ex.out.assume, term.Implies(ex.arrivesAt(n), args[0].(*term.Term)))
		return nil
	}
	if isCheck(callee) {
		ex.check(n, in, args[0].(*term.Term))
		return nil
	}
	defer ex.t.follows(callee, ex.fn, in.Pos())()
	stoppable := n.stoppable
	n.stoppable = nil // what a modelled function calls isn't the deferred call
	panics, limits := len(ex.out.panics), len(ex.out.limits)
	v, ok := ex.modelled(n, in, callee, args)
	if !ok {
		n.stoppable = stoppable
		v = ex.result(n, in, c, args)
	}
	ex.makesByCall(n, args, v, ex.out.panics[panics:], ex.out.limits[limits:])
	return v
}

// result follows a call to c, as part of in, and returns its result, or nil if
// it has none.
func (ex *exec) result(n *node, in ssa.CallInstruction, c closure, args []value) value {
	callee := c.fn
	depth := ex.t.depth(callee)
	if (depth > 0 || isNearRecursion(ex.fn)) && !ex.canHappen(n) {
		// Inputs that are too long may still get here.
		ex.limitAt(n, term.True(), Site{
			Pos:    position(ex.fn, instrPos(in)),
			Reason: callee.Name() + " calls itself for longer inputs than are covered",
			Remedy: maxLengthRemedy,
		})
		n.reach = term.False()
		return zeroResult(ex.fn, callee.Signature, in.Pos())
	}
	if depth >= ex.t.opts.MaxIterations {
		ex.limitAt(n, term.True(), Site{
			Pos:    position(ex.fn, instrPos(in)),
			Reason: fmt.Sprintf("%s calls itself more than %d deep", callee.Name(), depth),
			Remedy: moreIterationsRemedy,
		})
		return zeroResult(ex.fn, callee.Signature, in.Pos())
	}
	if !hasSource(callee) {
		panic(noSource(callee, ex.fn, in.Pos()))
	}

	defer n.mem.setAside()()
	ex.t.callers = append(ex.t.callers, frame{ex, n, in})
	stoppable := n.stoppable
	if stoppable == nil && isWrapper(ex.fn) {
		stoppable = ex.stoppable
	}
	sub := ex.t.arrivals.during(ex, n, func() outcome { return ex.t.call(c, args, n.mem, stoppable) })
	ex.t.callers = ex.t.callers[:len(ex.t.callers)-1]
	n.mem = sub.mem
	ex.include(n, sub)
	return sub.result
}

// include adds what a call made at n can lead to.
func (ex *exec) include(n *node, sub outcome) {
	arrives := ex.arrivesAt(n)
	ex.out.assume = term.And(ex.out.assume, term.Implies(arrives, sub.assume))
	ex.out.panics = append(ex.out.panics, within(n.reach, sub.panics)...)
	ex.out.checks = append(ex.out.checks, within(arrives, sub.checks)...)
	ex.out.limits = append(ex.out.limits, within(arrives, sub.limits)...)
	ex.out.guesses = append(ex.out.guesses, within(n.reach, sub.guesses)...)
}

// hasSource reports whether fn's source was loaded, putting its package in
// SSA form if that hasn't been done yet.
func hasSource(fn *ssa.Function) bool {
	if fn.Pkg != nil {
		fn.Pkg.Build()
	}
	return len(fn.Blocks) > 0
}

// noSource returns the error for using fn, which has no source, at pos in
// caller.
func noSource(fn, caller *ssa.Function, pos token.Pos) *UnsupportedError {
	return &UnsupportedError{
		Pos:      position(caller, pos),
		What:     "calling " + nameIn(caller, fn) + ", as its Go source isn't available",
		NoSource: true,
	}
}

// nameIn returns fn's name as code in caller would write it, but with the
// full import path if it is in another package.
func nameIn(caller, fn *ssa.Function) string {
	if generic := fn.Origin(); generic != nil {
		fn = generic
	}
	if caller.Pkg == nil {
		return fn.String()
	}
	return fn.RelString(caller.Pkg.Pkg)
}

// within returns a called function's sites as they apply to its caller,
// which makes the call when called holds.
func within(called *term.Term, sites []Site) []Site {
	var out []Site
	for _, s := range sites {
		s.When = term.And(called, s.When)
		out = append(out, s)
	}
	return out
}

// panicReason describes an explicit panic, showing its message when it is
// a constant string.
func panicReason(in *ssa.Panic) string {
	if mi, ok := in.X.(*ssa.MakeInterface); ok {
		if c, ok := mi.X.(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.String {
			return "panic: " + constant.StringVal(c.Value)
		}
	}
	return "panic"
}

// makesUnseenMessage reports whether call is fmt.Sprintf making the value of a
// panic that follows at once. Nothing can see that value, nor anything
// printing it does, as the code stops there.
func (ex *exec) makesUnseenMessage(call *ssa.Call) bool {
	callee := call.Call.StaticCallee()
	if callee == nil || callee.String() != "fmt.Sprintf" {
		return false
	}
	instrs := call.Block().Instrs
	for _, after := range instrs[slices.Index(instrs, ssa.Instruction(call))+1:] {
		switch after := after.(type) {
		case *ssa.MakeInterface:
			if after.X != call || !ex.isUnseenPanicValue(after) {
				return false
			}
		case *ssa.DebugRef, *ssa.Panic:
		default:
			return false
		}
	}
	return true
}

// isUnseenPanicValue reports whether v is only used as the argument to panic,
// with nothing to recover it.
func (ex *exec) isUnseenPanicValue(v ssa.Value) bool { return ex.t.defers == 0 && onlyPanics(v) }

// onlyPanics reports whether v is only used as the argument to panic.
func onlyPanics(v ssa.Value) bool {
	refs := v.Referrers()
	if refs == nil {
		return false
	}
	for _, r := range *refs {
		if _, ok := r.(*ssa.Panic); !ok {
			if _, ok := r.(*ssa.DebugRef); !ok {
				return false
			}
		}
	}
	return true
}

// sortOf maps a Go type to a formula sort.
func sortOf(fn *ssa.Function, typ types.Type, pos token.Pos) term.Sort {
	b, ok := typ.Underlying().(*types.Basic)
	if !ok {
		unsupported(fn, pos, "type "+typ.String())
	}
	switch b.Kind() {
	case types.Bool, types.UntypedBool:
		return term.Bool
	case types.Int8, types.Uint8:
		return term.BV(8)
	case types.Int16, types.Uint16:
		return term.BV(16)
	case types.Int32, types.Uint32:
		return term.BV(32)
	case types.Int, types.Uint, types.Int64, types.Uint64, types.Uintptr:
		return term.BV(64) // int and uint are assumed to be 64 bits
	}
	if f, ok := formatOf(typ); ok {
		return f.Sort()
	}
	unsupported(fn, pos, "type "+typ.String())
	return term.Sort{}
}

func isUnsigned(typ types.Type) bool {
	b, ok := typ.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsUnsigned != 0
}

func pick(unsigned bool, u, s func(a, b *term.Term) *term.Term) func(a, b *term.Term) *term.Term {
	if unsigned {
		return u
	}
	return s
}

func boolBit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func position(fn *ssa.Function, pos token.Pos) token.Position {
	if pos.IsValid() && fn.Prog != nil {
		return fn.Prog.Fset.Position(pos)
	}
	return token.Position{}
}

// unsupported gives up on fn because of what, found at pos. If pos isn't
// known, it reports where fn starts.
func unsupported(fn *ssa.Function, pos token.Pos, what string) {
	if !pos.IsValid() {
		pos = fn.Pos()
	}
	panic(&UnsupportedError{Pos: position(fn, pos), What: what})
}
