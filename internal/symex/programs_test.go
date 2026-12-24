package symex_test

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

var (
	programSeed  = flag.Uint64("programs.seed", 1, "seed for the random programs")
	programCount = flag.Int("programs.count", 150, "how many random programs to try")
)

// programInputs are tried in pairs as the two parameters of each program.
var programInputs = []int8{0, 1, 2, -1, 7, -128}

// programTime is how long to spend on translating each program, as a few have
// too many ways through them.
const programTime = 2 * time.Second

// ran is what compiled Go did with a program and one pair of inputs.
type ran struct {
	Panicked bool
	Result   int
}

// TestTranslatedProgramsDoWhatCompiledGoDoes makes random programs that share
// memory in every way it can think of: slices of one array, append, maps,
// pointers, closures, loops and defer. It compiles and runs them, with and
// without optimisation, and compares what they do with the formulas.
//
// A program may do something Go doesn't promise. Then the formulas must either
// allow what Go did, or say that they can't tell.
func TestTranslatedProgramsDoWhatCompiledGoDoes(t *testing.T) {
	t.Parallel()
	programs := make([]string, *programCount)
	for i := range programs {
		programs[i] = randomProgram(rand.New(rand.NewPCG(*programSeed, uint64(i))), themes[i%len(themes)])
	}
	optimised, plain := runPrograms(t, programs), runPrograms(t, programs, "-gcflags=-N -l")
	var compared atomic.Int64
	t.Cleanup(func() { // once every program is done
		possible := len(programs) * len(programInputs) * len(programInputs)
		t.Logf("compared %d of %d runs; the formulas can't tell for the rest", compared.Load(), possible)
		assert.Greater(t, compared.Load(), int64(possible/2), "too few programs are translated to say much")
	})
	for i, src := range programs {
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			t.Parallel()
			compared.Add(int64(compare(t, src, optimised[i], plain[i])))
		})
	}
}

// formulas is what a program is translated to.
type formulas struct {
	*symex.Translation
	choices   []string   // the names of the variables that aren't inputs
	panics    *term.Term // when it does
	unclear   *term.Term // when the formulas say nothing
	misplaced *term.Term // when it panics only if Go puts that before a call
	deadline  time.Time
}

func translated(t *testing.T, src string) (*formulas, error) {
	t.Helper()
	deadline := time.Now().Add(programTime)
	tr, err := symex.Translate(build(t, "package p\n"+commonSrc+src).Func("F"), symex.Options{MaxIterations: 6, Deadline: deadline})
	if err != nil {
		return nil, err
	}
	return formulasOf(tr, deadline), nil
}

func formulasOf(tr *symex.Translation, deadline time.Time) *formulas {
	f := &formulas{Translation: tr, panics: fires(tr.Panics), unclear: fires(tr.Limits), misplaced: term.False(), deadline: deadline}
	for _, v := range tr.Vars {
		if v != tr.Params[0].Var && v != tr.Params[1].Var {
			f.choices = append(f.choices, v.Name())
		}
	}
	for _, p := range tr.Panics {
		if p.BeforeACall {
			f.misplaced = term.Or(f.misplaced, p.When)
		}
	}
	return f
}

// compare checks the formulas for the program src against what it did, with
// each pair of inputs, and returns how many they say something about.
func compare(t *testing.T, src string, optimised, plain []ran) int {
	t.Helper()
	f, err := translated(t, src)
	if err != nil {
		t.Logf("not translated: %v", err)
		return 0
	}
	compared := 0
	for i := range optimised {
		a, b := programInputs[i/len(programInputs)], programInputs[i%len(programInputs)]
		saysSomething := true
		for _, did := range slices.Compact([]ran{optimised[i], plain[i]}) {
			agrees, tells := f.agree(t, a, b, did)
			saysSomething = saysSomething && tells
			require.True(t, agrees, "with -programs.seed %d, a = %d and b = %d, Go gives %+v, which the formulas rule out, for\n%s",
				*programSeed, a, b, did, src)
		}
		if saysSomething {
			compared++
		}
	}
	return compared
}

// agree reports whether f allows the program to do what it did with a and b,
// and whether f says anything about those inputs at all.
func (f *formulas) agree(t *testing.T, a, b int8, did ran) (agrees, tells bool) {
	t.Helper()
	unclear, happened := f.unclear, f.panics
	if !did.Panicked {
		unclear = term.Or(unclear, f.misplaced)
		happened = term.And(term.Not(happened), term.Eq(f.Result, term.Int(64, int64(did.Result))))
	}
	env := term.Env{f.Params[0].Var.Name(): uint64(uint8(a)), f.Params[1].Var.Name(): uint64(uint8(b))}
	// Any way to make the choices will do, and most often these find one.
	for _, bits := range []uint64{0, ^uint64(0)} {
		for _, name := range f.choices {
			env[name] = bits
		}
		isUnclear := term.Eval(unclear, env) == 1
		if !isUnclear && term.Eval(happened, env) == 1 {
			return true, true
		}
		if len(f.choices) == 0 {
			return isUnclear, !isUnclear
		}
	}
	inputs := term.True()
	for _, p := range f.Params {
		inputs = term.And(inputs, term.Eq(p.Var, term.Const(p.Var.Sort(), env[p.Var.Name()])))
	}
	_, isUnclear, err := solve.Check(f.deadline, inputs, unclear)
	if err != nil || isUnclear {
		return true, false
	}
	_, possible, err := solve.Check(f.deadline, inputs, happened)
	return possible || err != nil, err == nil
}

func fires(sites []symex.Site) *term.Term {
	either := term.False()
	for _, s := range sites {
		either = term.Or(either, s.When)
	}
	return either
}

// runPrograms compiles the programs with flags, and returns what each does
// with each pair of inputs.
func runPrograms(t *testing.T, programs []string, flags ...string) [][]ran {
	t.Helper()
	var src strings.Builder
	src.WriteString(`package main

import (
	"encoding/json"
	"os"
)

type ran struct {
	Panicked bool
	Result   int
}

func run(f func(a, b int8) int, a, b int8) (did ran) {
	defer func() {
		if recover() != nil {
			did = ran{Panicked: true}
		}
	}()
	return ran{Result: f(a, b)}
}

func main() {
	var all [][]ran
	for _, f := range programs {
		var did []ran
		for _, a := range inputs {
			for _, b := range inputs {
				did = append(did, run(f, a, b))
			}
		}
		all = append(all, did)
	}
	if err := json.NewEncoder(os.Stdout).Encode(all); err != nil {
		panic(err)
	}
}
`)
	fmt.Fprintf(&src, "\nvar inputs = %#v\n\nvar programs = []func(a, b int8) int{", programInputs)
	for i := range programs {
		fmt.Fprintf(&src, "F%d, ", i)
	}
	src.WriteString("}\n" + commonSrc)
	for i, p := range programs {
		src.WriteString("\n" + strings.Replace(p, "func F(", fmt.Sprintf("func F%d(", i), 1))
	}
	file := filepath.Join(t.TempDir(), "main.go")
	require.NoError(t, os.WriteFile(file, []byte(src.String()), 0o600))

	var stdout, stderr bytes.Buffer
	cmd := exec.Command("go", append(append([]string{"run"}, flags...), file)...)
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	require.NoError(t, cmd.Run(), "%s", &stderr)
	var did [][]ran
	require.NoError(t, json.Unmarshal(stdout.Bytes(), &did))
	return did
}

// programmer writes a random program, line by line.
type programmer struct {
	*rand.Rand
	lines  strings.Builder
	indent int
	made   int
	vars   map[string][]string // the names in scope, by type
	budget int                 // how many more statements to write
	loops  int                 // how many loops this is in
	inFunc bool                // in a closure, where only simple statements are written
	theme  *theme              // or nil
	deep   int                 // how many number expressions this is inside
	began  bool                // whether every type has a variable
}

// randomProgram returns func F(a, b int8) int, which returns a mix of all its
// variables' values.
func randomProgram(r *rand.Rand, theme *theme) string {
	p := &programmer{Rand: r, theme: theme, indent: 1, vars: map[string][]string{}, budget: 5 + r.IntN(8)}
	p.declare("int", "int(a)")
	p.declare("int", "int(b)")
	p.declare("[]int", "[]int{%s, %s, %s}", p.number(1), p.number(1), p.number(1))
	p.declare("point", "point{%s, %s, %s}", p.number(1), p.number(1), p.slice())
	p.declare("[3]int", "[3]int{%s, %s}", p.number(1), p.number(1))
	p.declare("map[int]int", "map[int]int{0: %s, 1: %s}", p.number(1), p.number(1))
	p.declare("*int", "%s", p.address())
	if theme != nil {
		theme.begin(p)
	}
	p.closure()
	p.began = true
	for p.budget > 0 {
		p.statement()
	}
	for _, x := range p.vars["int"] {
		p.line("out = out*3 + %s", x)
	}
	for _, s := range p.vars["[]int"] {
		p.line("for _, v := range %s {\n\t\tout = out*3 + v\n\t}", s)
	}
	for _, s := range p.vars["point"] {
		p.line("out = out*3 + %s.x + 5*%s.y + 7*len(%s.s)", s, s, s)
	}
	for _, s := range p.vars["[3]int"] {
		p.line("out = out*3 + %s[0] + 5*%s[1] + 7*%s[2]", s, s, s)
	}
	for _, m := range p.vars["map[int]int"] {
		p.line("out = out*3 + %s[0] + 5*%s[1] + 7*len(%s)", m, m, m)
	}
	if theme != nil {
		theme.end(p)
	}
	return "func F(a, b int8) (out int) {\n\ttype point struct {\n\t\tx, y int\n\t\ts    []int\n\t}\n" + p.lines.String() + "\treturn out\n}\n"
}

func (p *programmer) line(format string, args ...any) {
	p.lines.WriteString(strings.Repeat("\t", p.indent) + fmt.Sprintf(format, args...) + "\n")
}

// declare makes a variable of type typ and returns its name.
func (p *programmer) declare(typ, value string, args ...any) string {
	name := fmt.Sprintf("v%d", p.made)
	p.made++
	p.line("%s := %s", name, fmt.Sprintf(value, args...))
	p.line("_ = %s", name)
	p.vars[typ] = append(p.vars[typ], name)
	return name
}

func pick(p *programmer, from ...string) string { return from[p.IntN(len(from))] }

func (p *programmer) one(typ string) string { return pick(p, p.vars[typ]...) }

func (p *programmer) slice() string {
	if len(p.vars["point"]) > 0 && p.IntN(4) == 0 {
		return p.one("point") + ".s"
	}
	return p.one("[]int")
}

// index returns an index that is often in range, but not always.
func (p *programmer) index() string {
	if p.IntN(3) == 0 {
		return fmt.Sprintf("(%s+%s)&%d", p.one("int"), p.number(1), 1+2*p.IntN(2))
	}
	return pick(p, "0", "1", "2")
}

// number returns an int expression. One with a call in it may change what the
// rest of it reads.
func (p *programmer) number(depth int) string {
	p.deep++
	defer func() { p.deep-- }()
	if depth == 0 || p.deep > 3 || p.IntN(4) == 0 {
		return pick(p, p.one("int"), fmt.Sprint(p.IntN(9)-3))
	}
	if p.themed(1) {
		return p.theme.number(p)
	}
	choices := []func() string{
		func() string { return p.one("int") },
		func() string {
			return fmt.Sprintf("(%s %s %s)", p.number(depth-1), pick(p, "+", "-", "*", "&", "^"), p.number(depth-1))
		},
	}
	if p.began {
		choices = append(choices,
			func() string { return fmt.Sprintf("%s[%s]", p.slice(), p.index()) },
			func() string { return fmt.Sprintf("len(%s)", p.slice()) },
			p.entry,
			func() string { return fmt.Sprintf("%s[%s]", p.one("[3]int"), p.index()) },
			func() string { return p.one("point") + pick(p, ".x", ".y") },
			func() string { return "*" + p.one("*int") },
			func() string { return p.one("func() int") + "()" },
		)
	}
	return choices[p.IntN(len(choices))]()
}

func (p *programmer) condition() string {
	if p.themed(1) {
		return p.theme.condition(p)
	}
	return fmt.Sprintf("%s %s %s", p.number(1), pick(p, "<", "<=", "==", "!="), p.number(1))
}

// address returns a pointer to an int that something else holds.
func (p *programmer) address() string {
	return "&" + pick(p, p.one("int"), p.one("[]int")+"[1]", p.one("point")+".x", p.one("[3]int")+"[1]", p.one("point")+".s[0]")
}

// place returns somewhere to assign an int.
func (p *programmer) place() string {
	return pick(p, p.one("int"), "*"+p.one("*int"), p.one("point")+pick(p, ".x", ".y"),
		fmt.Sprintf("%s[%s]", p.slice(), p.index()), fmt.Sprintf("%s[%s]", p.one("[3]int"), p.index()),
		p.entry())
}

// entry returns an entry of a map. There are few keys, as a loop over a map
// that keeps getting new ones may never end.
func (p *programmer) entry() string {
	return fmt.Sprintf("%s[(%s)&3]", p.one("map[int]int"), p.number(1))
}

// newSlice returns a slice expression, which mostly shares an array.
func (p *programmer) newSlice() string {
	s, choice := p.slice(), p.IntN(6)
	if choice > 3 && (p.inFunc || p.loops > 1) { // or it could grow without end
		choice = 0
	}
	switch choice {
	case 0:
		return s
	case 1:
		return s + pick(p, "[:1]", "[1:]", "[:2]", "[1:2]", "[:0]", "[:1:1]", "[:1:2]")
	case 2:
		return fmt.Sprintf("append(%s%s, %s)", s, pick(p, "[:1]", "[:2]", "[1:2]", "[:1:1]"), p.number(1))
	case 3:
		return fmt.Sprintf("[]int{%s, %s}", p.number(1), p.number(1))
	case 4:
		return fmt.Sprintf("append(%s, %s)", s, p.number(1))
	}
	return fmt.Sprintf("append(%s, %s[:1]...)", s, p.slice())
}

// closure declares a function that changes variables outside it.
func (p *programmer) closure() {
	name := fmt.Sprintf("v%d", p.made)
	p.made++
	p.line("%s := func() int {", name)
	was := p.inFunc
	p.inFunc = true
	p.inside(func() {
		p.simple()
		p.line("return %s", p.number(1))
	})
	p.inFunc = was
	p.line("}")
	p.line("_ = %s", name)
	p.vars["func() int"] = append(p.vars["func() int"], name)
}

// inside writes a block, whose variables go when it ends.
func (p *programmer) inside(write func()) {
	outer := map[string][]string{}
	for typ, names := range p.vars {
		outer[typ] = names[:len(names):len(names)]
	}
	p.indent++
	write()
	p.indent--
	p.vars = outer
}

func (p *programmer) block() {
	p.inside(func() {
		for range 1 + p.IntN(2) {
			p.statement()
		}
	})
}

func (p *programmer) statement() {
	p.budget--
	if p.budget < 0 {
		p.simple()
		return
	}
	if p.IntN(3) == 0 && p.themed(1) {
		p.theme.block(p)
		return
	}
	switch p.IntN(12) {
	case 0:
		p.line("if %s {", p.condition())
		p.block()
		p.line("} else {")
		p.block()
		p.line("}")
	case 1:
		p.loop(fmt.Sprintf("for n := 0; n < %d; n++ {\n%si := n", 1+p.IntN(3), strings.Repeat("\t", p.indent+1)))
	case 2:
		p.loop(fmt.Sprintf("for i, v := range %s {\n%s_ = v", p.slice(), strings.Repeat("\t", p.indent+1)))
	case 3:
		p.loop(fmt.Sprintf("for i, v := range %s {\n%s_ = v", p.one("map[int]int"), strings.Repeat("\t", p.indent+1)))
	case 4:
		if p.loops > 0 {
			p.line("if %s {\n%s\t%s\n%s}", p.condition(), strings.Repeat("\t", p.indent), pick(p, "break", "continue"), strings.Repeat("\t", p.indent))
			return
		}
		p.closure()
	case 5:
		if p.loops > 0 {
			p.simple()
			return
		}
		p.line("defer func() {")
		p.inside(func() {
			if p.IntN(3) == 0 {
				p.line("_ = recover()")
			}
			p.simple()
			p.line("out += %s", p.number(1))
		})
		p.line("}()")
	default:
		p.simple()
	}
}

func (p *programmer) loop(head string) {
	p.line("%s", head)
	p.loops++
	p.inside(func() {
		p.line("_ = i")
		p.vars["int"] = append(p.vars["int"], "i")
		for range 1 + p.IntN(2) {
			p.statement()
		}
	})
	p.loops--
	p.line("}")
}

// simple writes a statement with no block of its own.
func (p *programmer) simple() {
	if p.themed(2) {
		p.theme.simple(p)
		return
	}
	switch p.IntN(12) {
	case 0, 1:
		p.line("%s = %s", p.place(), p.number(2))
	case 2:
		p.line("%s, %s = %s, %s", p.place(), p.place(), p.number(1), p.number(1))
	case 3:
		p.line("%s %s %s", p.place(), pick(p, "+=", "-=", "*="), p.number(1))
	case 4:
		p.line("%s = %s", p.slice(), p.newSlice())
	case 5:
		p.declare("[]int", "%s", p.newSlice())
	case 6:
		p.line("%s = %s", p.one("*int"), p.address())
	case 7:
		p.line("copy(%s, %s)", p.slice(), p.slice())
	case 8:
		p.line("delete(%s, %s)", p.one("map[int]int"), p.number(1))
	case 9:
		p.declare("point", "%s", p.one("point"))
	case 10:
		p.declare("[3]int", "%s", p.one("[3]int"))
	case 11:
		p.declare("int", "%s", p.number(2))
	}
}
