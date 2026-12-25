package symex

import (
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// A table-driven test often runs each row as a subtest, named by the row:
//
//	for _, tt := range tests {
//		t.Run(tt.name, func(t *testing.T) {
//			prove.ForAll(t, func(x int) { prove.Check(tt.f(x) == 0) })
//		})
//	}
//
// The name of the t that ForAll is given then says which row the test has got
// to. A row is only ruled out if t can't have the name it has on that row, so
// rows whose subtests may have the same name are all still covered.

// ruleOutRows works out which rows of tables the proof of prop can leave out,
// from the name of the test that is running. It leaves out none if it can't
// tell.
func (c *captures) ruleOutRows(prop *ssa.Function) {
	defer func() {
		r := recover()
		if _, ok := r.(*UnsupportedError); r != nil && !ok {
			panic(r)
		}
	}()
	names := []string{c.ex.t.opts.Test} // what may be left of it, for the tests further out
	if names[0] == "" {
		return
	}
	mayBe := map[ssa.Value][]int{}
	defer func() { c.ex.t.rowsLeft = mayBe }()
	run := c.runOf(testGivenWith(c.made[prop.Parent()]), c.made[prop.Parent()])
	for run != nil {
		by, rows := c.namesOf(run)
		var left []string
		var possible []int
		for i, row := range rows {
			before := withoutLast(names, row)
			if len(before) > 0 {
				possible = append(possible, i)
			}
			left = append(left, before...)
		}
		if len(left) == 0 { // a name that this doesn't understand
			clear(mayBe)
			return
		}
		if by != nil {
			mayBe[by] = possible
		}
		names = left
		run = c.runOf(run.Call.Args[0], run)
	}
}

// testGivenWith returns the test that a proof is given along with made, its
// property, or nil if made is used for anything else.
func testGivenWith(made *ssa.MakeClosure) ssa.Value {
	if made == nil {
		return nil
	}
	arg, ok := onlyUse(made).(*ssa.MakeInterface)
	if !ok {
		return nil
	}
	call, ok := onlyUse(arg).(*ssa.Call)
	if !ok || call.Call.StaticCallee() == nil || call.Call.StaticCallee().Pkg == nil || call.Call.StaticCallee().Pkg.Pkg.Path() != assumePkg {
		return nil
	}
	if test, ok := call.Call.Args[0].(*ssa.MakeInterface); ok {
		return test.X
	}
	return nil
}

// onlyUse returns the one instruction that uses v, or nil if there are more.
func onlyUse(v ssa.Value) ssa.Instruction {
	var only ssa.Instruction
	for _, use := range *v.Referrers() {
		if _, ok := use.(*ssa.DebugRef); ok {
			continue
		}
		if only != nil {
			return nil
		}
		only = use
	}
	return only
}

// runOf returns the call to t.Run that made test, which user uses, by giving it
// to the function that has test as its parameter. It returns nil if there is
// none, or that function is used in any other way.
func (c *captures) runOf(test ssa.Value, user ssa.Instruction) *ssa.Call {
	if load, ok := test.(*ssa.UnOp); ok {
		addr, isVar := load.X.(*ssa.Alloc)
		if free, ok := load.X.(*ssa.FreeVar); ok {
			addr, isVar = c.declared(free, free.Name()), true
			user = c.made[addr.Parent()]
		}
		if !isVar {
			return nil
		}
		test, _ = source(addr, user)
	}
	param, ok := test.(*ssa.Parameter)
	if !ok || param.Parent().Parent() == nil {
		return nil
	}
	made := c.made[param.Parent().Parent()]
	if made == nil {
		return nil
	}
	call, ok := onlyUse(made).(*ssa.Call)
	if !ok || call.Call.StaticCallee() == nil || call.Call.StaticCallee().String() != "(*testing.T).Run" {
		return nil
	}
	return call
}

// namesOf returns the name that run gives its subtest on each row of the table
// that it comes from, and what picks the row. A name that is always the same is
// given as one row that nothing picks.
func (c *captures) namesOf(run *ssa.Call) (by ssa.Value, names []string) {
	// It has its own translator, as the property may not use this table.
	t := newTranslator(Options{Deadline: c.ex.t.opts.Deadline})
	t.shared, t.zones, t.covered = c.ex.t.shared, c.ex.t.zones, term.True()
	apart := &captures{ex: &exec{t: t, fn: c.ex.fn}, mem: memory{}, seen: map[*ssa.Alloc]*object{}, made: c.made}

	name := apart.value(run.Call.Args[1], run, "the subtest's name").(*sliceVal)
	t.checkAnswers()
	switch len(t.rows) {
	case 0:
		return nil, []string{apart.text(name, term.Env{})}
	case 1:
		row := t.rows[0]
		for at, tb := range t.tables {
			if tb.row.Index == row.Index {
				by = at.by
			}
		}
		for _, i := range row.Of {
			names = append(names, apart.text(name, term.Env{row.Index.Name(): uint64(i)}))
		}
		return by, names
	}
	c.giveUp("the subtest's name")
	return nil, nil
}

// text returns the string that s is when rows has which row each table is at.
func (c *captures) text(s *sliceVal, rows term.Env) string {
	mem := c.ex.t.outside.mem
	var bytes []byte
	for i := range term.Eval(s.len, rows) {
		b := mem.load(mem.slot(s, term.Int(64, int64(i)))).(*term.Term)
		bytes = append(bytes, byte(term.Eval(b, rows)))
	}
	return string(bytes)
}

// withoutLast returns what may come before a subtest that is run as name, in
// each of tests, the names of tests that it may be in.
func withoutLast(tests []string, name string) []string {
	var before []string
	for _, test := range tests {
		last := "/" + rewritten(name)
		if outer, ok := strings.CutSuffix(test, last); ok {
			before = append(before, outer)
		}
		// Go adds a number to the name if it has been used before.
		if i := strings.LastIndexByte(test, '#'); i >= 0 && isNumber(test[i+1:]) {
			if outer, ok := strings.CutSuffix(test[:i], last); ok {
				before = append(before, outer)
			}
		}
	}
	return before
}

func isNumber(s string) bool {
	return !strings.ContainsFunc(s, func(r rune) bool { return r < '0' || r > '9' })
}

// nameSpaces holds what testing takes for a space in the name of a subtest.
var nameSpaces = []rune("\t\n\v\f\r \u0085\u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000")

// rewritten returns name as testing shows it in the name of a subtest.
func rewritten(name string) string {
	var out strings.Builder
	for _, r := range name {
		switch {
		case slices.Contains(nameSpaces, r):
			out.WriteByte('_')
		case !strconv.IsPrint(r):
			out.WriteString(strings.Trim(strconv.QuoteRune(r), "'"))
		default:
			out.WriteRune(r)
		}
	}
	return out.String()
}
