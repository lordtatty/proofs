package symex

import (
	"fmt"
	"go/constant"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// Row says that a property uses a row of a table, such as the loop variable
// of a table-driven test. A proof covers every row, as nothing in the source
// says which one the test has got to.
type Row struct {
	Name  string     // of a variable that comes from the row
	Index *term.Term // which row it is, from 0
	Count int        // how many there are
}

// table is a slice, array or map literal, and which of its rows is in use.
type table struct {
	row  Row
	vals []value
	keys []value // for a map
}

// at returns the one of vals that is in the row in use.
func (tb *table) at(vals []value) value {
	var conds []*term.Term
	for i := range vals {
		conds = append(conds, term.Eq(tb.row.Index, term.Int(64, int64(i))))
	}
	return firstWhere(conds, vals)
}

// place is where code picks a row. Everything picked there is from the same
// one.
type place struct{ table, by ssa.Value }

// tableAt returns the table at, for the variable called name.
func (c *captures) tableAt(at place, name string) *table {
	t := c.ex.t
	if tb, ok := t.tables[at]; ok {
		return tb
	}
	tb := c.contents(at, name)
	count := len(tb.vals)
	if k, ok := at.by.(*ssa.Const); ok { // always the same row
		i, exact := constant.Int64Val(k.Value)
		if !exact || i < 0 || i >= int64(count) {
			c.giveUp(name)
		}
		tb.row = Row{Name: name, Index: term.Int(64, i), Count: count}
		t.tables[at] = tb
		return tb
	}
	tb.row = Row{Name: name, Index: term.Var(fmt.Sprintf("row#%d", len(t.rows)), term.BV(64)), Count: count}
	t.covered = term.And(t.covered, term.Ult(tb.row.Index, term.Int(64, int64(count))))
	t.tables[at], t.rows = tb, append(t.rows, tb.row)
	return tb
}

// contents returns the table at reads its rows from, without a row chosen.
func (c *captures) contents(at place, name string) *table {
	tb := &table{}
	made := at.table
	if load, ok := made.(*ssa.UnOp); ok {
		if free, ok := load.X.(*ssa.FreeVar); ok {
			outer := c.declared(free, name)
			made = c.source(outer, c.made[outer.Parent()], name)
		}
	}
	literal, mem := c.literal(made, name)
	switch v := literal.(type) {
	case *sliceVal:
		if v.len.Kind() != term.KindConst {
			c.giveUp(name)
		}
		for i := range v.len.Value() {
			tb.vals = append(tb.vals, mem.load(mem.slot(v, term.Int(64, int64(i)))))
		}
	case *compositeVal:
		tb.vals = v.parts
	case *pointerVal:
		switch v := mem.load(v).(type) {
		case *compositeVal:
			tb.vals = v.parts
		case *mapVal:
			for _, s := range v.slots {
				tb.keys, tb.vals = append(tb.keys, s.key), append(tb.vals, s.val)
			}
		}
	}
	if len(tb.vals) == 0 {
		c.giveUp(name)
	}
	return tb
}

// literal returns what v holds, and the memory that leads to. It gives up
// unless v is worked out in one go from constants, and nothing changes any of
// it afterwards.
func (c *captures) literal(v ssa.Value, name string) (value, memory) {
	steps := settingUp(v.Parent(), v)
	uses := &uses{throughLoads: true, seen: map[ssa.Value]bool{}, copies: map[ssa.Value]bool{}}
	for _, instr := range steps {
		if _, chosen := instr.(*ssa.Phi); chosen || instr.Block() != steps[0].Block() {
			c.giveUp(name)
		}
		for _, operand := range instr.Operands(nil) {
			switch (*operand).(type) {
			case *ssa.Parameter, *ssa.FreeVar:
				c.giveUp(name)
			}
		}
		made, ok := instr.(ssa.Value)
		if !ok || made.Referrers() == nil || !holdsReference(made.Type()) {
			continue
		}
		for _, use := range *made.Referrers() {
			if slices.Contains(steps, use) || uses.reads(use, made) {
				continue
			}
			if uses.noSource != nil {
				panic(noSource(uses.noSource, c.ex.fn, c.ex.fn.Pos()))
			}
			c.giveUp(name)
		}
	}
	if len(steps) == 0 {
		c.giveUp(name)
	}

	what := "the table that " + name + " comes from"
	n := &node{reach: term.True(), env: env{}, mem: memory{}}
	c.ex.t.carryOut(steps, n, nil, what)
	settled(steps[0].Parent(), v.Pos(), n.mem, n.env[v], what)
	return n.env[v], n.mem
}
