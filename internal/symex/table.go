package symex

import (
	"fmt"
	"go/constant"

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

	setUp []ssa.Instruction // what works out the literal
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

// tableAt returns the table at, for the variable called name. pick reads the
// row from it.
func (c *captures) tableAt(at place, pick ssa.Instruction, name string) *table {
	t := c.ex.t
	made, user := c.madeAt(at, pick, name)
	if tb, ok := t.tables[at]; ok {
		c.checkSetBefore(tb.setUp, user, name)
		return tb
	}
	tb := c.contents(made, user, name)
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

// madeAt returns the literal that the table at is, and what uses it in the
// function that has the literal: pick, or the closure that pick is in.
func (c *captures) madeAt(at place, pick ssa.Instruction, name string) (made ssa.Value, user ssa.Instruction) {
	if load, ok := at.table.(*ssa.UnOp); ok {
		if free, ok := load.X.(*ssa.FreeVar); ok {
			outer := c.declared(free, name)
			user = c.made[outer.Parent()]
			from, ok := source(outer, user)
			if !ok {
				c.giveUp(name)
			}
			return from, user
		}
	}
	return at.table, pick
}

// contents returns the table made, which user reads, without a row chosen.
func (c *captures) contents(made ssa.Value, user ssa.Instruction, name string) *table {
	from := c.literal(made, user, name)
	mem, tb := from.mem, &table{setUp: from.steps}
	switch v := from.val.(type) {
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
