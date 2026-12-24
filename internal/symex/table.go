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
			return c.source(outer, user, name), user
		}
	}
	return at.table, pick
}

// contents returns the table made, which user reads, without a row chosen.
func (c *captures) contents(made ssa.Value, user ssa.Instruction, name string) *table {
	literal, mem, steps := c.literal(made, user, name)
	tb := &table{setUp: steps}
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

// literal returns what v holds when user, in the same function, uses it, the
// memory that leads to, and the steps that work it out. It gives up unless
// they do so in one go from constants, and nothing changes any of it afterwards.
func (c *captures) literal(v ssa.Value, user ssa.Instruction, name string) (value, memory, []ssa.Instruction) {
	steps := settingUp(v.Parent(), v)
	if len(steps) == 0 {
		c.giveUp(name)
	}
	c.checkSetBefore(steps, user, name)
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

	what := "the table that " + name + " comes from"
	n := c.ex.t.outside
	c.ex.t.carryOut(c.notDone(steps, name), n, nil, what)
	settled(steps[0].Parent(), v.Pos(), n.mem, n.env[v], what)
	if keepsState(n, steps) {
		c.giveUp(name)
	}
	return n.env[v], n.mem, steps
}

// keepsState reports whether steps, carried out in n, make anything that leads to
// a closure. Calling one can change the variables it uses, and so what the next
// call gives.
func keepsState(n *node, steps []ssa.Instruction) bool {
	var made []value
	for _, step := range steps {
		if v, ok := step.(ssa.Value); ok {
			made = append(made, n.env[v])
		}
	}
	found := false
	reachableFrom(n.mem, func(v value) {
		if f, ok := v.(*funcVal); ok {
			found = found || slices.ContainsFunc(f.funcs, func(c closure) bool { return len(c.free) > 0 })
		}
	}, made...)
	return found
}

// checkSetBefore gives up unless all of steps are over when user runs. One that
// isn't changes what user has already read.
func (c *captures) checkSetBefore(steps []ssa.Instruction, user ssa.Instruction, name string) {
	if slices.ContainsFunc(steps, func(step ssa.Instruction) bool { return !comesBefore(step, user) }) {
		c.giveUp(name)
	}
}

// notDone returns those of steps that haven't been carried out yet, and counts
// them as done. Doing one twice would make two variables of one, so that two
// pointers to it would differ. It gives up if one left to do comes before a
// change that is already made, as it would see that too early.
func (c *captures) notDone(steps []ssa.Instruction, name string) []ssa.Instruction {
	done := c.ex.t.outsideDone
	var left []ssa.Instruction
	for _, step := range steps {
		if !done[step] {
			left = append(left, step)
			continue
		}
		_, isCall := step.(ssa.CallInstruction)
		if len(left) > 0 && (isCall || writesTo(step) != nil) {
			c.giveUp(name)
		}
	}
	for _, step := range left {
		done[step] = true
	}
	return left
}
