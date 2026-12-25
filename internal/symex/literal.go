package symex

import (
	"fmt"
	"go/token"
	"path/filepath"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// literal is a value that a function around the property works out in one go
// from constants, such as a table, a list or context.Background().
type literal struct {
	val   value
	mem   memory            // which val leads to, and which never changes
	steps []ssa.Instruction // what works it out
}

// literal returns what v is when user, in the same function, uses it, for the
// variable called name. It gives up unless v is worked out in one go from
// constants, and nothing changes any of it afterwards.
func (c *captures) literal(v ssa.Value, user ssa.Instruction, name string) literal {
	steps := settingUp(v.Parent(), v)
	if len(steps) == 0 {
		c.giveUp(name)
	}
	c.checkSetBefore(steps, user, name)
	for _, instr := range steps {
		if instr.Block() != steps[0].Block() || !onlyNeedsConstants(instr) {
			c.giveUp(name)
		}
	}
	n := c.ex.t.outside
	c.carryOut(c.notDone(steps, name), n, name)
	c.checkOnlyRead(steps, n, name)
	settled(steps[0].Parent(), v.Pos(), n.mem, n.env[v], name)
	if keepsState(n, steps) {
		c.giveUp(name)
	}
	return literal{n.env[v], n.mem, steps}
}

// onlyNeedsConstants reports whether what instr does is settled by constants and
// the other instructions it uses.
func onlyNeedsConstants(instr ssa.Instruction) bool {
	if _, chosen := instr.(*ssa.Phi); chosen {
		return false
	}
	return !slices.ContainsFunc(instr.Operands(nil), func(operand *ssa.Value) bool {
		switch (*operand).(type) {
		case *ssa.Parameter, *ssa.FreeVar:
			return true
		}
		return false
	})
}

// carryOut is translator.carryOut, but says that it is for the variable called
// name if it gives up.
func (c *captures) carryOut(steps []ssa.Instruction, n *node, name string) {
	defer func() {
		r := recover()
		if r == nil {
			return
		}
		if e, ok := r.(*UnsupportedError); ok && !e.NoSource {
			what := "a property that uses " + name + " from outside it, as working that out needs " + e.What
			pos, through := e.inPackageOf(c.ex.fn)
			if through != "" {
				what += " in the call to " + through
			}
			if pos.IsValid() {
				what += fmt.Sprintf(" (at %s:%d)", filepath.Base(pos.Filename), pos.Line)
			}
			unsupported(c.ex.fn, c.ex.fn.Pos(), what)
		}
		panic(r)
	}()
	c.ex.t.carryOut(steps, n, nil, name)
}

// inPackageOf returns where fn's package led to e, and the call there that did, if
// that isn't where e is. If the package has no part in it, it returns where e is.
func (e *UnsupportedError) inPackageOf(fn *ssa.Function) (pos token.Position, through string) {
	dir := filepath.Dir(position(fn, fn.Pos()).Filename)
	if filepath.Dir(e.Pos.Filename) == dir {
		return e.Pos, ""
	}
	for c := e.By; c != nil; c = c.Within {
		if filepath.Dir(c.Pos.Filename) == dir {
			return c.Pos, c.Name
		}
	}
	return e.Pos, ""
}

// checkOnlyRead gives up unless everything but steps, carried out in n, only
// reads what they made.
func (c *captures) checkOnlyRead(steps []ssa.Instruction, n *node, name string) {
	uses := &uses{throughLoads: true, seen: map[ssa.Value]bool{}, copies: map[ssa.Value]bool{}}
	for _, instr := range steps {
		made, ok := instr.(ssa.Value)
		if !ok || made.Referrers() == nil || !holdsReference(made.Type()) || !leadsToVariable(n, made) {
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
}

// leadsToVariable reports whether v leads to anything in n's memory. What
// context.Background returns, say, doesn't, so nothing can change it.
func leadsToVariable(n *node, v ssa.Value) bool {
	for obj := range reachableFrom(n.mem, func(value) {}, n.env[v]) {
		if _, ok := n.mem[obj]; ok || isExpression(obj) {
			return true
		}
	}
	return false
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
// pointers to it would differ. It gives up if one left to do may read a variable
// before a change that is already made, as it would see that too early.
func (c *captures) notDone(steps []ssa.Instruction, name string) []ssa.Instruction {
	done := c.ex.t.outsideDone
	var left []ssa.Instruction
	reads := false // whether one of left may read a variable
	for _, step := range steps {
		if !done[step] {
			left = append(left, step)
			switch step.(type) {
			case *ssa.Alloc, *ssa.MakeMap, *ssa.FieldAddr, *ssa.IndexAddr:
			default:
				reads = true
			}
			continue
		}
		_, isCall := step.(ssa.CallInstruction)
		if reads && (isCall || writesTo(step) != nil) {
			c.giveUp(name)
		}
	}
	for _, step := range left {
		done[step] = true
	}
	return left
}
