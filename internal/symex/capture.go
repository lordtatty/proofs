package symex

import (
	"go/token"

	"golang.org/x/tools/go/ssa"
)

// captures works out what a property uses from the functions around it. Those
// aren't followed, so it only accepts variables that are sure to hold the same
// value whenever the property runs.
type captures struct {
	ex   *exec
	mem  memory
	seen map[*ssa.Alloc]*object
	// made has, for each function around the property, where it makes the
	// closure that is, or leads to, the property.
	made map[*ssa.Function]*ssa.MakeClosure
}

// captured returns fn, a property, with the values of its free variables, and
// adds what those lead to to mem.
func (t *translator) captured(fn *ssa.Function, mem memory) closure {
	c := captures{
		ex:   &exec{t: t, fn: fn},
		mem:  mem,
		seen: map[*ssa.Alloc]*object{},
		made: map[*ssa.Function]*ssa.MakeClosure{},
	}
	for inner := fn; inner.Parent() != nil; inner = inner.Parent() {
		c.made[inner.Parent()] = makerOf(inner)
	}
	return c.closure(fn)
}

// makerOf returns the instruction that makes a closure of fn, or nil if fn
// uses no variables from outside it.
func makerOf(fn *ssa.Function) *ssa.MakeClosure {
	for _, b := range fn.Parent().Blocks {
		for _, instr := range b.Instrs {
			if made, ok := instr.(*ssa.MakeClosure); ok && made.Fn == fn {
				return made
			}
		}
	}
	return nil
}

func (c *captures) closure(fn *ssa.Function) closure {
	var free []value
	for i := range fn.FreeVars {
		free = append(free, c.variable(fn, i))
	}
	return closure{fn: fn, free: free}
}

// variable returns a pointer to the variable that fn's free variable i is.
func (c *captures) variable(fn *ssa.Function, i int) value {
	name := fn.FreeVars[i].Name()
	made := makerOf(fn)
	for {
		outer, ok := made.Bindings[i].(*ssa.FreeVar)
		if !ok {
			break
		}
		fn = outer.Parent()
		for k, v := range fn.FreeVars {
			if v == outer {
				i = k
			}
		}
		made = makerOf(fn)
	}
	addr, ok := made.Bindings[i].(*ssa.Alloc)
	if !ok {
		c.giveUp(name)
	}
	if obj, ok := c.seen[addr]; ok {
		return pointerTo(obj)
	}
	set := onlyStore(addr)
	if set == nil || !comesBefore(set, c.made[addr.Parent()]) {
		c.giveUp(name)
	}
	obj := &object{name: name}
	c.seen[addr] = obj // first, as a function may use the variable it is in
	c.mem[obj] = c.value(set.Val, name)
	return pointerTo(obj)
}

func (c *captures) value(v ssa.Value, name string) value {
	switch v := v.(type) {
	case *ssa.Const:
		return c.ex.constant(v)
	case *ssa.Function:
		return funcOf(v)
	case *ssa.ChangeType:
		return c.value(v.X, name)
	case *ssa.MakeClosure:
		made := c.closure(v.Fn.(*ssa.Function))
		return funcOf(made.fn, made.free...)
	}
	c.giveUp(name)
	return nil
}

func (c *captures) giveUp(name string) {
	unsupported(c.ex.fn, c.ex.fn.Pos(), "a property that uses "+name+" from outside it, which isn't set just once, before it, to a constant or function")
}

// onlyStore returns the only instruction that may change the variable at addr,
// or nil if there may be others.
func onlyStore(addr *ssa.Alloc) *ssa.Store {
	var only *ssa.Store
	for _, use := range *addr.Referrers() {
		if s, ok := use.(*ssa.Store); ok && s.Addr == addr && s.Val != addr && only == nil {
			only = s
		} else if !onlyReads(use, addr) {
			return nil
		}
	}
	return only
}

// onlyReads reports whether use, and any closure that it makes, does no more
// with the variable at addr than read it.
func onlyReads(use ssa.Instruction, addr ssa.Value) bool {
	switch use := use.(type) {
	case *ssa.DebugRef:
		return true
	case *ssa.UnOp:
		return use.Op == token.MUL
	case *ssa.MakeClosure:
		for i, bound := range use.Bindings {
			if bound != addr {
				continue
			}
			inside := use.Fn.(*ssa.Function).FreeVars[i]
			for _, use := range *inside.Referrers() {
				if !onlyReads(use, inside) {
					return false
				}
			}
		}
		return true
	}
	return false
}

// comesBefore reports whether a always runs before b, in the same function.
func comesBefore(a, b ssa.Instruction) bool {
	if a.Block() != b.Block() {
		return a.Block().Dominates(b.Block())
	}
	for _, instr := range a.Block().Instrs {
		if instr == a {
			return true
		}
		if instr == b {
			return false
		}
	}
	return false
}
