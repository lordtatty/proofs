package symex

import (
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// captures works out what a property uses from the functions around it. Those
// aren't followed, so it only accepts variables that are sure to hold the same
// value, or a row of the same table, whenever the property runs.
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
		mem:  t.seenMem,
		seen: t.seen,
		made: map[*ssa.Function]*ssa.MakeClosure{},
	}
	defer func() { maps.Copy(mem, t.seenMem) }()
	for inner := fn; inner.Parent() != nil; inner = inner.Parent() {
		c.made[inner.Parent()] = makerOf(inner)
	}
	if fn.Parent() != nil {
		c.ruleOutRows(fn)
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
	if isForTests(fn.FreeVars[i].Type().Underlying().(*types.Pointer).Elem()) {
		unsupported(c.ex.fn, c.ex.fn.Pos(), "a property that uses "+name+", as a proof works out what the code does without running the test; "+insteadOfTest)
	}
	addr := c.declared(fn.FreeVars[i], name)
	if obj, ok := c.seen[addr]; ok {
		return pointerTo(obj)
	}
	user := c.made[addr.Parent()]
	if _, ok := source(addr, user); !ok && isBuiltInPlace(addr) {
		return c.literal(addr, user, name).val
	}
	obj := &object{name: name, touched: newTouched()}
	c.seen[addr] = obj // first, as a function may use the variable it is in
	c.mem[obj] = c.held(addr, user, name)
	return pointerTo(obj)
}

// insteadOfTest is what a property can do rather than use a *testing.T.
const insteadOfTest = "say what must be true with prove.Check, not t or an assert package, and make a mock with &MockStore{}, not NewMockStore(t)"

// isForTests reports whether typ is a *testing.T or the like, or what testify
// makes from one.
func isForTests(typ types.Type) bool {
	if ptr, ok := types.Unalias(typ).(*types.Pointer); ok {
		typ = ptr.Elem()
	}
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj().Pkg() == nil {
		return false
	}
	switch named.Obj().Pkg().Path() {
	case "testing":
		return slices.Contains([]string{"T", "B", "F", "TB"}, named.Obj().Name())
	case "github.com/stretchr/testify/assert", "github.com/stretchr/testify/require":
		return named.Obj().Name() == "Assertions"
	}
	return false
}

// declared returns where the variable that free is gets declared, in a function
// around the property.
func (c *captures) declared(free *ssa.FreeVar, name string) *ssa.Alloc {
	bound := makerOf(free.Parent()).Bindings[slices.Index(free.Parent().FreeVars, free)]
	switch bound := bound.(type) {
	case *ssa.FreeVar:
		return c.declared(bound, name)
	case *ssa.Alloc:
		return bound
	}
	c.giveUp(name)
	return nil
}

// isBuiltInPlace reports whether addr is a struct or array, whose literal sets
// one part of the variable at a time.
func isBuiltInPlace(addr *ssa.Alloc) bool {
	switch addr.Type().Underlying().(*types.Pointer).Elem().Underlying().(type) {
	case *types.Struct, *types.Array:
		return true
	}
	return false
}

// held returns what the variable at addr holds when user runs.
func (c *captures) held(addr *ssa.Alloc, user ssa.Instruction, name string) value {
	from, ok := source(addr, user)
	switch {
	case ok:
		return c.value(from, user, name)
	case isBuiltInPlace(addr):
		made := c.literal(addr, user, name)
		return made.mem.load(made.val.(*pointerVal))
	}
	c.giveUp(name)
	return nil
}

// source returns where the value that the variable at addr holds when user runs
// comes from, if it is only set once.
func source(addr *ssa.Alloc, user ssa.Instruction) (from ssa.Value, ok bool) {
	set := onlyStore(addr)
	if set == nil || !comesBefore(set, user) {
		return nil, false
	}
	if set.Block() != addr.Block() && inLoop(set.Block()) { // it may hold what an earlier round set
		return nil, false
	}
	return set.Val, true
}

// inLoop reports whether b can run more than once in a call.
func inLoop(b *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{}
	next := slices.Clone(b.Succs)
	for len(next) > 0 {
		at := next[len(next)-1]
		next = next[:len(next)-1]
		if at == b {
			return true
		}
		if !seen[at] {
			seen[at] = true
			next = append(next, at.Succs...)
		}
	}
	return false
}

// loaded returns what load, a use of a variable in a function around the
// property, reads from addr.
func (c *captures) loaded(addr ssa.Value, load ssa.Instruction, name string) value {
	switch addr := addr.(type) {
	case *ssa.Alloc:
		return c.held(addr, load, name)
	case *ssa.FreeVar:
		outer := c.declared(addr, name)
		return c.held(outer, c.made[outer.Parent()], name)
	case *ssa.FieldAddr:
		return c.loaded(addr.X, load, name).(*compositeVal).parts[addr.Field]
	case *ssa.IndexAddr:
		tb := c.tableAt(place{addr.X, addr.Index}, load, name)
		return tb.at(tb.vals)
	}
	c.giveUp(name)
	return nil
}

// value returns what v is when user, in the same function, uses it.
func (c *captures) value(v ssa.Value, user ssa.Instruction, name string) value {
	switch v := v.(type) {
	case *ssa.Const:
		return c.ex.constant(v)
	case *ssa.Function:
		return funcOf(v)
	case *ssa.ChangeType:
		return c.value(v.X, user, name)
	case *ssa.MakeClosure:
		made := c.closure(v.Fn.(*ssa.Function))
		return funcOf(made.fn, made.free...)
	case *ssa.UnOp:
		if v.Op == token.MUL {
			return c.loaded(v.X, v, name)
		}
	case *ssa.Index:
		tb := c.tableAt(place{v.X, v.Index}, v, name)
		return tb.at(tb.vals)
	case *ssa.Extract: // from a range loop
		if next, ok := v.Tuple.(*ssa.Next); ok && !next.IsString {
			tb := c.tableAt(place{next.Iter.(*ssa.Range).X, next}, next, name)
			if v.Index == 1 {
				return tb.at(tb.keys)
			}
			return tb.at(tb.vals)
		}
	}
	return c.literal(v, user, name).val
}

func (c *captures) giveUp(name string) {
	unsupported(c.ex.fn, c.ex.fn.Pos(), "a property that uses "+name+" from outside it, which isn't set just once, before it, to a value worked out from constants, a function or a row of a table of them")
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
	case *ssa.FieldAddr, *ssa.IndexAddr:
		part := use.(ssa.Value)
		return !slices.ContainsFunc(*part.Referrers(), func(use ssa.Instruction) bool { return !onlyReads(use, part) })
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
