package symex

import (
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// frame is a point the code has reached in one function: after instr in n.
type frame struct {
	ex    *exec
	n     *node
	instr ssa.Instruction
}

// inUse returns every variable the code may still read or write once each of
// frames carries on, starting with mem, and what others lead to.
func inUse(frames []frame, mem memory, others ...value) map[*object]bool {
	vals := slices.Clone(others)
	for _, f := range frames {
		if f.ex.stoppable != nil { // recover may return what the panic holds
			vals = append(vals, pointerTo(f.ex.stoppable))
		}
		if f.ex.deferred != nil {
			// A panic may lead to what liveAfter doesn't know of.
			vals = append(vals, slices.Collect(maps.Values(f.n.env))...)
			vals = append(vals, pointerTo(f.ex.deferred))
			continue
		}
		live := liveAfter(f.instr)
		for v, val := range f.n.env {
			if live[v] {
				vals = append(vals, val)
			}
		}
	}
	return reachableFrom(mem, func(value) {}, vals...)
}

// reachableFrom calls visit with each of vals and every value that they lead
// to in mem, and returns the variables on the way.
func reachableFrom(mem memory, visit func(value), vals ...value) map[*object]bool {
	found := map[*object]bool{}
	var walk func(v value)
	walk = func(v value) {
		visit(v)
		p, ok := v.(*pointerVal)
		if !ok {
			for _, part := range inside(v) {
				walk(part)
			}
			return
		}
		for _, tg := range p.targets {
			if !found[tg.obj] {
				found[tg.obj] = true
				walk(mem[tg.obj])
				walk(tg.obj.fixed)
			}
		}
	}
	for _, v := range vals {
		walk(v)
	}
	return found
}

// inside returns the values v holds directly, other than through a pointer.
func inside(v value) []value {
	switch v := v.(type) {
	case *compositeVal:
		return v.parts
	case *sliceVal:
		return []value{v.array}
	case *unseenVal:
		return []value{v.since}
	case *interfaceVal:
		var held []value
		for _, h := range v.held {
			held = append(held, h.val)
		}
		return held
	case *funcVal:
		var free []value
		for _, c := range v.funcs {
			free = append(free, c.free...)
		}
		return free
	case *deferVal:
		var parts []value
		for _, d := range v.calls {
			parts = append(append(parts, d.callee), d.args...)
		}
		return parts
	case *mapIterator:
		return []value{v.ref}
	case *mapVal:
		var parts []value
		for _, s := range v.slots {
			parts = append(parts, s.key, s.val)
		}
		return parts
	case *errorVal:
		var wrapped []value
		for _, err := range v.wrapped {
			wrapped = append(wrapped, err)
		}
		return wrapped
	}
	return nil
}

// liveAfter returns the values set by the time instr has run that may still
// be used later.
func liveAfter(instr ssa.Instruction) map[ssa.Value]bool {
	b := instr.Block()
	live := liveOut(b.Parent())[b]
	for i := len(b.Instrs) - 1; b.Instrs[i] != instr; i-- {
		live = liveBefore(b.Instrs[i], live)
	}
	return live
}

// liveOut returns, for each block of fn, the values that may be used after
// it. It starts from none and works backwards from uses until nothing more
// is added, which takes several rounds where there are loops.
func liveOut(fn *ssa.Function) map[*ssa.BasicBlock]map[ssa.Value]bool {
	out := map[*ssa.BasicBlock]map[ssa.Value]bool{}
	for changed := true; changed; {
		changed = false
		for _, b := range slices.Backward(fn.Blocks) {
			live := map[ssa.Value]bool{}
			for _, succ := range b.Succs {
				in := out[succ]
				for _, instr := range slices.Backward(succ.Instrs) {
					in = liveBefore(instr, in)
				}
				maps.Copy(live, in)
				// A phi uses only the value for the edge taken.
				for _, instr := range succ.Instrs {
					if phi, ok := instr.(*ssa.Phi); ok {
						live[phi.Edges[predIndex(succ, b)]] = true
					}
				}
			}
			if len(live) > len(out[b]) {
				out[b] = live
				changed = true
			}
		}
	}
	return out
}

// liveBefore returns the live values before instr, given those after it.
func liveBefore(instr ssa.Instruction, after map[ssa.Value]bool) map[ssa.Value]bool {
	live := maps.Clone(after)
	if live == nil {
		live = map[ssa.Value]bool{}
	}
	if v, ok := instr.(ssa.Value); ok {
		delete(live, v)
	}
	if _, isPhi := instr.(*ssa.Phi); isPhi {
		return live
	}
	for _, op := range instr.Operands(nil) {
		if *op != nil {
			live[*op] = true
		}
	}
	return live
}
