package symex

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// mapVal is what a map holds. The map itself is a pointer to it, as copies of
// a map share what they hold.
type mapVal struct {
	// slots has at most one slot in use for each key. A slot keeps its place
	// once made, and isn't used again after its entry is deleted.
	slots []slot
	size  *term.Term
}

// slot has room for one entry.
type slot struct {
	used     *term.Term
	key, val value
}

func emptyMap() *mapVal { return &mapVal{size: term.Int(64, 0)} }

// iteMap is "if cond then a else b".
func iteMap(cond *term.Term, a, b *mapVal) *mapVal {
	m := &mapVal{size: term.Ite(cond, a.size, b.size)}
	for i := range max(len(a.slots), len(b.slots)) {
		switch {
		case i >= len(a.slots):
			s := b.slots[i]
			s.used = term.And(term.Not(cond), s.used)
			m.slots = append(m.slots, s)
		case i >= len(b.slots):
			s := a.slots[i]
			s.used = term.And(cond, s.used)
			m.slots = append(m.slots, s)
		default:
			x, y := a.slots[i], b.slots[i]
			m.slots = append(m.slots, slot{
				used: term.Ite(cond, x.used, y.used),
				key:  ite(cond, x.key, y.key),
				val:  ite(cond, x.val, y.val),
			})
		}
	}
	return m
}

// entries returns what the map ref holds, for the code at pos to use. Doing so
// goes past a limit if not all of it was kept.
func (ex *exec) entries(n *node, ref *pointerVal, pos token.Pos) *mapVal {
	for _, tg := range ref.targets {
		if tg.obj.cutOff != nil {
			ex.limitAt(n, term.And(tg.when, tg.obj.cutOff), Site{
				Pos:    position(ex.fn, pos),
				Reason: fmt.Sprintf("map has more than %d entries", tg.obj.kept),
				Remedy: maxLengthRemedy,
			})
		}
	}
	return n.mem.mapAt(ref)
}

// mapAt returns what the map ref holds, which is nothing if it is nil.
func (m memory) mapAt(ref *pointerVal) *mapVal {
	if len(ref.targets) == 0 {
		return emptyMap()
	}
	return ite(ref.isNil, emptyMap(), m.load(ref)).(*mapVal)
}

func mapType(typ types.Type) *types.Map { return typ.Underlying().(*types.Map) }

// hashableKey returns the key v. It gives up on types that hold interfaces, as
// using one that holds a slice, for example, panics even with an empty map.
func (ex *exec) hashableKey(n *node, v ssa.Value, pos token.Pos) value {
	if compares(v.Type(), types.IsInterface) {
		unsupported(ex.fn, pos, "maps with a key that may hold any type")
	}
	refuseFloatKeys(ex.fn, v.Type(), pos)
	return ex.value(n, v)
}

// refuseFloatKeys gives up on maps whose keys hold floats. A NaN key can never
// be found again, and setting the entry for 0 can turn its key into -0.
func refuseFloatKeys(fn *ssa.Function, key types.Type, pos token.Pos) {
	if compares(key, isFloat) {
		unsupported(fn, pos, "maps with floats in their keys")
	}
}

// compares reports whether comparing values of type typ compares any of a type
// that is wanted.
func compares(typ types.Type, wanted func(types.Type) bool) bool {
	switch u := typ.Underlying().(type) {
	case *types.Array:
		return compares(u.Elem(), wanted)
	case *types.Struct:
		for f := range u.Fields() {
			if compares(f.Type(), wanted) {
				return true
			}
		}
		return false
	}
	return wanted(typ)
}

// lookup handles m[key], and m[key] with a second result.
func (ex *exec) lookup(n *node, in *ssa.Lookup) value {
	m := ex.entries(n, ex.value(n, in.X).(*pointerVal), in.Pos())
	key, typ := ex.hashableKey(n, in.Index, in.Pos()), mapType(in.X.Type())
	found, val := term.False(), zeroValue(ex.fn, typ.Elem(), in.Pos())
	for _, s := range m.slots {
		here := ex.holds(n, s, key, typ, in.Pos())
		found, val = term.Or(found, here), ite(here, s.val, val)
	}
	val = ex.seen(n.when(found), val, typ.Elem(), in.Pos())
	if in.CommaOk {
		return &compositeVal{parts: []value{val, found}}
	}
	return val
}

// holds is when s has the entry for key.
func (ex *exec) holds(n *node, s slot, key value, typ *types.Map, pos token.Pos) *term.Term {
	if s.used.IsFalse() {
		return s.used
	}
	return term.And(s.used, ex.equal(n, pos, typ.Key(), s.key, key))
}

// setEntry handles m[key] = val.
func (ex *exec) setEntry(n *node, in *ssa.MapUpdate) {
	ref := ex.value(n, in.Map).(*pointerVal)
	ex.panicAt(n, ref.isNil, in.Pos(), "assignment to entry in nil map")
	key, val := ex.hashableKey(n, in.Key, in.Pos()), ex.value(n, in.Value)

	old, found := ex.entries(n, ref, in.Pos()), term.False()
	m := &mapVal{}
	for _, s := range old.slots {
		here := ex.holds(n, s, key, mapType(in.Map.Type()), in.Pos())
		found = term.Or(found, here)
		if !here.IsFalse() {
			m.slots = append(m.slots, slot{used: s.used, key: s.key, val: ite(ex.replaces(n, in, here), val, s.val)})
		} else {
			m.slots = append(m.slots, s)
		}
	}
	if !found.IsTrue() {
		m.slots = append(m.slots, slot{used: term.Not(found), key: key, val: val})
	}
	m.size = term.Add(old.size, term.Ite(found, term.Int(64, 0), term.Int(64, 1)))
	n.mem.store(ref, m)
}

// replaces returns when in changes the entry that already has its key, which
// is when here holds. In a map literal, Go doesn't promise which of two equal
// keys it sets last, and its compiler sets constant entries first. So it may do
// either, for a proof to cover both.
func (ex *exec) replaces(n *node, in *ssa.MapUpdate, here *term.Term) *term.Term {
	if !isInLiteral(in) {
		return here
	}
	ex.out.guesses = append(ex.out.guesses, Site{
		When:   term.And(n.reach, here),
		Pos:    position(ex.fn, in.Pos()),
		Reason: "the result depends on which of two equal keys in a map literal Go sets last, which Go doesn't promise",
		Remedy: "set one of them in a statement of its own afterwards",
	})
	return term.And(here, ex.t.unknown("order"))
}

// isInLiteral reports whether in sets an entry of a map literal.
func isInLiteral(in *ssa.MapUpdate) bool {
	src := in.Parent().Syntax()
	if src == nil { // it is the first value of a package-level variable
		return true
	}
	found := false
	ast.Inspect(src, func(n ast.Node) bool {
		entry, ok := n.(*ast.KeyValueExpr)
		found = found || ok && entry.Colon == in.Pos()
		return !found
	})
	return found
}

// deleteEntry handles delete(m, key).
func (ex *exec) deleteEntry(n *node, ref *pointerVal, key value, typ *types.Map, pos token.Pos) {
	old, found := ex.entries(n, ref, pos), term.False()
	m := &mapVal{}
	for _, s := range old.slots {
		here := ex.holds(n, s, key, typ, pos)
		found = term.Or(found, here)
		m.slots = append(m.slots, slot{used: term.And(s.used, term.Not(here)), key: s.key, val: s.val})
	}
	m.size = term.Sub(old.size, term.Ite(found, term.Int(64, 1), term.Int(64, 0)))
	n.mem.store(ref, m)
}

// clearMap handles clear(m).
func (ex *exec) clearMap(n *node, ref *pointerVal) {
	m := emptyMap()
	for _, s := range n.mem.mapAt(ref).slots {
		s.used = term.False()
		m.slots = append(m.slots, s)
	}
	n.mem.store(ref, m)
}

// mapIterator is where a range loop over a map has got to. Go visits the
// entries in any order, so each step picks one with unknowns of its own, for
// a proof to cover every order.
type mapIterator struct {
	ref     *pointerVal
	typ     *types.Map
	pos     token.Pos
	at      *object      // holds how many steps there were, then whether each slot was visited
	atStart []*term.Term // whether each slot was in use at the start
}

func (ex *exec) rangeOverMap(n *node, in *ssa.Range) value {
	ref := ex.value(n, in.X).(*pointerVal)
	m := ex.entries(n, ref, in.Pos())
	at := &object{name: "range"}
	n.mem[at] = &compositeVal{parts: []value{term.Int(64, 0)}}
	it := &mapIterator{ref: ref, typ: mapType(in.X.Type()), pos: in.Pos(), at: at}
	for _, s := range m.slots {
		it.atStart = append(it.atStart, s.used)
	}
	return it
}

// nextEntry handles one step of a range loop: whether there is another entry,
// its key and its value.
func (ex *exec) nextEntry(n *node, in *ssa.Next, it *mapIterator) value {
	slots := ex.entries(n, it.ref, it.pos).slots
	state := n.mem[it.at].(*compositeVal).parts
	steps, visited := state[0].(*term.Term), state[1:]

	// An entry added during the loop may be visited or not. The loop can only
	// end once every other entry has been.
	left, mustVisit := make([]*term.Term, len(slots)), make([]*term.Term, len(slots))
	for i, s := range slots {
		left[i], mustVisit[i] = s.used, term.False()
		if i < len(visited) {
			left[i] = term.And(s.used, term.Not(visited[i].(*term.Term)))
		}
		if i < len(it.atStart) {
			mustVisit[i] = term.And(left[i], it.atStart[i])
		}
	}
	// Each step visits another slot, so there are no more steps than slots.
	// Saying so lets the loop end after a known number of rounds.
	inTime := term.Ult(steps, term.Int(64, int64(len(slots))))

	// Take the first entry left whose unknown says so, or else the last that
	// must be visited.
	picked := make([]*term.Term, len(slots))
	more, anyLeft, choice := term.False(), term.False(), term.False()
	for i := range slots {
		choice = term.Or(choice, term.And(left[i], term.Or(anyLeft, term.Not(mustVisit[i]))))
		anyLeft = term.Or(anyLeft, left[i])
		if left[i].IsFalse() {
			picked[i] = left[i]
			continue
		}
		picked[i] = term.And(term.Not(more), term.And(left[i], ex.t.unknown("order")))
		more = term.Or(more, picked[i])
	}
	for i := len(slots) - 1; i >= 0; i-- {
		fallback := term.And(term.Not(more), mustVisit[i])
		picked[i] = term.Or(picked[i], fallback)
		more = term.Or(more, fallback)
	}

	if !choice.IsFalse() {
		ex.out.guesses = append(ex.out.guesses, Site{
			When:   term.And(n.reach, choice),
			Pos:    position(ex.fn, it.pos),
			Reason: "the result depends on the order in which range visits a map, which Go doesn't promise",
			Remedy: "sort the keys first, or make the result the same for every order",
		})
	}

	key, val := zeroValue(ex.fn, it.typ.Key(), in.Pos()), zeroValue(ex.fn, it.typ.Elem(), in.Pos())
	next := []value{term.Add(steps, term.Int(64, 1))}
	for i, s := range slots {
		key, val = ite(picked[i], s.key, key), ite(picked[i], s.val, val)
		was := term.False()
		if i < len(visited) {
			was = visited[i].(*term.Term)
		}
		next = append(next, term.Or(was, picked[i]))
	}
	n.mem[it.at] = &compositeVal{parts: next}
	val = ex.seen(n.when(more), val, it.typ.Elem(), it.pos)
	return &compositeVal{parts: []value{term.And(more, inTime), key, val}}
}

// clonedMap returns a copy of the map that v holds, which isn't nil.
func (ex *exec) clonedMap(n *node, v *interfaceVal, pos token.Pos) value {
	ref := v.held[0].val.(*pointerVal)
	obj := &object{name: "map"}
	n.mem[obj] = ex.entries(n, ref, pos)
	return holding(v.held[0].typ, pointerTo(obj))
}
