package symex

import (
	"maps"
	"math/bits"
	"slices"

	"github.com/lordtatty/proofs/internal/term"
)

// object is a variable in memory, identified by its address. It must not be
// an empty struct, or Go could give two objects the same address.
type object struct {
	name string
	// cutOff, if set, is when the array is longer in reality than the kept
	// elements it started with here.
	cutOff *term.Term
	kept   int
	ofText bool // whether it is a string, if cutOff is set
	// tooFar marks an input that comes after as many others as are kept, so
	// that what it holds isn't known. See inputs.pointee.
	tooFar bool
	// grows marks an array whose real length isn't known, so that append
	// may find room past the elements tracked so far.
	grows bool
	// lent marks an array that code we don't follow will use again, so that append
	// may not take it to be done with.
	lent bool
	// fixed, if set, is what the object holds when it isn't in memory. Only an
	// input that points at it can change it, which puts it there.
	fixed value
	// touched, if set, notes what the code does with it. See links.
	touched *touched
}

// memory is what each object holds at one point in the code.
type memory map[*object]value

// load returns what p points at.
func (m memory) load(p *pointerVal) value {
	if _, changed := m[p.tableObject()]; p.table != nil && !changed {
		m.used(target{when: term.True(), obj: p.tableObject()}, reads)
		return lookedUp(p.table.parts, p.index)
	}
	var conds []*term.Term
	var vals []value
	for _, tg := range p.targets {
		tg.obj.touched.reads(tg)
		conds = append(conds, tg.when)
		vals = append(vals, m.at(tg))
	}
	return firstWhere(conds, vals)
}

// lookedUp returns the element of table at index, choosing by one bit of the
// index at a time so that equal neighbours need no choice. It may be any
// element if index is out of range.
func lookedUp(table []value, index *term.Term) value {
	if len(table) == 1 {
		return table[0]
	}
	half := bits.Len(uint(len(table)-1)) - 1
	low, high := lookedUp(table[:1<<half], index), lookedUp(table[1<<half:], index)
	bit := term.BvAnd(index, term.Int(index.Sort().Width(), 1<<half))
	return ite(term.Eq(bit, term.Int(index.Sort().Width(), 0)), low, high)
}

// store makes what p points at hold v.
func (m memory) store(p *pointerVal, v value) {
	for _, tg := range p.targets {
		m.used(tg, writes)
	}
	m.put(p, v)
}

// put is store for symex itself to use, where the code being followed doesn't
// write to p like any other variable.
func (m memory) put(p *pointerVal, v value) {
	for _, tg := range p.targets {
		tg.obj.touched.writes(tg)
		stored := v
		if !tg.when.IsTrue() {
			stored = ite(tg.when, v, m.peek(tg))
		}
		m[tg.obj] = replaced(m.peek(target{obj: tg.obj}), tg.path, stored)
	}
}

// fill stores the first count of vals in the array at tg, from element first on. It
// copies the array once, where storing them one at a time would for each.
func (m memory) fill(tg target, first uint64, vals []value, count *term.Term) {
	parts := slices.Clone(m.peek(tg).(*compositeVal).parts)
	for i, v := range vals {
		at := first + uint64(i)
		if at >= uint64(len(parts)) {
			continue
		}
		element := tg.part(int(at), term.Ult(term.Int(64, int64(i)), count))
		if element.when.IsFalse() {
			continue
		}
		m.used(element, writes)
		element.obj.touched.writes(element)
		if !element.when.IsTrue() {
			v = ite(element.when, v, parts[at])
		}
		parts[at] = v
	}
	m[tg.obj] = replaced(m.peek(target{obj: tg.obj}), tg.path, &compositeVal{parts: parts})
}

// slot returns a pointer to element i of s.
func (m memory) slot(s *sliceVal, i *term.Term) *pointerVal {
	p := &pointerVal{isNil: term.False()}
	for _, tg := range s.array.targets {
		array := &pointerVal{targets: []target{tg}}
		size := len(m.peek(tg).(*compositeVal).parts)
		element := array.element(term.Add(s.off, i), size)
		if len(s.array.targets) == 1 {
			return element
		}
		p.targets = append(p.targets, element.targets...)
	}
	return p
}

// makeRoom adds more to the end of every array p may point at whose real
// length isn't known.
func (m memory) makeRoom(p *pointerVal, more *compositeVal) {
	for _, tg := range p.targets {
		if !tg.obj.grows || len(tg.path) > 0 { // a path leads to a fixed-size array inside
			continue
		}
		parts := m[tg.obj].(*compositeVal).parts
		m[tg.obj] = &compositeVal{parts: slices.Concat(parts, more.parts)}
	}
}

// at returns what tg holds.
func (m memory) at(tg target) value {
	m.used(tg, reads)
	return m.peek(tg)
}

// peek is at for symex itself to use, where the code being followed doesn't read
// what tg holds.
func (m memory) peek(tg target) value {
	v, ok := m[tg.obj]
	if !ok {
		v = tg.obj.fixed
	}
	for _, i := range tg.path {
		v = partOf(v, i)
	}
	return v
}

// without returns m with nothing at p, if p is sure to point at just one place.
func (m memory) without(p *pointerVal) memory {
	if p == nil || p.table != nil || len(p.targets) != 1 || !p.targets[0].when.IsTrue() {
		return m
	}
	tg, left := p.targets[0], maps.Clone(m)
	left[tg.obj] = replaced(m.peek(target{obj: tg.obj}), tg.path, term.False()) // which leads nowhere
	return left
}

// replaced returns whole with the part at path swapped for v.
func replaced(whole value, path []int, v value) value {
	if len(path) == 0 {
		return v
	}
	parts := append([]value{}, inParts(whole).parts...)
	parts[path[0]] = replaced(parts[path[0]], path[1:], v)
	return &compositeVal{parts: parts}
}

// mergedMemory combines the memories of several paths, given when each path
// is taken. A variable created on only some of them keeps its value from
// those; nothing points at it on the others. One that is only changed on some
// holds what it always did on the others.
func mergedMemory(conds []*term.Term, mems []memory) memory {
	merged := memory{}
	for _, mem := range mems {
		for obj := range mem {
			if _, done := merged[obj]; done {
				continue
			}
			var knownConds []*term.Term
			var vals []value
			for i, m := range mems {
				v, known := m[obj]
				if !known && obj.fixed != nil {
					v, known = obj.fixed, true
				}
				if known {
					knownConds = append(knownConds, conds[i])
					vals = append(vals, v)
				}
			}
			merged[obj] = firstWhere(knownConds, vals)
		}
	}
	return merged
}

// eitherMemory is "if cond then a else b".
func eitherMemory(cond *term.Term, a, b memory) memory {
	return mergedMemory([]*term.Term{cond, term.Not(cond)}, []memory{a, b})
}
