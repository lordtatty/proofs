package symex

import (
	"slices"

	"github.com/lordtatty/go-proof/internal/term"
)

// object is a variable in memory, identified by its address. It must not be
// an empty struct, or Go could give two objects the same address.
type object struct {
	name string
	// cutOff, if set, is when the array is longer in reality than the kept
	// elements it started with here.
	cutOff *term.Term
	kept   int
	// grows marks an array whose real length isn't known, so that append
	// may find room past the elements tracked so far.
	grows bool
	// fixed, if set, is what the object always holds, as nothing can write
	// to it. It isn't in memory.
	fixed value
}

// memory is what each object holds at one point in the code.
type memory map[*object]value

// load returns what p points at.
func (m memory) load(p *pointerVal) value {
	var conds []*term.Term
	var vals []value
	for _, tg := range p.targets {
		conds = append(conds, tg.when)
		vals = append(vals, m.at(tg))
	}
	return firstWhere(conds, vals)
}

// store makes what p points at hold v.
func (m memory) store(p *pointerVal, v value) {
	for _, tg := range p.targets {
		stored := v
		if !tg.when.IsTrue() {
			stored = ite(tg.when, v, m.at(tg))
		}
		m[tg.obj] = replaced(m[tg.obj], tg.path, stored)
	}
}

// slot returns a pointer to element i of s.
func (m memory) slot(s *sliceVal, i *term.Term) *pointerVal {
	p := &pointerVal{isNil: term.False()}
	for _, tg := range s.array.targets {
		array := &pointerVal{targets: []target{tg}}
		size := len(m.at(tg).(*compositeVal).parts)
		p.targets = append(p.targets, array.element(term.Add(s.off, i), size).targets...)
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
	v := tg.obj.fixed
	if v == nil {
		v = m[tg.obj]
	}
	for _, i := range tg.path {
		v = v.(*compositeVal).parts[i]
	}
	return v
}

// replaced returns whole with the part at path swapped for v.
func replaced(whole value, path []int, v value) value {
	if len(path) == 0 {
		return v
	}
	parts := append([]value{}, whole.(*compositeVal).parts...)
	parts[path[0]] = replaced(parts[path[0]], path[1:], v)
	return &compositeVal{parts: parts}
}

// mergedMemory combines the memories of several paths, given when each path
// is taken. A variable created on only some of them keeps its value from
// those; nothing points at it on the others.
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
				if v, known := m[obj]; known {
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
