package symex

import "github.com/lordtatty/go-proof/internal/term"

// object is a variable in memory, identified by its address. It must not be
// an empty struct, or Go could give two objects the same address.
type object struct {
	name string
	// partial marks an array holding only the first elements of a longer
	// one, whose length isn't known in advance.
	partial bool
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
		if len(p.targets) > 1 {
			stored = ite(tg.when, v, m.at(tg))
		}
		m[tg.obj] = replaced(m[tg.obj], tg.path, stored)
	}
}

// at returns what tg holds.
func (m memory) at(tg target) value {
	v := m[tg.obj]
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
