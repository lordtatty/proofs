package symex

import "github.com/lordtatty/proofs/internal/term"

// isOfTwoElements reports whether lessShuffled[p][q], for the elements moved
// to their places by shuffle, is plainly the same formula of the elements at p
// and q for every two places, and says nothing else that depends on shuffle.
// As one shuffle moves nothing, less is then that formula of the elements
// where they were too. It may be false when that holds all the same.
func isOfTwoElements(lessShuffled [][]*term.Term, moved []value, shuffle [][]*term.Term) bool {
	s := newShapes(shuffle)
	for p, v := range moved {
		s.addPlace(p, v)
	}
	for p, row := range lessShuffled {
		for q, l := range row {
			first := [2]int{0, 1}
			if p == q {
				first = [2]int{0, 0}
			}
			if !s.same(lessShuffled[first[0]][first[1]], l, first, [2]int{p, q}) {
				return false
			}
		}
	}
	return true
}

// shapes compares formulas of the elements of a slice, apart from which
// elements they are of.
type shapes struct {
	leaves map[*term.Term]leaf // each part of each element
	moves  map[string]bool     // the names of the unknowns that depend on which element is where
}

// leaf is one part of the element at a place, such as a field.
type leaf struct{ place, part int }

func newShapes(shuffle [][]*term.Term) *shapes {
	s := &shapes{leaves: map[*term.Term]leaf{}, moves: map[string]bool{}}
	for _, row := range shuffle {
		for _, moved := range row {
			s.addMoves(moved)
		}
	}
	return s
}

// addMoves adds the variables in t to those that depend on what is where.
func (s *shapes) addMoves(t *term.Term) {
	if t.Kind() == term.KindVar {
		s.moves[t.Name()] = true
	}
	for _, a := range t.Args() {
		s.addMoves(a)
	}
}

// addPlace adds the parts of v, the element at place p.
func (s *shapes) addPlace(p int, v value) {
	for i, part := range partsOf(v) {
		s.leaves[part] = leaf{place: p, part: i}
		if part.Kind() == term.KindVar {
			s.addMoves(part)
		}
	}
}

// partsOf returns the formulas that v is made of. It leaves out those of
// kinds of value that less seldom compares, which only means that shapes
// can't tell that less is the same formula of them.
func partsOf(v value) []*term.Term {
	switch v := v.(type) {
	case *term.Term:
		return []*term.Term{v}
	case *compositeVal:
		var parts []*term.Term
		for _, p := range v.parts {
			parts = append(parts, partsOf(p)...)
		}
		return parts
	case *pointerVal:
		parts := []*term.Term{v.isNil}
		for _, tg := range v.targets {
			parts = append(parts, tg.when)
		}
		return parts
	case *sliceVal:
		return append(partsOf(v.array), v.off, v.len, v.cap, v.capIsMin)
	}
	return nil
}

// same reports whether a, of the elements at places as, is the same formula as
// b, of those at places bs, and neither depends otherwise on what is where.
func (s *shapes) same(a, b *term.Term, as, bs [2]int) bool {
	compared := map[[2]*term.Term]bool{}
	var same func(a, b *term.Term) bool
	same = func(a, b *term.Term) bool {
		key := [2]*term.Term{a, b}
		if is, ok := compared[key]; ok {
			return is
		}
		is := s.sameLeaf(a, b, as, bs)
		if !is && a.Kind() == b.Kind() && a.Sort() == b.Sort() && len(a.Args()) == len(b.Args()) {
			is = a.Value() == b.Value() && a.Name() == b.Name() && !s.moves[a.Name()]
			for i := range a.Args() {
				is = is && same(a.Args()[i], b.Args()[i])
			}
		}
		compared[key] = is
		return is
	}
	return same(a, b)
}

// sameLeaf reports whether a and b are the same part of the first of as and
// bs, or of the second.
func (s *shapes) sameLeaf(a, b *term.Term, as, bs [2]int) bool {
	x, isLeaf := s.leaves[a]
	y, areLeaves := s.leaves[b]
	if !isLeaf || !areLeaves || x.part != y.part {
		return false
	}
	return x.place == as[0] && y.place == bs[0] || x.place == as[1] && y.place == bs[1]
}
