package symex

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// appended handles append(s, t...).
//
// When the elements don't fit in s's capacity, Go copies them to a new
// array and leaves an unspecified amount of spare room there. A later
// append may find that room or not, and which it is shows when two slices
// share the array. So where the real capacity isn't known, a new unknown
// decides whether the elements fit, and a proof has to hold either way.
//
// Most appends replace the only slice using the array, as in
// s = append(s, x). Then nothing can tell the two apart, so always copying
// covers both.
func (ex *exec) appended(n *node, in *ssa.Call, s, t *sliceVal, elem types.Type) *sliceVal {
	pos := in.Pos()
	old, added := ex.elements(n, s, elem, pos), ex.elements(n, t, elem, pos)
	length := term.Add(s.len, t.len)
	room := zeroArray(ex.fn, elem, len(added), pos)
	array := &object{name: "append", grows: true}
	n.mem[array] = &compositeVal{parts: slices.Concat(old, room.parts)}
	copied := &sliceVal{array: pointerTo(array), off: term.Int(64, 0), len: length, cap: length, capIsMin: term.True()}

	for _, tg := range s.array.targets {
		tg.obj.touched.writes(tg) // so that an input that may point into it counts as sharing it
	}
	if !ex.shared(n, in, s, slices.Concat(old, added)) {
		// Appending nothing to a nil slice leaves it nil.
		copied.array = nilWhen(term.And(s.array.isNil, term.Eq(length, term.Int(64, 0))), array)
		copied.capIsMin = term.Not(copied.array.isNil) // a nil slice never has spare room
		ex.write(n, copied, s.len, added, t.len)
		return copied
	}

	fits := term.Ule(length, s.cap)
	mayFit := term.And(s.capIsMin, term.Not(fits))
	inPlace := fits
	if !mayFit.IsFalse() {
		inPlace = term.Or(fits, term.And(mayFit, ex.t.unknown("append")))
		n.mem.makeRoom(s.array, room)
		ex.out.guesses = append(ex.out.guesses, Site{
			When:   term.And(n.reach, mayFit),
			Pos:    position(ex.fn, pos),
			Reason: "the result depends on how much spare capacity append leaves, which Go doesn't promise",
			Remedy: "copy the slice before appending to it twice",
		})
	}

	result := iteSlice(inPlace,
		&sliceVal{array: s.array, off: s.off, len: length, cap: term.Ite(fits, s.cap, length), capIsMin: s.capIsMin},
		copied)
	ex.write(n, result, s.len, added, t.len)
	return result
}

// shared reports whether anything used after the call in may refer to the
// array behind s. That may be by way of elems, the elements that the result
// of in will hold, as when one points at another.
func (ex *exec) shared(n *node, in *ssa.Call, s *sliceVal, elems []value) bool {
	used := inUse(append(slices.Clone(ex.t.callers), frame{ex, n, in}), n.mem, elems...)
	return slices.ContainsFunc(s.array.targets, func(tg target) bool {
		return used[tg.obj] || n.mem.threads() != nil && n.mem.mayBeInUse(tg.obj)
	})
}

// copyInto handles copy(dst, src), and returns how many elements it copies.
func (ex *exec) copyInto(n *node, dst, src *sliceVal, elem types.Type, pos token.Pos) *term.Term {
	count := term.Ite(term.Ult(dst.len, src.len), dst.len, src.len)
	ex.reachesInto(n, dst, term.True(), count, pos)
	ex.write(n, dst, term.Int(64, 0), ex.elements(n, src, elem, pos), count)
	return count
}

// elements returns a copy of what s holds: as many elements as it could
// have, of which the first s.len are real.
func (ex *exec) elements(n *node, s *sliceVal, elem types.Type, pos token.Pos) []value {
	return ex.elementsWhere(n, term.True(), s, elem, pos)
}

// elementsWhere is elements for code that only uses them when cond holds.
func (ex *exec) elementsWhere(n *node, cond *term.Term, s *sliceVal, elem types.Type, pos token.Pos) []value {
	ex.reachesInto(n, s, cond, s.len, pos)
	most := 0
	for _, tg := range s.array.targets {
		most = max(most, len(n.mem.peek(tg).(*compositeVal).parts))
	}
	if s.len.Kind() == term.KindConst {
		most = max(min(most, int(s.len.Value())), 0) // it is negative only where the code has panicked
	} else if longest := ex.t.spans.of(s.len).high; longest >= 0 && longest < int64(most) {
		most = int(longest)
		ex.limitAt(n, term.And(cond, term.Sgt(s.len, term.Int(64, longest))), Site{
			Pos:    position(ex.fn, pos),
			Reason: "code reads more of a slice than it does for the inputs covered",
			Remedy: maxLengthRemedy,
		})
	}
	vals := make([]value, most)
	for i := range vals {
		vals[i] = ex.loaded(n, n.mem.slot(s, term.Int(64, int64(i))), elem, pos)
	}
	return vals
}

// write stores the first count of vals into s, starting at element start.
func (ex *exec) write(n *node, s *sliceVal, start *term.Term, vals []value, count *term.Term) {
	for i, v := range vals {
		at := term.Int(64, int64(i))
		n.mem.store(n.mem.slot(s, term.Add(start, at)).when(term.Ult(at, count)), v)
	}
}

// follow records that the code at pos uses what p points at. That goes past a
// limit where it isn't known, and gives up if it may be inside a time zone.
func (ex *exec) follow(n *node, p *pointerVal, pos token.Pos) {
	ex.refuseZone(p, pos)
	for _, tg := range p.targets {
		if tg.obj.tooFar {
			ex.limitAt(n, tg.when, Site{
				Pos:    position(ex.fn, pos),
				Reason: "code follows " + tg.obj.name + ", which is further than is covered",
				Remedy: maxLengthRemedy,
			})
		}
	}
}

// loaded returns the elem p points at, or a zero one if it points nowhere,
// which only happens where the code has panicked or never looks.
func (ex *exec) loaded(n *node, p *pointerVal, elem types.Type, pos token.Pos) value {
	if len(p.targets) == 0 {
		return zeroValue(ex.fn, elem, pos)
	}
	ex.follow(n, p, pos)
	return ex.seen(n, n.mem.load(p), elem, pos)
}
