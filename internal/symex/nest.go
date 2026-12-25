package symex

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
)

// DefaultMaxNested stands in for DefaultMaxLength in types that contain
// themselves by way of a slice or map, as those grow so much faster: with 3
// levels of 3 there are 39 below the top, and with 8 levels of 8 there are 19
// million.
const DefaultMaxNested = 3

// mostBranched is the most variables to make for types that contain themselves by
// way of a slice or map. Many more would run out of memory before time.
const mostBranched = 50_000

// limitOn returns how many values of type typ to keep in a row, each leading to
// the next, and in each slice or map of them.
func (in *inputs) limitOn(typ types.Type) int {
	if in.maxNested < in.maxLength && in.branches(typ) {
		return in.maxNested
	}
	return in.maxLength
}

// isDeep reports whether what is being made comes after as many values of type
// typ as are kept.
func (in *inputs) isDeep(typ types.Type) bool {
	before := 0
	for _, t := range in.leading {
		if types.Identical(t, typ) {
			before++
		}
	}
	return before >= in.limitOn(typ)
}

// room returns how many elements of type elem to keep of a slice or map:
// none if they are further than is covered. Then a proof covers only an empty
// one, just as it covers no more than maxLength elements anywhere else. There is
// always room for pointers, as they may lead back to something nearer. What they
// point at is counted by pointee.
func (in *inputs) room(elem types.Type) int {
	if ptr, ok := elem.Underlying().(*types.Pointer); ok {
		return in.limitOn(ptr.Elem())
	}
	if in.isDeep(elem) {
		return 0
	}
	return in.limitOn(elem)
}

// tooDeep says why an input isn't covered if a value of type typ comes after as
// many others as are kept.
func (in *inputs) tooDeep(typ types.Type) string {
	return fmt.Sprintf("an input may have more than %d of %s in a row, each leading to the next", in.limitOn(typ), nameOf(typ))
}

// within calls build to make a value of type typ that a slice, map or pointer
// leads to.
func (in *inputs) within(typ types.Type, pos token.Pos, build func()) {
	in.giveUpIfLate()
	if in.branch == nil && in.branches(typ) {
		in.branch = typ
		defer func() { in.branch = nil }()
	}
	if in.branched > mostBranched {
		unsupported(in.fn, pos, fmt.Sprintf("inputs with more than %d numbers in them, as %s leads to so many more of itself; try prove.MaxLength(%d)",
			mostBranched, nameOf(in.branch), DefaultMaxNested))
	}
	in.leading = append(in.leading, typ)
	build()
	in.leading = in.leading[:len(in.leading)-1]
}

// branches is branches, worked out once for each type.
func (in *inputs) branches(typ types.Type) bool {
	known, ok := in.branching[typ]
	if !ok {
		known = in.leadsToSeveral(typ)
		in.branching[typ] = known
	}
	return known
}

func nameOf(typ types.Type) string { return types.TypeString(typ, (*types.Package).Name) }

// leadsToSeveral reports whether typ contains itself by way of a slice or map, so that
// each one may lead to several more.
func (in *inputs) leadsToSeveral(typ types.Type) bool {
	type step struct {
		typ    types.Type
		spread bool // whether a slice or map led here from typ
	}
	var seen []step
	var leadsBack func(from types.Type, spread bool) bool
	leadsBack = func(from types.Type, spread bool) bool {
		if slices.ContainsFunc(seen, func(s step) bool { return s.spread == spread && types.Identical(s.typ, from) }) {
			return false
		}
		seen = append(seen, step{from, spread})
		return slices.ContainsFunc(in.seenPartTypes(from), func(part types.Type) bool {
			spread := spread || isSliceOrMap(from)
			return spread && types.Identical(part, typ) || leadsBack(part, spread)
		})
	}
	return leadsBack(typ, false)
}

func isSliceOrMap(typ types.Type) bool {
	switch typ.Underlying().(type) {
	case *types.Slice, *types.Map:
		return true
	}
	return false
}

// seenPartTypes is partTypes without those that no variables are made for.
func (in *inputs) seenPartTypes(typ types.Type) []types.Type {
	if in.isUnseenKind(typ) || isZonePointer(typ) {
		return nil
	}
	s, ok := typ.Underlying().(*types.Struct)
	if !ok {
		return partTypes(typ)
	}
	var parts []types.Type
	for f := range s.Fields() {
		if !in.hides(f) {
			parts = append(parts, f.Type())
		}
	}
	return parts
}

// partTypes returns the types that typ is made up of or leads to. It leaves out
// the keys of a map, which can't lead back to it.
func partTypes(typ types.Type) []types.Type {
	switch u := typ.Underlying().(type) {
	case *types.Struct:
		var parts []types.Type
		for f := range u.Fields() {
			parts = append(parts, f.Type())
		}
		return parts
	case *types.Pointer:
		return []types.Type{u.Elem()}
	case *types.Slice:
		return []types.Type{u.Elem()}
	case *types.Array:
		return []types.Type{u.Elem()}
	case *types.Map:
		return []types.Type{u.Elem()}
	}
	return nil
}
