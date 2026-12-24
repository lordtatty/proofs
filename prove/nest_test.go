package prove_test

import (
	"maps"
	"reflect"
	"slices"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type tree struct {
	Size  int8
	Below []tree
}

type chapterOf struct {
	Title string
	Parts []chapterOf
}

type folder struct {
	Up     *folder
	Inside map[string]*folder
}

type member struct {
	ID   int8
	Team []*member
}

type nest []nest

type drawers map[int8]drawers

func sizeOf(t tree) int {
	total := int(t.Size)
	for _, b := range t.Below {
		total += sizeOf(b)
	}
	return total
}

func countTrees(t tree) int {
	n := 1
	for _, b := range t.Below {
		n += countTrees(b)
	}
	return n
}

func hasNegative(t tree) bool {
	for _, b := range t.Below {
		if hasNegative(b) {
			return true
		}
	}
	return t.Size < 0
}

// fits reports whether t has at most levels levels below it, with at most most
// trees in each slice.
func fits(t tree, levels, most int) bool {
	if len(t.Below) > most || levels == 0 && len(t.Below) > 0 {
		return false
	}
	for _, b := range t.Below {
		if !fits(b, levels-1, most) {
			return false
		}
	}
	return true
}

func copiedTree(t tree) tree {
	below := make([]tree, 0, len(t.Below))
	for _, b := range t.Below {
		below = append(below, copiedTree(b))
	}
	return tree{Size: t.Size, Below: below}
}

// endsWithin reports whether every way down from m ends in at most levels.
func endsWithin(m *member, levels int) bool {
	if m == nil {
		return true
	}
	if levels == 0 {
		return false
	}
	for _, other := range m.Team {
		if !endsWithin(other, levels-1) {
			return false
		}
	}
	return true
}

func countMembers(m *member) int {
	if m == nil {
		return 0
	}
	n := 1
	for _, other := range m.Team {
		n += countMembers(other)
	}
	return n
}

func TestRulesAboutTreesAreProved(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	three, two := prove.MaxLength(3), prove.MaxLength(2)
	prove.ForAll(r, func(root tree) {
		prove.Given(!hasNegative(root))
		prove.Check(sizeOf(root) >= 0)
	}, three)
	prove.ForAll(r, func(root tree) bool { return countTrees(root) <= 1+3+9+27 }, three)
	prove.ForAll(r, func(root tree) {
		other := copiedTree(root)
		if len(other.Below) > 0 {
			other.Below[0].Size = 0
			for i := range other.Below[0].Below {
				other.Below[0].Below[i].Size = 0
			}
		}
		prove.Check(sizeOf(copiedTree(root)) == sizeOf(root))
	}, two)
	prove.ForAll(r, func(m *member) {
		prove.Given(m != nil && endsWithin(m, 2))
		prove.Check(countMembers(m) >= 1)
	}, two)
	prove.ForAll(r, func(d *folder) {
		if d != nil && d.Inside["a"] != nil {
			prove.Check(len(d.Inside) > 0)
		}
	}, two)
	prove.ForAll(r, func(n nest) bool { return len(n) == 0 || len(n[0]) <= 2 }, two)
	assert.Empty(t, r.errors)
	upTo2, upTo3 := "proved for all inputs up to length 2", "proved for all inputs up to length 3"
	assert.Equal(t, []string{upTo3, upTo3, upTo2, upTo2, upTo2, upTo2}, r.logs)
}

func TestRulesThatSomeTreeBreaks(t *testing.T) {
	findsAll(t, map[string]func(testing.TB){
		"counterexample: root = {Size:0 Below:[{Size:0 Below:[{Size:0 Below:[{Size:7 Below:[]}]}]}]}": func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool {
				for depth := 0; len(root.Below) > 0; depth++ {
					root = root.Below[0]
					if depth == 2 && root.Size == 7 {
						return false
					}
				}
				return true
			}, prove.MaxLength(3))
		},
		"counterexample: root = {Size:0 Below:[{Size:0 Below:[{Size:0 Below:[]} {Size:0 Below:[]}]} {Size:0 Below:[{Size:0 Below:[]} {Size:0 Below:[]}]}]}": func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool { return countTrees(root) < 1+2+4 }, prove.MaxLength(2))
		},
		"counterexample: m = &{ID:0 Team:[m]}": func(t testing.TB) {
			prove.ForAll(t, func(m *member) bool { return m == nil || len(m.Team) == 0 || m.Team[0] != m }, prove.MaxLength(2))
		},
		"countMembers calls itself more than 16 deep": func(t testing.TB) {
			prove.ForAll(t, func(m *member) bool { return countMembers(m) >= 0 }, prove.MaxLength(1))
		},
		`counterexample: d = &{Up:nil Inside:map["":d]}`: func(t testing.TB) {
			prove.ForAll(t, func(d *folder) bool { return d == nil || d.Inside[""] != d || d.Up != nil }, prove.MaxLength(1))
		},
		"counterexample: n = [[] [[]]]": func(t testing.TB) {
			prove.ForAll(t, func(n nest) bool { return len(n) < 2 || len(n[0]) > 0 || len(n[1]) == 0 }, prove.MaxLength(2))
		},
	})
}

func TestTreesBiggerThanAreCovered(t *testing.T) {
	findsAll(t, map[string]func(testing.TB){
		"; say how long to cover with prove.MaxLength, or limit the length with prove.Given": func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool { return countTrees(root) > 0 })
		},
		// Only a tree with one more level, or one more in a slice, breaks these.
		"an input may have more than 3 of prove_test.tree in a row, each leading to the next": func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool {
				prove.Given(fits(root, 4, 1))
				return fits(root, 3, 1)
			})
		},
		"Below may have more than 3 elements": func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool {
				prove.Given(fits(root, 1, 4))
				return fits(root, 1, 3)
			})
		},
		"counterexample: root = {Size:0 Below:[{Size:0 Below:[]} {Size:0 Below:[]} {Size:0 Below:[]} {Size:0 Below:[]}]}": func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool {
				prove.Given(fits(root, 1, 4))
				return fits(root, 1, 3)
			}, prove.MaxLength(4))
		},
		"inputs with more than 50000 numbers in them, as prove_test.tree leads to so many more of itself; try prove.MaxLength(3)": func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool { return countTrees(root) > 0 }, prove.MaxLength(8))
		},
	})
	r := newRecorder(t)
	prove.ForAll(r, func(root tree) {
		prove.Given(fits(root, 2, 2))
		prove.Check(countTrees(root) <= 7)
	})
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func titled(c chapterOf, title string) bool {
	return c.Title == title || slices.ContainsFunc(c.Parts, func(p chapterOf) bool { return titled(p, title) })
}

func TestTreesHaveALimitForTextOfItsOwn(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(c chapterOf) {
		if titled(c, "approved") {
			prove.Check(c.Title != "" || len(c.Parts) > 0)
		}
	}, prove.MaxLength(2), prove.MaxTextLength(8))
	prove.ForAll(r, func(c chapterOf) bool {
		prove.Given(len(c.Parts) == 0)
		return !titled(c, "ok") || c.Title == "ok"
	}, prove.MaxTextLength(2))
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs up to length 2, with text up to length 8", "proved for all inputs with text up to length 2"}, r.logs)
	findsAll(t, map[string]func(testing.TB){
		`counterexample: c = {Title:"" Parts:[{Title:"" Parts:[{Title:"approved" Parts:[]}]}]}`: func(t testing.TB) {
			prove.ForAll(t, func(c chapterOf) bool {
				return len(c.Parts) == 0 || len(c.Parts[0].Parts) == 0 || c.Parts[0].Parts[0].Title != "approved"
			}, prove.MaxLength(2), prove.MaxTextLength(8))
		},
		"say how long to cover with prove.MaxLength": func(t testing.TB) { // the limit on text says nothing of the tree
			prove.ForAll(t, func(c chapterOf) bool { return titled(c, c.Title) }, prove.MaxTextLength(1))
		},
	})
}

func duplicate(t tree) tree {
	if t.Below == nil {
		return t
	}
	below := make([]tree, 0, len(t.Below))
	for _, b := range t.Below {
		below = append(below, duplicate(b))
	}
	return tree{Size: t.Size, Below: below}
}

func TestTreesCanBeComparedWithDeepEqual(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(root tree) { prove.Check(reflect.DeepEqual(root, duplicate(root))) }, prove.MaxLength(3))
	prove.ForAll(r, func(a, b tree) {
		prove.Given(reflect.DeepEqual(a, b))
		prove.Check(sizeOf(a) == sizeOf(b))
	}, prove.MaxLength(2))
	prove.ForAll(r, func(n nest) { prove.Check(reflect.DeepEqual(n, slices.Clone(n))) }, prove.MaxLength(2))
	prove.ForAll(r, func(d drawers) { prove.Check(reflect.DeepEqual(d, maps.Clone(d))) }, prove.MaxLength(2))
	prove.ForAll(r, func(m *member) { prove.Check(reflect.DeepEqual(m, m)) }, prove.MaxLength(2))
	assert.Empty(t, r.errors)
	upTo2, upTo3 := "proved for all inputs up to length 2", "proved for all inputs up to length 3"
	assert.Equal(t, []string{upTo3, upTo2, upTo2, upTo2, upTo2}, r.logs)
	findsAll(t, map[string]func(testing.TB){
		"copiedTree(root).Below is []": func(t testing.TB) {
			prove.ForAll(t, func(root tree) { prove.Check(reflect.DeepEqual(root, copiedTree(root))) }, prove.MaxLength(2))
		},
		"may have more than 3 of prove_test.tree in a row": func(t testing.TB) { // past the limits, they may differ
			prove.ForAll(t, func(a, b tree) {
				prove.Given(fits(a, 4, 1) && fits(b, 4, 1) && !fits(a, 3, 1) && !reflect.DeepEqual(a, b) || a.Size == 1)
				prove.Check(a.Size == 1)
			})
		},
	})
}

func TestTreeThatTakesTooLongStopsInTime(t *testing.T) {
	r := newRecorder(t)
	start := time.Now()
	prove.ForAll(r, func(root tree) bool { return sizeOf(root) == sizeOf(copiedTree(root)) }, prove.MaxLength(5), prove.Timeout(300*time.Millisecond))
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "gave up after 0.3 s")
	}
	assert.Less(t, time.Since(start), 30*time.Second)
}
