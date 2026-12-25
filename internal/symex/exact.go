package symex

import "github.com/lordtatty/proofs/internal/term"

// exact gives terms the same number if they are put together in just the same way.
// It sees less than alike, but never takes long, however often a term has the same
// parts in it.
type exact struct {
	ids   map[madeOf]int
	known map[*term.Term]int
}

// madeOf is all there is to a term, with its operands by their numbers.
type madeOf struct {
	kind  term.Kind
	sort  term.Sort
	name  string
	value uint64
	args  [3]int // each one more than its number, and 0 if there is none
}

func newExact() *exact { return &exact{ids: map[madeOf]int{}, known: map[*term.Term]int{}} }

// of returns the number of t.
func (e *exact) of(t *term.Term) int {
	if id, ok := e.known[t]; ok {
		return id
	}
	made := madeOf{kind: t.Kind(), sort: t.Sort(), name: t.Name(), value: t.Value()}
	for i, arg := range t.Args() {
		made.args[i] = e.of(arg) + 1
	}
	id, ok := e.ids[made]
	if !ok {
		id = len(e.ids)
		e.ids[made] = id
	}
	e.known[t] = id
	return id
}
