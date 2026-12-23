package symex

import "github.com/lordtatty/proofs/internal/term"

// choiceNames puts an unknown in place of each choice between integers in
// some formulas. The solver compares choices by comparing everything they may
// be, which is slow when what matters holds for any integers at all, such as
// that < is an ordering.
type choiceNames struct {
	t     *translator
	same  *term.Term // whether every unknown is the choice it stands for
	known map[choiceKey]*term.Term
	whole map[*term.Term]*term.Term // what in gave for each term
	parts map[*term.Term]*term.Term // likewise for inside
}

func newChoiceNames(t *translator) *choiceNames {
	return &choiceNames{
		t:     t,
		same:  term.True(),
		known: map[choiceKey]*term.Term{},
		whole: map[*term.Term]*term.Term{},
		parts: map[*term.Term]*term.Term{},
	}
}

// choiceKey is what a term is made of. Terms made of the same are equal.
type choiceKey struct {
	kind  term.Kind
	sort  term.Sort
	name  string
	value uint64
	args  [3]*term.Term
}

// in returns t with every choice in it named. Equal choices get one name.
func (c *choiceNames) in(t *term.Term) *term.Term {
	if done, ok := c.whole[t]; ok {
		return done
	}
	named := c.inside(t)
	if t.Kind() == term.KindIte && !t.Sort().IsBool() {
		named = c.nameOf(named)
	}
	c.whole[t] = named
	return named
}

// inside is in, except that if t is a choice it stays one.
func (c *choiceNames) inside(t *term.Term) *term.Term {
	if done, ok := c.parts[t]; ok {
		return done
	}
	args := make([]*term.Term, len(t.Args()))
	for i, a := range t.Args() {
		if i > 0 && t.Kind() == term.KindIte {
			args[i] = c.inside(a) // part of the same choice
		} else {
			args[i] = c.in(a)
		}
	}
	key := choiceKey{kind: t.Kind(), sort: t.Sort(), name: t.Name(), value: t.Value()}
	copy(key.args[:], args)
	known, ok := c.known[key]
	if !ok {
		known = t
		if len(args) > 0 {
			known = t.WithArgs(args...)
		}
		c.known[key] = known
	}
	c.parts[t] = known
	return known
}

func (c *choiceNames) nameOf(choice *term.Term) *term.Term {
	key := choiceKey{kind: term.KindVar, sort: choice.Sort(), args: [3]*term.Term{choice}}
	name, ok := c.known[key]
	if !ok {
		name = c.t.unknownOf("choice", choice.Sort())
		c.same = term.And(c.same, term.Eq(name, choice))
		c.known[key] = name
	}
	return name
}
