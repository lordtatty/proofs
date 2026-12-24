package symex_test

import (
	"math/rand/v2"
	"reflect"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// nestedSrc is the same code as below, for symex to translate.
const nestedSrc = `package p

type node struct {
	v    int8
	kids []node
}

func Sum(n node) int8 {
	total := n.v
	for _, k := range n.kids {
		total = total*3 + Sum(k)
	}
	return total
}

func Leftmost(n node) int8 {
	depth := int8(0)
	for len(n.kids) > 0 {
		n = n.kids[0]
		depth++
	}
	return n.v ^ depth<<5
}

func Changed(n node) int8 {
	kept := n.kids
	for i := range n.kids {
		k := &n.kids[i]
		k.v++
		k.kids = append(k.kids, node{v: 7, kids: []node{{v: 9}}})
		if len(k.kids) > 1 {
			k.kids[0].kids = nil
		}
	}
	n.kids = append(n.kids, n)
	return Sum(n) ^ Sum(node{kids: kept})
}

func Nils(n node) int8 {
	bits := int8(1)
	if n.kids == nil {
		bits = 2
	}
	for _, k := range n.kids {
		bits = bits*3 + Nils(k)
	}
	return bits
}

type link struct {
	v    int8
	next []*link
}

func Within(l *link, steps int8) int8 {
	if l == nil {
		return 1
	}
	if steps == 0 {
		return l.v
	}
	total := l.v
	for _, next := range l.next {
		total = total*3 + Within(next, steps-1)
	}
	return total
}

func Linked(l *link) int8 {
	before := Within(l, 3)
	if l != nil && len(l.next) > 0 && l.next[0] != nil {
		l.next[0].v += 5
		l.next[0].next = l.next
	}
	return before ^ Within(l, 2)
}

type atlas struct {
	v     int8
	pages map[int8]atlas
}

func Pages(a atlas) int8 {
	total := a.v + int8(len(a.pages))*16
	for key, page := range a.pages {
		total += key ^ Pages(page)*3
	}
	return total + a.pages[1].pages[1].v
}

type wood []wood

func Trees(w wood) int8 {
	total := int8(1)
	for _, inner := range w {
		total = total*3 + Trees(inner)
	}
	return total
}

type shelf struct {
	v     int8
	books [][1]book
}

type book struct {
	v     int8
	cites map[int8]*shelf
}

func Shelved(s shelf) int8 {
	total := s.v
	for _, b := range s.books {
		total = total*3 + b[0].v
		if s := b[0].cites[0]; s != nil {
			total ^= s.v
			for _, b := range s.books {
				total = total*5 + b[0].v
			}
		}
	}
	return total
}
`

type node struct {
	v    int8
	kids []node
}

func nodeSum(n node) int8 {
	total := n.v
	for _, k := range n.kids {
		total = total*3 + nodeSum(k)
	}
	return total
}

func leftmost(n node) int8 {
	depth := int8(0)
	for len(n.kids) > 0 {
		n = n.kids[0]
		depth++
	}
	return n.v ^ depth<<5
}

func changedNode(n node) int8 {
	kept := n.kids
	for i := range n.kids {
		k := &n.kids[i]
		k.v++
		k.kids = append(k.kids, node{v: 7, kids: []node{{v: 9}}})
		if len(k.kids) > 1 {
			k.kids[0].kids = nil
		}
	}
	n.kids = append(n.kids, n)
	return nodeSum(n) ^ nodeSum(node{kids: kept})
}

func nils(n node) int8 {
	bits := int8(1)
	if n.kids == nil {
		bits = 2
	}
	for _, k := range n.kids {
		bits = bits*3 + nils(k)
	}
	return bits
}

type link struct {
	v    int8
	next []*link
}

func linksWithin(l *link, steps int8) int8 {
	if l == nil {
		return 1
	}
	if steps == 0 {
		return l.v
	}
	total := l.v
	for _, next := range l.next {
		total = total*3 + linksWithin(next, steps-1)
	}
	return total
}

func linked(l *link) int8 {
	before := linksWithin(l, 3)
	if l != nil && len(l.next) > 0 && l.next[0] != nil {
		l.next[0].v += 5
		l.next[0].next = l.next
	}
	return before ^ linksWithin(l, 2)
}

type atlas struct {
	v     int8
	pages map[int8]atlas
}

func pages(a atlas) int8 {
	total := a.v + int8(len(a.pages))*16
	for key, page := range a.pages {
		total += key ^ pages(page)*3
	}
	return total + a.pages[1].pages[1].v
}

type wood []wood

func trees(w wood) int8 {
	total := int8(1)
	for _, inner := range w {
		total = total*3 + trees(inner)
	}
	return total
}

type shelf struct {
	v     int8
	books [][1]book
}

type book struct {
	v     int8
	cites map[int8]*shelf
}

func shelved(s shelf) int8 {
	total := s.v
	for _, b := range s.books {
		total = total*3 + b[0].v
		if s := b[0].cites[0]; s != nil {
			total ^= s.v
			for _, b := range s.books {
				total = total*5 + b[0].v
			}
		}
	}
	return total
}

// nestedLength is the MaxLength for the inputs below.
const nestedLength = 2

// randomNested makes random values of types that contain themselves, some of
// them just too big to be covered.
type randomNested struct {
	*rand.Rand
	links  []*link
	shelfs []*shelf
}

// size is how many elements to put in a slice or map that is down levels from
// the end of what is covered.
func (r *randomNested) size(down int) int {
	switch {
	case down < 0, down == 0 && r.IntN(12) > 0:
		return 0
	case r.IntN(25) == 0:
		return nestedLength + 1
	}
	return r.IntN(nestedLength + 1)
}

func (r *randomNested) small() int8 { return int8(r.IntN(256)) }

// randomSlice makes a slice of a random size, which may be nil if it is empty.
func randomSlice[T any](r *randomNested, down int, elem func() T) []T {
	n := r.size(down)
	if n == 0 && r.IntN(2) == 0 {
		return nil
	}
	s := make([]T, n)
	for i := range s {
		s[i] = elem()
	}
	return s
}

func (r *randomNested) node(down int) node {
	return node{r.small(), randomSlice(r, down, func() node { return r.node(down - 1) })}
}

func (r *randomNested) wood(down int) wood {
	return randomSlice(r, down, func() wood { return r.wood(down - 1) })
}

// link may return one made earlier, even one that leads to it.
func (r *randomNested) link(down int) *link {
	switch pick := r.IntN(8); {
	case pick == 0:
		return nil
	case pick < 3 && len(r.links) > 0:
		return r.links[r.IntN(len(r.links))]
	}
	l := &link{v: r.small()}
	r.links = append(r.links, l)
	l.next = randomSlice(r, down, func() *link { return r.link(down - 1) })
	return l
}

func (r *randomNested) atlas(down int) atlas {
	a := atlas{v: r.small()}
	if n := r.size(down); n > 0 || r.IntN(2) == 0 {
		a.pages = map[int8]atlas{}
		for i := range n {
			a.pages[int8(i+r.IntN(2)*4)] = r.atlas(down - 1)
		}
	}
	return a
}

func (r *randomNested) shelf(down int) *shelf {
	if len(r.shelfs) > 0 && r.IntN(4) == 0 {
		return r.shelfs[r.IntN(len(r.shelfs))]
	}
	s := &shelf{v: r.small()}
	r.shelfs = append(r.shelfs, s)
	s.books = randomSlice(r, down, func() [1]book {
		b := book{v: r.small()}
		if n := r.size(down); n > 0 {
			b.cites = map[int8]*shelf{}
			for i := range n {
				b.cites[int8(i)] = r.shelf(down - 1)
			}
		}
		return [1]book{b}
	})
	return s
}

// describer finds the variables that describe a Go value, and works out whether
// the value is too big to be covered.
type describer struct {
	env     term.Env
	names   map[any]string       // of pointers met so far
	leading map[reflect.Type]int // how many of each type lead to the value being described
	tooBig  bool
}

// next describes v, which a slice, map or pointer leads to. More than
// nestedLength of a type in a row are too many.
func (d *describer) next(v reflect.Value, in symex.Input) {
	if v.Kind() == reflect.Pointer {
		d.pointer(v, in) // what it points at is what counts
		return
	}
	d.leading[v.Type()]++
	defer func() { d.leading[v.Type()]-- }()
	if d.leading[v.Type()] > nestedLength {
		d.tooBig = true
		return
	}
	d.describe(v, in)
}

func (d *describer) describe(v reflect.Value, in symex.Input) {
	switch v.Kind() {
	case reflect.Int8:
		d.env[in.Var.Name()] = uint64(uint8(v.Int()))
	case reflect.Struct:
		for i := range v.NumField() {
			d.describe(v.Field(i), in.Parts[i])
		}
	case reflect.Array:
		for i := range v.Len() {
			d.describe(v.Index(i), in.Parts[i])
		}
	case reflect.Slice:
		d.sized(v, in)
		for i := range min(v.Len(), nestedLength) {
			d.next(v.Index(i), at(in.Parts, i))
		}
	case reflect.Map:
		d.sized(v, in)
		i := 0
		for key, val := range v.Seq2() {
			if i < len(in.Keys) {
				d.describe(key, in.Keys[i])
			}
			if i < nestedLength {
				d.next(val, at(in.Parts, i))
			}
			i++
		}
	case reflect.Pointer:
		d.pointer(v, in)
	default:
		panic("no variables for " + v.String())
	}
}

// emptyMaps makes every map in in empty, as random keys may clash.
func (d *describer) emptyMaps(in symex.Input) {
	if in.Len != nil && len(in.Keys) > 0 {
		d.env[in.Len.Name()] = 0
	}
	for _, part := range in.Parts {
		d.emptyMaps(part)
	}
}

func (d *describer) sized(v reflect.Value, in symex.Input) {
	d.env[in.Len.Name()], d.env[in.IsNil.Name()] = uint64(v.Len()), bit(v.IsNil())
	d.tooBig = d.tooBig || v.Len() > nestedLength
}

func (d *describer) pointer(v reflect.Value, in symex.Input) {
	d.env[in.IsNil.Name()] = bit(v.IsNil())
	if v.IsNil() {
		return
	}
	if known, ok := d.names[v.Pointer()]; ok {
		for _, same := range in.SameAs {
			if same.Name == known {
				d.env[same.When.Name()] = 1
			}
		}
		return
	}
	d.names[v.Pointer()] = in.Name
	d.next(v.Elem(), at(in.Parts, 0))
}

// at returns parts[i], or nothing if the value is too far to have a description.
func at(parts []symex.Input, i int) symex.Input {
	if i < len(parts) {
		return parts[i]
	}
	return symex.Input{}
}

// TestNestedInputsMatchGo runs code on random values of types that contain
// themselves, and compares it with the formulas. Each value must either be
// covered, and then lead to what Go gives, or be reported as too long.
func TestNestedInputsMatchGo(t *testing.T) {
	t.Parallel()
	pkg := build(t, nestedSrc)
	for name, run := range map[string]func(r *randomNested) (input any, run func() int8){
		"Sum":      func(r *randomNested) (any, func() int8) { n := r.node(2); return n, func() int8 { return nodeSum(n) } },
		"Leftmost": func(r *randomNested) (any, func() int8) { n := r.node(2); return n, func() int8 { return leftmost(n) } },
		"Changed": func(r *randomNested) (any, func() int8) {
			n := r.node(2)
			return n, func() int8 { return changedNode(n) }
		},
		"Nils":   func(r *randomNested) (any, func() int8) { n := r.node(2); return n, func() int8 { return nils(n) } },
		"Linked": func(r *randomNested) (any, func() int8) { l := r.link(2); return l, func() int8 { return linked(l) } },
		"Pages":  func(r *randomNested) (any, func() int8) { a := r.atlas(2); return a, func() int8 { return pages(a) } },
		"Trees":  func(r *randomNested) (any, func() int8) { w := r.wood(2); return w, func() int8 { return trees(w) } },
		"Shelved": func(r *randomNested) (any, func() int8) {
			s := *r.shelf(2)
			return s, func() int8 { return shelved(s) }
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			tr, err := symex.Translate(pkg.Func(name), symex.Options{MaxLength: nestedLength})
			require.NoError(t, err)
			tooLong, fails := fires(tr.LongInputs), term.Or(fires(tr.Limits), fires(tr.Panics))
			covered := 0
			const tries = 300
			for seed := range uint64(tries) {
				r := &randomNested{Rand: rand.New(rand.NewPCG(seed, 0))}
				input, run := run(r)
				d := &describer{env: term.Env{}, names: map[any]string{}, leading: map[reflect.Type]int{}}
				for _, v := range tr.Vars { // for elements that aren't there
					switch v.Sort().Width() {
					case 8:
						d.env[v.Name()] = uint64(r.IntN(256))
					case 64: // a length
						d.env[v.Name()] = uint64(r.IntN(nestedLength + 2))
					default:
						d.env[v.Name()] = 0
					}
				}
				for _, v := range tr.Choices { // which way it goes shouldn't matter
					d.env[v.Name()] = uint64(r.IntN(2))
				}
				d.emptyMaps(tr.Params[0])
				d.describe(reflect.ValueOf(input), tr.Params[0])
				got := term.EvalAll([]*term.Term{tooLong, tr.Assumptions, fails, tr.Result}, d.env)

				require.Equal(t, bit(d.tooBig), got[0], "whether it is too long, for %+v", input)
				if d.tooBig {
					continue
				}
				covered++
				require.EqualValues(t, 1, got[1], "whether it is possible, for %+v", input)
				require.EqualValues(t, 0, got[2], "whether it fails, for %+v", input)
				require.Equal(t, u(run()), got[3], "result for %+v", input)
			}
			assert.Greater(t, covered, tries/3)
			assert.Less(t, covered, tries)
		})
	}
}
