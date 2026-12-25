package symex_test

import (
	"fmt"
	"math/rand/v2"
	"strings"
	"testing"
	"unsafe"

	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// innerSrc is what the random programs below start with, and innerWorld holds
// the same things in real memory.
const innerSrc = `package p

type Pair struct{ X, Y int8 }

type Holder struct {
	A    int8
	P    *int8
	In   Pair
	List [2]int8
	Next *Pair
}

var G = Pair{3, 4}

func F(p *int8, h *Holder, t *Pair, xs []int8, ts []Pair, q *int8, k *Holder) int {
	sum := 0
`

type (
	innerPair   struct{ X, Y int8 }
	innerHolder struct {
		A    int8
		P    *int8
		In   innerPair
		List [2]int8
		Next *innerPair
	}
	innerWorld struct {
		p   *int8
		h   *innerHolder
		t   *innerPair
		xs  []int8
		ts  []innerPair
		q   *int8
		k   *innerHolder
		g   innerPair
		sum int
	}
)

// innerPlaces are the variables that the programs use, as written and in real
// memory.
var innerPlaces = []struct {
	src string
	at  func(w *innerWorld) *int8
}{
	{"*p", func(w *innerWorld) *int8 { return w.p }},
	{"*q", func(w *innerWorld) *int8 { return w.q }},
	{"h.A", func(w *innerWorld) *int8 { return &w.h.A }},
	{"*h.P", func(w *innerWorld) *int8 { return w.h.P }},
	{"h.In.Y", func(w *innerWorld) *int8 { return &w.h.In.Y }},
	{"h.List[1]", func(w *innerWorld) *int8 { return &w.h.List[1] }},
	{"h.Next.X", func(w *innerWorld) *int8 { return &w.h.Next.X }},
	{"k.In.X", func(w *innerWorld) *int8 { return &w.k.In.X }},
	{"k.In.Y", func(w *innerWorld) *int8 { return &w.k.In.Y }},
	{"*k.P", func(w *innerWorld) *int8 { return w.k.P }},
	{"t.X", func(w *innerWorld) *int8 { return &w.t.X }},
	{"t.Y", func(w *innerWorld) *int8 { return &w.t.Y }},
	{"xs[0]", func(w *innerWorld) *int8 { return &w.xs[0] }},
	{"xs[1]", func(w *innerWorld) *int8 { return &w.xs[1] }},
	{"ts[0].X", func(w *innerWorld) *int8 { return &w.ts[0].X }},
	{"ts[1].Y", func(w *innerWorld) *int8 { return &w.ts[1].Y }},
	{"G.X", func(w *innerWorld) *int8 { return &w.g.X }}, // these two are only read
	{"G.Y", func(w *innerWorld) *int8 { return &w.g.Y }},
}

const innerWritten = 16 // how many of innerPlaces may be written

// innerPairs are the variables of type Pair, likewise.
var innerPairs = []struct {
	src string
	at  func(w *innerWorld) *innerPair
}{
	{"*t", func(w *innerWorld) *innerPair { return w.t }},
	{"h.In", func(w *innerWorld) *innerPair { return &w.h.In }},
	{"k.In", func(w *innerWorld) *innerPair { return &w.k.In }},
	{"*h.Next", func(w *innerWorld) *innerPair { return w.h.Next }},
	{"ts[1]", func(w *innerWorld) *innerPair { return &w.ts[1] }},
	{"G", func(w *innerWorld) *innerPair { return &w.g }},
}

// innerProgram returns a random program, and a function that does the same.
func innerProgram(r *rand.Rand) (src string, run func(w *innerWorld)) {
	var text strings.Builder
	text.WriteString(innerSrc)
	var steps []func(w *innerWorld)
	add := func(src string, step func(w *innerWorld)) {
		text.WriteString("\t" + src + "\n")
		steps = append(steps, step)
	}
	for range 2 + r.IntN(4) {
		a, b := innerPlaces[r.IntN(innerWritten)], innerPlaces[r.IntN(len(innerPlaces))]
		s, u := innerPairs[r.IntN(len(innerPairs)-1)], innerPairs[r.IntN(len(innerPairs))]
		c := int8(r.IntN(100))
		switch r.IntN(6) {
		case 0:
			add(fmt.Sprintf("%s = %d", a.src, c), func(w *innerWorld) { *a.at(w) = c })
		case 1:
			add(fmt.Sprintf("%s += %s", a.src, b.src), func(w *innerWorld) { *a.at(w) += *b.at(w) })
		case 2:
			add(fmt.Sprintf("%s = %s", s.src, u.src), func(w *innerWorld) { *s.at(w) = *u.at(w) })
		case 3:
			add(fmt.Sprintf("if %s == %s { sum += %d }", addressOf(a.src), addressOf(b.src), c), func(w *innerWorld) {
				if a.at(w) == b.at(w) {
					w.sum += int(c)
				}
			})
		case 4:
			add(fmt.Sprintf("if %s == %s { sum += %d }", addressOf(s.src), addressOf(u.src), c), func(w *innerWorld) {
				if s.at(w) == u.at(w) {
					w.sum += int(c)
				}
			})
		case 5: // only on one path
			add(fmt.Sprintf("if %s > 50 { %s = %d }", b.src, a.src, c), func(w *innerWorld) {
				if *b.at(w) > 50 {
					*a.at(w) = c
				}
			})
		}
	}
	for range 3 {
		b := innerPlaces[r.IntN(len(innerPlaces))]
		add(fmt.Sprintf("sum = sum*3 + int(%s)", b.src), func(w *innerWorld) { w.sum = w.sum*3 + int(*b.at(w)) })
	}
	text.WriteString("\treturn sum\n}\n")
	return text.String(), func(w *innerWorld) {
		for _, step := range steps {
			step(w)
		}
	}
}

func addressOf(place string) string {
	if p, ok := strings.CutPrefix(place, "*"); ok {
		return p
	}
	return "&" + place
}

// newInnerWorld returns random inputs, whose pointers often point at or inside
// each other.
func newInnerWorld(r *rand.Rand) *innerWorld {
	val := func() int8 { return int8(r.Uint32()) }
	pair := func() innerPair { return innerPair{val(), val()} }
	w := &innerWorld{
		g: innerPair{3, 4}, xs: []int8{val(), val()}, ts: []innerPair{pair(), pair()},
		h: &innerHolder{A: val(), In: pair(), List: [2]int8{val(), val()}},
		k: &innerHolder{A: val(), In: pair(), List: [2]int8{val(), val()}},
	}
	if r.IntN(3) == 0 {
		w.k = w.h
	}
	own := pair()
	pairs := []*innerPair{&own, &w.h.In, &w.k.In, &w.ts[0], &w.ts[1], &w.g}
	aPair := func() *innerPair { return pairs[r.IntN(len(pairs))] }
	w.t, w.h.Next = aPair(), aPair()
	if w.k != w.h {
		w.k.Next = aPair()
	}
	loose := val()
	bytes := []*int8{
		&loose, &w.h.A, &w.h.In.X, &w.h.In.Y, &w.h.List[0], &w.h.List[1], &w.k.A, &w.k.In.Y, &w.k.List[1],
		&w.xs[0], &w.xs[1], &w.ts[0].X, &w.ts[1].Y, &w.g.X, &w.g.Y, &own.X, &own.Y,
	}
	aByte := func() *int8 { return bytes[r.IntN(len(bytes))] }
	w.p, w.q, w.h.P = aByte(), aByte(), aByte()
	if w.k != w.h {
		w.k.P = aByte()
	}
	return w
}

// innerModel works out the variables of a translation that stand for a world.
type innerModel struct {
	env  term.Env
	at   map[unsafe.Pointer]map[string]string // the name of each pointer so far, by what it points at and its type
	room map[string]unsafe.Pointer            // where what each pointer or slice leads to starts
	g    *innerPair
}

func (m *innerModel) set(v *term.Term, to uint64) { m.env[v.Name()] = to }

func (m *innerModel) number(in symex.Input, v int8) { m.set(in.Var, uint64(uint8(v))) }

// pointer sets the variables for a pointer to at, which has type typ. It calls
// hold if the pointer has a variable of its own.
func (m *innerModel) pointer(in symex.Input, at unsafe.Pointer, typ string, hold func(in symex.Input)) {
	if in.Unseen { // nothing reads it
		return
	}
	m.set(in.IsNil, 0)
	for _, same := range in.SameAs {
		m.set(same.When, 0)
	}
	if m.at[at] == nil {
		m.at[at] = map[string]string{}
	}
	if first, ok := m.at[at][typ]; ok {
		for _, same := range in.SameAs {
			if same.Name == first {
				m.set(same.When, 1)
			}
		}
		return
	}
	m.at[at][typ] = in.Name
	if in.Inside != nil {
		m.set(in.Inside.Spot, 0)
		for i, part := range in.Inside.Parts {
			if m.where(part) == at {
				m.set(in.Inside.Spot, uint64(i+1))
				return
			}
		}
	}
	hold(in.Parts[0])
}

// where returns the address of part.
func (m *innerModel) where(part symex.Inside) unsafe.Pointer {
	switch part.Text {
	case "&G":
		return unsafe.Pointer(m.g)
	case "&G.X":
		return unsafe.Pointer(&m.g.X)
	case "&G.Y":
		return unsafe.Pointer(&m.g.Y)
	}
	start := m.room[part.Of]
	if start == nil {
		return nil // that pointer has no variable of its own
	}
	field := func(p *innerPair, path []int) unsafe.Pointer {
		return []unsafe.Pointer{unsafe.Pointer(p), unsafe.Pointer(&p.X), unsafe.Pointer(&p.Y)}[len(path)*(1+sum(path))]
	}
	switch part.Of {
	case "xs":
		return unsafe.Add(start, part.Path[0])
	case "ts":
		return field((*innerPair)(unsafe.Add(start, part.Path[0]*2)), part.Path[1:])
	case "h", "k":
		h := (*innerHolder)(start)
		switch part.Path[0] {
		case 0:
			return unsafe.Pointer(&h.A)
		case 2:
			return field(&h.In, part.Path[1:])
		case 3:
			return unsafe.Pointer(&h.List[part.Path[1]])
		}
	}
	return field((*innerPair)(start), part.Path)
}

func sum(path []int) int {
	total := 0
	for _, i := range path {
		total += i
	}
	return total
}

func (m *innerModel) pair(in symex.Input, v innerPair) {
	m.number(in.Parts[0], v.X)
	m.number(in.Parts[1], v.Y)
}

func (m *innerModel) byteAt(in symex.Input, p *int8) {
	m.pointer(in, unsafe.Pointer(p), "int8", func(in symex.Input) { m.number(in, *p) })
}

func (m *innerModel) pairAt(in symex.Input, p *innerPair) {
	m.pointer(in, unsafe.Pointer(p), "Pair", func(in symex.Input) { m.pair(in, *p) })
}

func (m *innerModel) holderAt(in symex.Input, p *innerHolder) {
	m.pointer(in, unsafe.Pointer(p), "Holder", func(in symex.Input) {
		m.number(in.Parts[0], p.A)
		m.byteAt(in.Parts[1], p.P)
		m.pair(in.Parts[2], p.In)
		m.number(in.Parts[3].Parts[0], p.List[0])
		m.number(in.Parts[3].Parts[1], p.List[1])
		m.pairAt(in.Parts[4], p.Next)
	})
}

// modelOf returns the variables of tr that stand for w. A pointer only has a
// variable of its own if it is the first to it and that isn't inside anything
// that tr links it to. What it holds is then a copy.
func modelOf(tr *symex.Translation, w *innerWorld) term.Env {
	m := &innerModel{env: term.Env{}, at: map[unsafe.Pointer]map[string]string{}, g: &w.g, room: map[string]unsafe.Pointer{
		"xs": unsafe.Pointer(&w.xs[0]), "ts": unsafe.Pointer(&w.ts[0]), "h": unsafe.Pointer(w.h),
	}}
	if w.k != w.h {
		m.room["k"] = unsafe.Pointer(w.k)
	}
	for _, pass := range []int{1, 2} { // the first finds which pointers have their own Pair
		m.env, m.at = term.Env{}, map[unsafe.Pointer]map[string]string{}
		m.byteAt(tr.Params[0], w.p)
		m.holderAt(tr.Params[1], w.h)
		m.pairAt(tr.Params[2], w.t)
		for i := range 2 {
			m.number(tr.Params[3].Parts[i], w.xs[i])
			m.pair(tr.Params[4].Parts[i], w.ts[i])
		}
		for _, p := range tr.Params[3:5] {
			m.set(p.Len, 2)
			m.set(p.IsNil, 0)
		}
		m.byteAt(tr.Params[5], w.q)
		m.holderAt(tr.Params[6], w.k)
		if pass == 1 {
			m.addRoom(tr.Params[1].Parts[0].Parts[4], w.h.Next)
			m.addRoom(tr.Params[2], w.t)
			m.addRoom(tr.Params[6].Parts[0].Parts[4], w.k.Next)
		}
	}
	return m.env
}

func (m *innerModel) addRoom(in symex.Input, p *innerPair) {
	if in.Unseen {
		return
	}
	spot := uint64(0)
	if in.Inside != nil {
		spot = m.env[in.Inside.Spot.Name()]
	}
	if m.at[unsafe.Pointer(p)]["Pair"] == in.Name && spot == 0 {
		m.room[in.Name] = unsafe.Pointer(p)
	}
}

// TestPointersInsideOtherInputsDoWhatGoDoes compares random programs whose
// inputs point at and inside each other, and at a package-level variable, with
// the same steps in real memory. Where a translation leaves out that a pointer
// may point somewhere, as the code can't tell, a copy must do just the same.
func TestPointersInsideOtherInputsDoWhatGoDoes(t *testing.T) {
	t.Parallel()
	const seed, programs, worlds = 1, 150, 40
	linked := 0
	for i := range programs {
		r := rand.New(rand.NewPCG(seed, uint64(i)))
		src, run := innerProgram(r)
		tr, err := symex.Translate(build(t, src).Func("F"), symex.Options{MaxLength: 2})
		require.NoError(t, err, src)
		for range worlds {
			w := newInnerWorld(r)
			env := modelOf(tr, w)
			for _, v := range tr.Vars {
				if _, set := env[v.Name()]; !set {
					env[v.Name()] = 0
				}
			}
			require.EqualValues(t, 1, term.Eval(tr.Assumptions, env), "these inputs are ruled out: %+v\nh = %+v\nk = %+v\n%s", w, w.h, w.k, src)
			require.False(t, anyFires(tr.Panics, env) || anyFires(tr.Limits, env), src)
			if anyFires(tr.Elsewhere, env) {
				linked++
			}
			run(w)
			require.Equal(t, w.sum, int(int64(term.Eval(tr.Result, env))), "%+v\n%s", w, src)
		}
	}
	require.Greater(t, linked, programs, "too few inputs point at the package-level variable")
}
