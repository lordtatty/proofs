package symex_test

import (
	"fmt"
	"math/rand/v2"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// TestGoroutinesAreCoveredInEveryOrder makes random programs that start
// goroutines and wait for them, right or wrong. It works out all that each can do
// by trying every order that Go could run its steps in. The formulas must allow
// each result, and say that they can't tell if goroutines can use a variable at the
// same time or wait for ever.
//
// Running the programs would say little, as Go nearly always picks the same order.
func TestGoroutinesAreCoveredInEveryOrder(t *testing.T) {
	t.Parallel()
	counts := map[string]int{}
	t.Cleanup(func() { // once every program is done
		t.Logf("%v", counts)
	})
	results := make(chan string, 8**programCount)
	for i := range *programCount {
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			t.Parallel()
			p := randomThreads(rand.New(rand.NewPCG(*programSeed, uint64(i))))
			for _, r := range p.compare(t) {
				results <- r
			}
		})
	}
	t.Cleanup(func() {
		close(results)
		for r := range results {
			counts[r]++
		}
		assert.Greater(t, counts["safe, and told"], *programCount/2, "too few programs are safe to say much")
		assert.Greater(t, counts["unsafe"], *programCount/2, "too few programs are unsafe to say much")
		assert.Greater(t, counts["safe, and told"], counts["safe, but not told"], "the formulas can't tell too often")
	})
}

// threads is a program with goroutines, whose variables are v0 to v2 and a[0] to
// a[2].
type threads struct {
	*rand.Rand
	body  []stmt
	fail  int       // how many errors it has
	limit int       // how many goroutines w2 may run at once, or 0 for any number
	own   []operand // what the code being made mostly keeps to, or none for anything
	left  []operand // what no goroutine has for its own yet

	guarded []operand // what is only used with m0 locked, or none for anything
}

// stmt is a statement. What the parts are for depends on kind.
type stmt struct {
	kind     string
	to, x, y operand
	op       string
	group    int
	body     []stmt
	early    bool // whether a goroutine calls Done first, and not last
	fails    int  // which error a goroutine of an errgroup.Group may return
	isShared bool // whether it uses RLock, and not Lock
}

// operand is a variable or a number.
type operand struct {
	name string // a variable, or an array
	at   string // the index in that
	n    int
}

func (o operand) String() string {
	switch {
	case o.name == "":
		return strconv.Itoa(o.n)
	case o.at != "":
		return o.name + "[" + o.at + "]"
	}
	return o.name
}

// place returns which variable o is when the program is given a and b, or -1.
func (o operand) place(a, b int8) int {
	switch o.at {
	case "":
		if o.name == "" {
			return -1
		}
		return int(o.name[1] - '0')
	case "a&1":
		return 3 + int(a&1)
	case "b&1":
		return 3 + int(b&1)
	}
	return 3 + int(o.at[0]-'0')
}

func randomThreads(r *rand.Rand) *threads {
	p := &threads{Rand: r}
	careful := r.IntN(4) > 0
	if careful { // or nearly all of the programs would have a race
		for i := range 3 {
			p.left = append(p.left, operand{name: fmt.Sprintf("v%d", i)}, operand{name: "s", at: strconv.Itoa(i)})
		}
		r.Shuffle(len(p.left), func(i, j int) { p.left[i], p.left[j] = p.left[j], p.left[i] })
		p.own, p.left = p.left[:1], p.left[1:]
		if r.IntN(2) == 0 {
			p.guarded, p.left = p.left[:1], p.left[1:]
		}
	}
	p.limit = max(r.IntN(8)-5, 0)
	p.body = p.stmts(3+r.IntN(4), 0)
	p.own = nil
	for group := range 3 {
		if careful || r.IntN(8) > 0 {
			p.body = append(p.body, stmt{kind: []string{"wait", "wait", "groupWait"}[group], group: group, to: p.variable()})
		}
	}
	p.body = append(p.body, p.stmt(2)...)
	return p
}

// goroutine returns the body of a goroutine.
func (p *threads) goroutine(depth int) []stmt {
	outer := p.own
	if len(p.left) > 0 {
		p.own, p.left = p.left[:1], p.left[1:]
	}
	body := p.stmts(1+p.IntN(2), depth)
	if len(p.guarded) > 0 && depth == 1 { // something that takes a turn, most likely just once
		body = slices.Concat(p.stmts(p.IntN(2), depth), p.turn(depth), p.stmts(p.IntN(2), depth))
	}
	p.own = outer
	return body
}

// variable returns something to read or write. There are enough for goroutines to
// often have their own.
func (p *threads) variable() operand {
	if len(p.own) > 0 && p.IntN(40) > 0 {
		return p.own[0]
	}
	if p.IntN(2) == 0 {
		return operand{name: fmt.Sprintf("v%d", p.IntN(3))}
	}
	return operand{name: "s", at: []string{"0", "1", "2", "a&1", "b&1"}[p.IntN(5)]}
}

func (p *threads) operand() operand {
	if p.IntN(3) > 0 {
		return operand{n: p.IntN(5)}
	}
	return p.variable()
}

func (p *threads) stmts(count, depth int) []stmt {
	var body []stmt
	for range count {
		body = append(body, p.stmt(depth)...)
	}
	return body
}

func (p *threads) stmt(depth int) []stmt {
	kinds := []string{"set", "set", "append", "if", "go", "go", "wgGo", "wgGo", "groupGo", "groupGo", "bareGo", "add", "done", "wait"}
	if depth > 0 {
		kinds = []string{"set", "if", "wgGo", "groupGo", "append", "wait", "done", "add"}
	}
	if depth > 1 {
		kinds = []string{"set", "append", "if"}
	}
	if len(p.own) > 0 && p.IntN(8) > 0 {
		kinds = map[int][]string{0: {"set", "go", "wgGo", "groupGo", "groupGo"}, 1: {"set", "set", "if"}}[min(depth, 1)]
		if depth == 1 && p.IntN(12) == 0 {
			kinds = []string{"groupGo"}
		}
	}
	s := stmt{kind: kinds[p.IntN(len(kinds))], to: p.variable(), x: p.operand(), y: p.operand(), op: []string{"+", "-", "^"}[p.IntN(3)], group: p.IntN(2)}
	if p.IntN(12) == 0 {
		return p.turn(depth)
	}
	if depth == 0 && len(p.left) > 0 && p.IntN(12) == 0 {
		return p.afterAnother()
	}
	switch s.kind {
	case "if":
		s.body = p.stmts(1, max(depth, 1))
	case "go", "wgGo", "bareGo":
		s.body, s.early = p.goroutine(depth+1), p.IntN(8) == 0
		if s.kind == "go" && p.IntN(8) > 0 {
			return []stmt{{kind: "add", group: s.group}, s}
		}
	case "groupGo":
		s.body = p.goroutine(depth + 1)
		p.fail++
		s.fails = p.fail
		if depth == 0 && p.limit > 0 && p.IntN(3) == 0 { // with a goroutine that starts another in the same group
			p.fail++
			inner := stmt{kind: "groupGo", body: p.goroutine(2), x: s.x, y: s.x, fails: p.fail}
			s.body = append(s.body, inner, stmt{kind: "done", group: s.group})
			return []stmt{{kind: "add", group: s.group}, s, {kind: "wait", group: s.group}}
		}
	case "wait":
		if depth == 0 && p.IntN(8) == 0 { // fine unless what it waits for needs m1
			return []stmt{{kind: "lock", group: 1, body: []stmt{s}}}
		}
	}
	return []stmt{s}
}

// turn returns something that goroutines can only do one after another.
func (p *threads) turn(depth int) []stmt {
	s := stmt{to: p.variable(), x: p.operand(), group: p.IntN(2)}
	s.kind = []string{"lock", "lock", "lock", "lock", "bump", "ticket", "load", "once"}[p.IntN(8)]
	switch s.kind {
	case "lock":
		s.isShared, s.early = p.IntN(4) == 0, p.IntN(30) == 0
		if len(p.guarded) > 0 {
			s.group = 0
		}
		s.body = p.lockedStmts(s.isShared)
	case "once":
		s.body = p.lockedStmts(false)
	}
	if depth == 1 && p.IntN(8) == 0 { // what a goroutine does after its turn is safe only in some orders
		return []stmt{s, {kind: "set", to: p.variable(), x: p.guardedOr(p.variable()), y: operand{n: 1}, op: "+"}}
	}
	return []stmt{s}
}

// afterAnother returns two goroutines, where one only does something if the other
// went first, and then code that waits for them.
func (p *threads) afterAnother() []stmt {
	saw := p.left[0]
	then := []stmt{{kind: "done", group: 1}, {kind: "lock", group: 1, body: []stmt{{kind: "set", to: saw, x: saw, y: operand{n: 1}, op: "+"}}}, p.stmts(1, 2)[0]}[p.IntN(3)]
	one := stmt{kind: "wgGo", body: []stmt{{kind: "load", to: saw}, {kind: "if", x: saw, body: []stmt{then}}}}
	other := stmt{kind: "wgGo", body: []stmt{{kind: "bump", x: operand{n: 3}}}}
	both := []stmt{one, other}
	if p.IntN(2) == 0 {
		both = []stmt{other, one}
	}
	if then.kind == "done" {
		both = append([]stmt{{kind: "add", group: 1}}, both...)
	}
	wait := []stmt{{kind: "wait"}}
	if p.IntN(2) == 0 {
		wait = []stmt{{kind: "lock", group: 1, body: wait}}
	}
	return slices.Concat(both, wait, []stmt{{kind: "wait", group: 1}})
}

func (p *threads) guardedOr(o operand) operand {
	if len(p.guarded) > 0 {
		return p.guarded[0]
	}
	return o
}

// lockedStmts returns what code does with a mutex locked.
func (p *threads) lockedStmts(isShared bool) []stmt {
	if len(p.guarded) == 0 || p.IntN(20) == 0 {
		return p.stmts(1+p.IntN(2), 2)
	}
	change := stmt{kind: "set", to: p.guarded[0], x: p.guarded[0], y: p.operand(), op: []string{"+", "+", "+", "-", "^"}[p.IntN(5)]}
	if isShared || p.IntN(4) == 0 {
		change.to = p.variable()
	}
	body := []stmt{change}
	if p.IntN(4) == 0 {
		body = []stmt{{kind: "if", x: p.guarded[0], body: body}}
	}
	if p.IntN(4) == 0 {
		body = append(body, stmt{kind: "set", to: p.variable(), x: p.guarded[0], y: p.operand(), op: "+"})
	}
	return body
}

// onceSource is sync.Once, whose own source isn't loaded here. It always locks the
// mutex, as symex takes sync.Once to do.
const onceSource = `
type once struct {
	done uint32
	m    sync.Mutex
}

func (o *once) Do(f func()) {
	o.m.Lock()
	defer o.m.Unlock()
	if atomic.LoadUint32(&o.done) == 0 {
		defer atomic.StoreUint32(&o.done, 1)
		f()
	}
}
`

// source returns the program as Go code.
func (p *threads) source() string {
	var b strings.Builder
	b.WriteString("package p\n\nimport (\n\t\"errors\"\n\t\"sync\"\n\t\"sync/atomic\"\n\n\t\"golang.org/x/sync/errgroup\"\n)\n\n")
	for i := range p.fail {
		fmt.Fprintf(&b, "var e%d = errors.New(\"%d\")\n", i+1, i+1)
	}
	b.WriteString("\nfunc F(a, b int8) int {\n\tvar w0, w1 sync.WaitGroup\n\tvar w2 errgroup.Group\n\tvar m0, m1 sync.RWMutex\n\tvar o once\n\tvar c int64\n\tv0, v1, v2, s := 1, 2, 3, []int{4, 5, 6}\n")
	if p.limit > 0 {
		fmt.Fprintf(&b, "\tw2.SetLimit(%d)\n", p.limit)
	}
	p.write(&b, p.body, "\t")
	b.WriteString("\t_, _, _, _, _, _ = &w0, &w1, &w2, &m0, &m1, &o\n\treturn v0 + 10*v1 + 100*v2 + 1000*s[0] + 10000*s[1] + 100000*s[2] + 1000000*int(atomic.LoadInt64(&c))\n}\n\nvar _ = errors.New\n" + onceSource)
	return b.String()
}

func (p *threads) write(b *strings.Builder, body []stmt, indent string) {
	line := func(format string, args ...any) { b.WriteString(indent + fmt.Sprintf(format, args...) + "\n") }
	inside := func() { p.write(b, body[0].body, indent+"\t") }
	for ; len(body) > 0; body = body[1:] {
		s := body[0]
		switch s.kind {
		case "set":
			line("%v = %v %s %v", s.to, s.x, s.op, s.y)
		case "append":
			line("%v = append(s[:1], %v)[1]", s.to, s.x)
		case "if":
			line("if %v > 2 {", s.x)
			inside()
			line("}")
		case "lock":
			which := ""
			if s.isShared {
				which = "R"
			}
			line("m%d.%sLock()", s.group, which)
			p.write(b, s.body, indent)
			if !s.early {
				line("m%d.%sUnlock()", s.group, which)
			}
		case "once":
			line("o.Do(func() {")
			inside()
			line("})")
		case "bump":
			line("atomic.AddInt64(&c, int64(%v))", s.x)
		case "ticket":
			line("%v = int(atomic.AddInt64(&c, int64(%v)))", s.to, s.x)
		case "load":
			line("%v = int(atomic.LoadInt64(&c))", s.to)
		case "go":
			when := "defer "
			if s.early {
				when = ""
			}
			line("go func() {\n%s\t%sw%d.Done()", indent, when, s.group)
			inside()
			line("}()")
		case "bareGo":
			line("go func() {")
			inside()
			line("}()")
		case "wgGo":
			line("w%d.Go(func() {", s.group)
			inside()
			line("})")
		case "groupGo":
			line("w2.Go(func() error {")
			inside()
			line("\tif %v > 2 {\n%s\t\treturn e%d\n%s\t}\n%s\treturn nil", s.y, indent, s.fails, indent, indent)
			line("})")
		case "add":
			line("w%d.Add(1)", s.group)
		case "done":
			line("w%d.Done()", s.group)
		case "wait":
			line("w%d.Wait()", s.group)
		case "groupWait":
			line("switch w2.Wait() {")
			for i := range p.fail {
				line("case e%d:\n%s\t%v = %d", i+1, indent, s.to, 50+i)
			}
			line("}")
		}
	}
}

// move is what a goroutine can do with nothing happening in between.
type move struct {
	kind  string
	place int // the variable read or written, or the group, or how many steps to skip
	n     int // which register a read fills, or how much to add, or the error
	value func(regs [2]int) int
	start []move // the goroutine started
}

// steps returns what body does when the program is given a and b.
func steps(body []stmt, a, b int8) []move {
	var out []move
	read := func(reg int, o operand) {
		if at := o.place(a, b); at >= 0 {
			out = append(out, move{kind: "read", place: at, n: reg})
		} else {
			out = append(out, move{kind: "set", n: reg, value: func([2]int) int { return o.n }})
		}
	}
	first := func(regs [2]int) int { return regs[0] }
	for _, s := range body {
		inner := steps(s.body, a, b)
		done := move{kind: "add", place: s.group, n: -1}
		switch s.kind {
		case "set":
			read(0, s.x)
			read(1, s.y)
			out = append(out, move{kind: "write", place: s.to.place(a, b), value: func(regs [2]int) int {
				return map[string]int{"+": regs[0] + regs[1], "-": regs[0] - regs[1], "^": regs[0] ^ regs[1]}[s.op]
			}})
		case "append":
			read(0, s.x)
			out = append(out, move{kind: "write", place: 4, value: first}, move{kind: "read", place: 4},
				move{kind: "write", place: s.to.place(a, b), value: first})
		case "if":
			read(0, s.x)
			out = append(append(out, move{kind: "unless", place: len(inner)}), inner...)
		case "lock":
			mode := 0
			if s.isShared {
				mode = 1
			}
			out = append(append(out, move{kind: "lock", place: s.group, n: mode}), inner...)
			if !s.early {
				out = append(out, move{kind: "unlock", place: s.group, n: mode})
			}
		case "once":
			out = append(append(out, move{kind: "lock", place: 2}, move{kind: "unlessDone", place: len(inner)}), inner...)
			out = append(out, move{kind: "unlock", place: 2})
		case "bump", "ticket", "load":
			if s.kind == "load" {
				s.x = operand{}
			}
			read(0, s.x)
			out = append(out, move{kind: "count"})
			if s.kind != "bump" {
				out = append(out, move{kind: "write", place: s.to.place(a, b), value: first})
			}
		case "go":
			if s.early {
				inner = append([]move{done}, inner...)
			} else {
				inner = append(inner, done)
			}
			out = append(out, move{kind: "go", start: inner})
		case "bareGo":
			out = append(out, move{kind: "go", start: inner})
		case "wgGo":
			out = append(out, move{kind: "add", place: s.group, n: 1}, move{kind: "go", start: append(inner, done)})
		case "groupGo":
			outer := out
			out = inner
			read(0, s.y)
			out = append(out, move{kind: "unless", place: 1}, move{kind: "fail", n: s.fails}, move{kind: "leave"}, move{kind: "add", place: 2, n: -1})
			out = append(outer, move{kind: "enter"}, move{kind: "add", place: 2, n: 1}, move{kind: "go", start: out})
		case "add":
			out = append(out, move{kind: "add", place: s.group, n: 1})
		case "done":
			out = append(out, done)
		case "wait", "groupWait":
			out = append(out, move{kind: "wait", place: s.group})
			if s.kind == "groupWait" {
				out = append(out, move{kind: "unlessFailed", place: 1}, move{kind: "write", place: s.to.place(a, b), value: first})
			}
		}
	}
	return out
}

// state is where a program has got to.
type state struct {
	vars   [6]int
	counts [3]int
	failed int     // the first error
	limit  int     // how many goroutines w2 may run at once, or 0 for any number
	inside int     // how many it does
	locked [3]bool // whether m0, m1 and the one inside o are
	shared [3]int  // how many have them locked with RLock
	isDone bool    // whether o is
	count  int     // what c holds
	at     []runner
}

// runner is where a goroutine has got to.
type runner struct {
	left []move
	regs [2]int
}

func (s state) key() string {
	var b strings.Builder
	fmt.Fprint(&b, s.vars, s.counts, s.failed, s.inside, s.locked, s.shared, s.isDone, s.count)
	for _, g := range s.at {
		fmt.Fprint(&b, " ", len(g.left), g.regs)
		if len(g.left) > 0 {
			fmt.Fprintf(&b, "%p", &g.left[0])
		}
	}
	return b.String()
}

// outcomes is all that a program can do.
type outcomes struct {
	results map[int]bool
	unsafe  string // why it is, if it is
	seen    map[string]bool
	tooMany bool
}

// follow tries every step that could be next in s.
func (o *outcomes) follow(s state) {
	key := s.key()
	if o.unsafe != "" || o.seen[key] {
		return
	}
	o.seen[key] = true
	if len(o.seen) > 20_000 {
		o.tooMany = true
		return
	}
	if len(s.at[0].left) == 0 {
		v := s.vars
		o.results[v[0]+10*v[1]+100*v[2]+1000*v[3]+10000*v[4]+100000*v[5]+1000000*s.count] = true
		return // the others can change nothing now
	}
	var canGo []int
	for i, g := range s.at {
		if len(g.left) > 0 && s.isAlone(i) { // so it makes no difference when it does that
			next, _ := s.after(i)
			o.follow(next)
			return
		}
		if len(g.left) > 0 && s.canDo(g.left[0]) {
			canGo = append(canGo, i)
		}
	}
	if len(canGo) == 0 {
		o.unsafe = "waits for ever"
		return
	}
	for i, x := range canGo {
		for _, y := range canGo[i+1:] {
			if race(s.at[x].left[0], s.at[y].left[0]) {
				o.unsafe = "race"
				return
			}
		}
	}
	for _, i := range canGo {
		next, ok := s.after(i)
		if !ok {
			o.unsafe = "panics"
			return
		}
		o.follow(next)
	}
}

// canDo reports whether m can happen without waiting for anything.
func (s state) canDo(m move) bool {
	switch m.kind {
	case "wait":
		return s.counts[m.place] == 0
	case "enter":
		return s.limit == 0 || s.inside < s.limit
	case "lock":
		return !s.locked[m.place] && (m.n == 1 || s.shared[m.place] == 0)
	}
	return true
}

// isAlone reports whether nothing that the other goroutines have yet to do has to
// do with the next move of goroutine i.
func (s state) isAlone(i int) bool {
	next := s.at[i].left[0]
	switch next.kind {
	case "set", "unless", "go":
		return true
	case "read", "write":
		for j, g := range s.at {
			if j != i && uses(g.left, next.place) {
				return false
			}
		}
		return true
	}
	return false
}

// uses reports whether any of moves, or of the goroutines that they start, reads
// or writes the variable at place.
func uses(moves []move, place int) bool {
	return slices.ContainsFunc(moves, func(m move) bool {
		return (m.kind == "read" || m.kind == "write") && m.place == place || uses(m.start, place)
	})
}

// race reports whether it is a data race for x and y to come next.
func race(x, y move) bool {
	uses := func(s move) bool { return s.kind == "read" || s.kind == "write" }
	return uses(x) && uses(y) && x.place == y.place && (x.kind == "write" || y.kind == "write")
}

// after returns s once goroutine i has done its next step, or false if that
// panics.
func (s state) after(i int) (state, bool) {
	s.at = slices.Clone(s.at)
	g := &s.at[i]
	did := g.left[0]
	g.left = g.left[1:]
	switch did.kind {
	case "read":
		g.regs[did.n] = s.vars[did.place]
	case "set":
		g.regs[did.n] = did.value(g.regs)
	case "write":
		s.vars[did.place] = did.value(g.regs)
	case "unless":
		if g.regs[0] <= 2 {
			g.left = g.left[did.place:]
		}
	case "fail":
		if s.failed == 0 {
			s.failed = did.n
		}
	case "unlessFailed":
		g.regs[0] = 49 + s.failed
		if s.failed == 0 {
			g.left = g.left[did.place:]
		}
	case "add":
		s.counts[did.place] += did.n
		return s, s.counts[did.place] >= 0
	case "lock":
		if did.n == 1 {
			s.shared[did.place]++
		} else {
			s.locked[did.place] = true
		}
	case "unlock":
		if did.n == 1 {
			s.shared[did.place]--
			return s, s.shared[did.place] >= 0
		}
		wasLocked := s.locked[did.place]
		s.locked[did.place] = false
		return s, wasLocked
	case "unlessDone":
		if s.isDone {
			g.left = g.left[did.place:]
		}
		s.isDone = true // nothing else looks before the mutex is unlocked
	case "count":
		s.count += g.regs[0]
		g.regs[0] = s.count
	case "enter":
		s.inside++
	case "leave":
		s.inside--
	case "go":
		s.at = append(s.at, runner{left: did.start})
	}
	return s, true
}

// compare checks the formulas for p against all that it can do, and returns what
// it found for each pair of inputs.
func (p *threads) compare(t *testing.T) (found []string) {
	t.Helper()
	src := p.source()
	deadline := time.Now().Add(4 * programTime)
	tr, err := symex.Translate(build(t, src).Func("F"), symex.Options{Deadline: deadline})
	require.NoError(t, err, "%s", src)
	f := formulasOf(tr, deadline)
	takesTurns := slices.ContainsFunc(tr.Guesses, func(g symex.Site) bool { return strings.Contains(g.Reason, "which goroutine goes first") })
	for _, a := range []int8{0, 1} {
		for _, b := range []int8{0, 1} {
			did := &outcomes{results: map[int]bool{}, seen: map[string]bool{}}
			main := steps(p.body, a, b)
			for i := range 6 { // the program reads them all to return
				main = append(main, move{kind: "read", place: i})
			}
			did.follow(state{vars: [6]int{1, 2, 3, 4, 5, 6}, limit: p.limit, at: []runner{{left: main}}})
			if did.tooMany {
				found = append(found, "too many orders")
				continue
			}
			if did.unsafe != "" {
				assert.True(t, f.mayGoWrong(t, a, b), "with -programs.seed %d, a = %d and b = %d, the formulas always give a result, but it %s in some order, for\n%s", *programSeed, a, b, did.unsafe, src)
				found = append(found, "unsafe")
				continue
			}
			result := "safe, and told"
			for r := range did.results {
				agrees, tells := f.agree(t, a, b, ran{Result: r})
				assert.True(t, agrees, "with -programs.seed %d, a = %d and b = %d, one order gives %d, which the formulas rule out, for\n%s", *programSeed, a, b, r, src)
				if !tells {
					result = "safe, but not told"
				}
			}
			if takesTurns && result == "safe, and told" {
				found = append(found, "safe, and told where the order matters")
			}
			found = append(found, result)
		}
	}
	return found
}

// mayGoWrong reports whether f lets the program panic, or go past a limit, with a
// and b. In another order, it may still give a result.
func (f *formulas) mayGoWrong(t *testing.T, a, b int8) bool {
	t.Helper()
	inputs := term.True()
	for i, v := range []int8{a, b} {
		p := f.Params[i].Var
		inputs = term.And(inputs, term.Eq(p, term.Const(p.Sort(), uint64(uint8(v)))))
	}
	_, may, err := solve.Check(f.deadline, inputs, term.Or(f.unclear, f.panics))
	require.NoError(t, err)
	return may
}

// TestEveryUseOfAVariableIsNoticed has a goroutine do one thing with a variable
// while other code does another. If symex didn't notice one of the two, it would
// take the order that it follows for the only one.
func TestEveryUseOfAVariableIsNoticed(t *testing.T) {
	t.Parallel()
	uses := []struct{ name, write, read string }{
		{"a variable", `n = x`, `got = n`},
		{"an increment", `n++`, `got = n`},
		{"a field", `s.a = x`, `got = s.a`},
		{"a whole struct", `s = pair{x, x}`, `got = s.b`},
		{"a field of a copy", `s.b = x`, `c := s; got = c.a`},
		{"a pointer", `*p = x`, `got = n`},
		{"an element", `xs[1] = x`, `got = xs[1]`},
		{"an element at an index not known", `xs[x&1] = x`, `got = xs[1]`},
		{"all elements", `clear(xs)`, `for _, v := range xs { got += v }`},
		{"copy", `copy(xs, []int{x})`, `got = xs[0]`},
		{"copy from", `xs[0] = x`, `got = copy(ys, xs)`},
		{"append", `xs = append(xs, x)`, `got = len(xs)`},
		{"append to spare capacity", `_ = append(xs[:1], x)`, `got = xs[1]`},
		{"append from", `xs[0] = x`, `ys = append(ys, xs...)`},
		{"a map", `m[1] = x`, `got = m[1]`},
		{"another key of a map", `m[1] = x`, `got = m[2]`},
		{"delete", `delete(m, 1)`, `got = len(m)`},
		{"clear", `clear(m)`, `for k := range m { got += k }`},
		{"a key and whether it is there", `m[1] = x`, `if _, ok := m[1]; ok { got = 1 }`},
		{"a text", `text += "a"`, `got = len(text)`},
		{"text from bytes", `bytes[0] = 'a'`, `got = len(string(bytes))`},
		{"a function", `f = func() int { return x }`, `got = f()`},
		{"what a function changes", `inc()`, `got = n`},
		{"an interface", `e = x`, `if v, ok := e.(int); ok { got = v }`},
		{"a deferred change", `func() { defer func() { n = x }() }()`, `got = n`},
		{"a result", `n = func() (r int) { defer func() { r = x }(); return 0 }()`, `got = n`},
		{"an array", `a[1] = x`, `for _, v := range a { got += v }`},
		{"a method", `s.set(x)`, `got = s.get()`},
	}
	for _, use := range uses {
		t.Run(use.name, func(t *testing.T) {
			t.Parallel()
			for _, c := range []struct {
				inside, outside string
				waits, clashes  bool
			}{
				{use.write, use.read, false, true},
				{use.read, use.write, false, true},
				{use.write, use.write, false, true},
				{use.read, "_ = n", false, false},
				{use.write, use.read, true, false},
				{use.read, use.write, true, false},
			} {
				early, late := "", "wg.Wait()"
				if c.waits {
					early, late = late, early
				}
				src := `package p

import "sync"

type pair struct{ a, b int }

func (p *pair) set(x int) { p.a = x }
func (p *pair) get() int  { return p.a }

func F(x int) bool {
	var (
		wg    sync.WaitGroup
		n     int
		s     pair
		e     any
		a     [3]int
		p     = &n
		text  = "ab"
		xs    = []int{3, 2, 1}
		ys    = []int{4, 5}
		bytes = []byte("ab")
		m     = map[int]int{1: 2, 3: 4}
		f     = func() int { return 1 }
		inc   = func() { n++ }
	)
	wg.Go(func() {
		got := 0
		` + c.inside + `
		_ = got
	})
	` + early + `
	got := 0
	` + c.outside + `
	` + late + `
	_, _, _, _, _, _, _, _, _, _, _, _ = got, s, e, a, p, text, xs, ys, bytes, m, f, inc
	return true
}
`
				tr, err := symex.Translate(build(t, src).Func("F"), symex.Options{})
				require.NoError(t, err, "%s", src)
				clashes := term.False()
				for _, l := range tr.Limits {
					if strings.Contains(l.Reason, "at the same time") {
						clashes = term.Or(clashes, l.When)
					}
				}
				_, found, err := solve.Check(time.Time{}, clashes)
				require.NoError(t, err)
				assert.Equal(t, c.clashes, found, "whether it can clash, for a goroutine that does\n\t%s\nand code that does\n\t%s\nwaiting first: %t", c.inside, c.outside, c.waits)
			}
		})
	}
}
