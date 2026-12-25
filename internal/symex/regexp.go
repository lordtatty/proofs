package symex

import (
	"fmt"
	"regexp"
	"regexp/syntax"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/lordtatty/proofs/internal/term"
)

// regexpVal is what a regexp.Regexp made by regexp.MustCompile holds. Nothing changes one,
// other than methods that expressionCall gives up on.
type regexpVal struct {
	text string
	from *regexp.Regexp
	prog *syntax.Prog
}

func isExpression(obj *object) bool { _, ok := obj.fixed.(*regexpVal); return ok }

// regexpCall models package regexp, for expressions that are constants.
func (ex *exec) regexpCall(c modelledCall) (value, bool) {
	if method, ok := strings.CutPrefix(c.name, "(*regexp.Regexp)."); ok && !strings.HasSuffix(method, "$bound") { // a method value, whose source calls the method
		return ex.expressionCall(c, method)
	}
	switch c.name {
	case "regexp.MustCompile":
		re, err := ex.compiled(c)
		if err != nil {
			ex.panicSaying(c.n, term.True(), c.pos(), err.Error())
			re = pointerTo(&object{name: "expression", fixed: &regexpVal{from: &regexp.Regexp{}, prog: &syntax.Prog{Inst: []syntax.Inst{{Op: syntax.InstFail}}, NumCap: 2}}}) // which nothing gets to
		}
		return re, true
	case "regexp.Compile":
		re, err := ex.compiled(c)
		if err != nil {
			unsupported(ex.fn, c.pos(), "regexp.Compile with an expression that isn't valid")
		}
		return &compositeVal{parts: []value{re, &interfaceVal{isNil: term.True()}}}, true
	}
	return nil, false
}

// compiled returns the expression that c compiles, which is its first argument.
func (ex *exec) compiled(c modelledCall) (*pointerVal, error) {
	text, ok := ex.fixedText(c.n, c.args[0].(*sliceVal), c.pos())
	if !ok {
		unsupported(ex.fn, c.pos(), c.name+" with an expression that isn't a constant")
	}
	from, err := regexp.Compile(text)
	if err != nil {
		quoted := strconv.Quote(text)
		if strconv.CanBackquote(text) {
			quoted = "`" + text + "`"
		}
		return nil, fmt.Errorf("regexp: Compile(%s): %w", quoted, err) // as MustCompile says it
	}
	parsed, err := syntax.Parse(text, syntax.Perl)
	if err != nil {
		return nil, fmt.Errorf("parse %q: %w", text, err)
	}
	prog, err := syntax.Compile(parsed.Simplify())
	if err != nil {
		return nil, fmt.Errorf("compile %q: %w", text, err)
	}
	return pointerTo(&object{name: "expression", fixed: &regexpVal{text, from, prog}}), nil
}

// expressionCall models a method of a regexp.Regexp made by compiled. It leaves any other
// to its source.
func (ex *exec) expressionCall(c modelledCall, method string) (value, bool) {
	p := c.args[0].(*pointerVal)
	isMade := func(tg target) bool { return isExpression(tg.obj) }
	if !slices.ContainsFunc(p.targets, isMade) {
		return nil, false
	}
	if slices.ContainsFunc(p.targets, func(tg target) bool { return !isMade(tg) }) {
		unsupported(ex.fn, c.pos(), "an expression that may be an input or one that the code makes")
	}
	ex.panicAt(c.n, p.isNil, c.pos(), "nil pointer dereference")
	var conds []*term.Term
	var results []value
	for _, tg := range p.targets {
		path := *c.n
		path.reach = term.And(path.reach, tg.when)
		c := c
		c.n = &path // whose memory is c.n's own, as each only adds to it
		conds = append(conds, tg.when)
		results = append(results, ex.matched(c, tg.obj.fixed.(*regexpVal), method))
	}
	return firstWhere(conds, results), true
}

// matched is the result of method on re, given the rest of c's arguments.
func (ex *exec) matched(c modelledCall, re *regexpVal, method string) value {
	switch method {
	case "String":
		return constantString(ex.fn, re.text, c.pos())
	case "NumSubexp":
		return term.Int(64, int64(re.from.NumSubexp()))
	case "MatchString", "Match":
		return ex.search(c, re).found
	case "ReplaceAllString", "ReplaceAllLiteralString":
		with, ok := ex.fixedText(c.n, c.args[2].(*sliceVal), c.pos())
		if !ok || method == "ReplaceAllString" && strings.Contains(with, "$") {
			unsupported(ex.fn, c.pos(), "the method "+method+" of a regexp.Regexp with a replacement that isn't a constant or has $ in it")
		}
		bytes := ex.elements(c.n, c.args[1].(*sliceVal), byteType, c.pos())
		return newString(ex.search(c, re).replaced(bytes, with))
	case "FindString", "FindStringIndex", "FindStringSubmatch", "FindStringSubmatchIndex":
	default:
		unsupported(ex.fn, c.pos(), "the method "+method+" of a regexp.Regexp")
	}
	s, m := c.args[1].(*sliceVal), ex.search(c, re)
	ends := m.path(re.from.NumSubexp())
	if !strings.Contains(method, "Submatch") {
		ends = ends[:2]
	}
	text := func(group int) *sliceVal {
		start, end := ends[2*group], ends[2*group+1]
		isSet := term.Not(term.Slt(start, term.Int(64, 0)))
		size := term.Ite(isSet, term.Sub(end, start), term.Int(64, 0))
		off := term.Ite(isSet, term.Add(s.off, start), s.off)
		return &sliceVal{array: s.array, off: off, len: size, cap: size, capIsMin: term.False()}
	}
	list := &compositeVal{}
	switch method {
	case "FindString":
		return text(0)
	case "FindStringSubmatch":
		for group := range len(ends) / 2 {
			list.parts = append(list.parts, text(group))
		}
	default:
		for _, end := range ends {
			list.parts = append(list.parts, end)
		}
	}
	array := &object{name: "match"}
	c.n.mem[array] = list
	size := term.Ite(m.found, term.Int(64, int64(len(list.parts))), term.Int(64, 0))
	mayHaveRoom := term.False()
	if method == "FindStringSubmatchIndex" {
		mayHaveRoom = m.found
	}
	return &sliceVal{array: nilWhen(term.Not(m.found), array), off: term.Int(64, 0), len: size, cap: size, capIsMin: mayHaveRoom}
}

// Package regexp looks for the match that starts first, and of those the one that a
// search which tries the earlier way first at every choice comes to first. search
// works out from the end of the text, for each place in it and in the expression,
// whether a match can be finished from there. That is enough to know which way the
// search goes at each choice, which path then follows from the start.

// search is a text and an expression that is looked for in it. The index of a place in
// the text is that of the next byte.
type search struct {
	prog  *syntax.Prog
	width []*term.Term // of the character at each index
	exist []*term.Term // whether there is one
	rune  []*term.Term

	contexts []syntax.EmptyOp // those that prog tells apart
	in       [][]*term.Term   // by index and then context, whether that is what is around it
	ways     map[onward][]step
	entries  []uint32 // where in prog a search may go on after reading a character, or start

	reads  []map[uint32]*term.Term // by index, whether reading a character with that instruction can lead to a match
	enters []map[uint32]*term.Term // likewise, for going on from one of entries

	starts []*term.Term // whether the match starts at each index
	found  *term.Term
}

// onward is a place in a program to go on from, and what is around the place in the text.
type onward struct {
	from    uint32
	context syntax.EmptyOp
}

// step is an instruction that reads a character or ends the match, and the captures
// passed on the way there.
type step struct {
	to       uint32
	captures []uint32
}

// search looks for re in the first argument after c's receiver.
func (ex *exec) search(c modelledCall, re *regexpVal) *search {
	text := c.args[1].(*sliceVal)
	bytes := ex.elements(c.n, text, byteType, c.pos())
	ex.reachesInto(c.n, text, term.True(), text.len, c.pos())
	m := &search{prog: re.prog, ways: map[onward][]step{}, found: term.False()}
	for i := range bytes {
		exists, r, width := ex.runeAt(c.n, text, term.Int(64, int64(i)), c.pos())
		m.exist, m.rune, m.width = append(m.exist, exists), append(m.rune, r), append(m.width, width)
	}
	m.around(bytes)
	m.entries = []uint32{uint32(re.prog.Start)}
	for i := range re.prog.Inst {
		if readsRune(&re.prog.Inst[i]) && !slices.Contains(m.entries, re.prog.Inst[i].Out) {
			m.entries = append(m.entries, re.prog.Inst[i].Out)
		}
	}
	m.backwards(ex.t.giveUpIfLate)

	begins := make([]*term.Term, len(bytes)+5) // whether a character does at each index, or the end
	for i := range begins {
		begins[i] = term.False()
	}
	begins[0] = term.True()
	for i := range len(bytes) + 1 {
		starts := all(begins[i], m.enters[i][m.entries[0]], term.Not(m.found))
		m.starts = append(m.starts, starts)
		m.found = term.Or(m.found, starts)
		if i == len(bytes) {
			break
		}
		for w := 1; w <= utf8.UTFMax; w++ {
			begins[i+w] = term.Or(begins[i+w], all(begins[i], m.exist[i], m.isWide(i, w)))
		}
	}
	return m
}

func readsRune(in *syntax.Inst) bool {
	switch in.Op {
	case syntax.InstRune, syntax.InstRune1, syntax.InstRuneAny, syntax.InstRuneAnyNotNL:
		return true
	}
	return false
}

// isWide reports whether the character at i takes w bytes.
func (m *search) isWide(i, w int) *term.Term { return term.Eq(m.width[i], term.Int(64, int64(w))) }

// around works out what is around each index, as far as the expression asks.
func (m *search) around(bytes []value) {
	var asked syntax.EmptyOp
	for _, in := range m.prog.Inst {
		if in.Op == syntax.InstEmptyWidth {
			asked |= syntax.EmptyOp(in.Arg)
		}
	}
	at := func(i int) (exists, isLine, isWord *term.Term) { // about byte i
		if i < 0 || i >= len(bytes) {
			return term.False(), term.False(), term.False()
		}
		b, is := bytes[i].(*term.Term), term.False()
		for _, r := range []string{"az", "AZ", "09", "__"} {
			is = term.Or(is, term.And(term.Uge(b, term.Int(8, int64(r[0]))), term.Ule(b, term.Int(8, int64(r[1])))))
		}
		exists = m.exist[i]
		return exists, term.And(exists, term.Eq(b, term.Int(8, '\n'))), term.And(exists, is)
	}
	for i := range len(bytes) + 1 {
		_, lineBefore, wordBefore := at(i - 1)
		exists, lineAfter, wordAfter := at(i)
		isBoundary := term.Not(term.Eq(wordBefore, wordAfter))
		isFirst, isLast := term.False(), term.Not(exists)
		if i == 0 {
			isFirst = term.True()
		}
		holds := map[syntax.EmptyOp]*term.Term{
			syntax.EmptyBeginText: isFirst, syntax.EmptyBeginLine: term.Or(isFirst, lineBefore),
			syntax.EmptyEndText: isLast, syntax.EmptyEndLine: term.Or(isLast, lineAfter),
			syntax.EmptyWordBoundary: isBoundary, syntax.EmptyNoWordBoundary: term.Not(isBoundary),
		}
		var in []*term.Term
		m.contexts = nil
		for context := range asked + 1 {
			if context&^asked != 0 {
				continue
			}
			is := term.True()
			for op := syntax.EmptyBeginLine; op <= syntax.EmptyNoWordBoundary; op <<= 1 {
				if asked&op != 0 && context&op != 0 {
					is = term.And(is, holds[op])
				} else if asked&op != 0 {
					is = term.And(is, term.Not(holds[op]))
				}
			}
			m.contexts, in = append(m.contexts, context), append(in, is)
		}
		m.in = append(m.in, in)
	}
}

// steps returns what a search that goes on from w comes to without reading, in the order
// that it tries them.
func (m *search) steps(w onward) []step {
	if steps, ok := m.ways[w]; ok {
		return steps
	}
	var steps []step
	seen := map[uint32]bool{}
	var follow func(pc uint32, captures []uint32)
	follow = func(pc uint32, captures []uint32) {
		if seen[pc] {
			return
		}
		seen[pc] = true
		switch in := &m.prog.Inst[pc]; in.Op {
		case syntax.InstAlt, syntax.InstAltMatch:
			follow(in.Out, captures)
			follow(in.Arg, captures)
		case syntax.InstEmptyWidth:
			if syntax.EmptyOp(in.Arg)&^w.context == 0 {
				follow(in.Out, captures)
			}
		case syntax.InstCapture:
			follow(in.Out, append(slices.Clone(captures), in.Arg))
		case syntax.InstNop:
			follow(in.Out, captures)
		case syntax.InstFail:
		default:
			steps = append(steps, step{pc, captures})
		}
	}
	follow(w.from, nil)
	m.ways[w] = steps
	return steps
}

// backwards works out reads and enters, from the end of the text.
func (m *search) backwards(giveUpIfLate func()) {
	last := len(m.exist)
	m.reads, m.enters = make([]map[uint32]*term.Term, last+1), make([]map[uint32]*term.Term, last+1)
	for i := last; i >= 0; i-- {
		giveUpIfLate()
		reads := map[uint32]*term.Term{}
		for pc := range m.prog.Inst {
			in := &m.prog.Inst[pc]
			switch {
			case in.Op == syntax.InstMatch:
				reads[uint32(pc)] = term.True()
			case readsRune(in):
				leads := term.False()
				for w := 1; w <= utf8.UTFMax && i+w <= last; w++ {
					leads = term.Or(leads, term.And(m.isWide(i, w), m.enters[i+w][in.Out]))
				}
				reads[uint32(pc)] = leads
				if i < last {
					reads[uint32(pc)] = all(m.exist[i], leads, isIn(m.rune[i], in))
				}
			}
		}
		m.reads[i], m.enters[i] = reads, map[uint32]*term.Term{}
		for _, from := range m.entries {
			can := term.False()
			for j, context := range m.contexts {
				some := term.False()
				for _, s := range m.steps(onward{from, context}) {
					some = term.Or(some, reads[s.to])
				}
				can = term.Or(can, term.And(m.in[i][j], some))
			}
			m.enters[i][from] = can
		}
	}
}

// eachStep calls visit with each step that the search may take from the entry from at
// index i, and when it takes it, given when it gets there.
func (m *search) eachStep(i int, from uint32, arrives *term.Term, visit func(s step, taken *term.Term)) {
	for j, context := range m.contexts {
		is := term.And(arrives, m.in[i][j])
		for _, s := range m.steps(onward{from, context}) {
			if taken := term.And(is, m.reads[i][s.to]); !taken.IsFalse() {
				visit(s, taken)
			}
			is = term.And(is, term.Not(m.reads[i][s.to]))
		}
	}
}

// places is when a search gets to each entry, by index.
type places []map[uint32]*term.Term

func (m *search) nowhere() places {
	at := make(places, len(m.exist)+1+utf8.UTFMax)
	for i := range at {
		at[i] = map[uint32]*term.Term{}
		for _, from := range m.entries {
			at[i][from] = term.False()
		}
	}
	return at
}

// read notes in at that the search reads the character at i with s, where taken holds. It
// reports false if s ends the match instead.
func (m *search) read(at places, i int, s step, taken *term.Term) bool {
	in := &m.prog.Inst[s.to]
	if in.Op == syntax.InstMatch {
		return false
	}
	for w := 1; w <= utf8.UTFMax; w++ {
		at[i+w][in.Out] = term.Or(at[i+w][in.Out], term.And(taken, m.isWide(i, w)))
	}
	return true
}

// path returns where the match and each of its groups start and end, or -1 for those that
// it has no part in. One that is never tried, as in (a){0}, isn't in m.prog at all.
func (m *search) path(groups int) []*term.Term {
	ends := make([]*term.Term, 2+2*groups)
	for i := range ends {
		ends[i] = term.Int(64, -1)
	}
	at := m.nowhere()
	for i := range m.enters {
		here := term.Int(64, int64(i))
		ends[0] = term.Ite(m.starts[i], here, ends[0])
		at[i][m.entries[0]] = term.Or(at[i][m.entries[0]], m.starts[i])
		for _, from := range m.entries {
			m.eachStep(i, from, at[i][from], func(s step, taken *term.Term) {
				for _, c := range s.captures {
					ends[c] = term.Ite(taken, here, ends[c])
				}
				if !m.read(at, i, s, taken) {
					ends[1] = term.Ite(taken, here, ends[1])
				}
			})
		}
	}
	return ends
}

// replaced returns bytes, which m searches, with each match replaced by with. As in
// package regexp, an empty match right after another match doesn't count.
func (m *search) replaced(bytes []value, with string) (text []value, size *term.Term) {
	at := m.nowhere()
	looks := make([]*term.Term, len(at)) // by index, whether it looks for the next match from there
	keeps := make([]*term.Term, len(at)) // whether the byte there is no part of a match
	for i := range at {
		looks[i], keeps[i] = term.False(), term.False()
	}
	looks[0] = term.True()
	var instead []value
	for _, b := range []byte(with) {
		instead = append(instead, term.Int(8, int64(b)))
	}
	text = make([]value, len(bytes)+len(with)*(len(bytes)+1))
	for i := range text {
		text[i] = term.Int(8, 0)
	}
	size = term.Int(64, 0)
	for i := range len(bytes) + 1 {
		ends := term.False()
		for _, from := range m.entries {
			m.eachStep(i, from, at[i][from], func(s step, taken *term.Term) {
				if !m.read(at, i, s, taken) {
					ends = term.Or(ends, taken)
				}
			})
		}
		looks[i] = term.Or(looks[i], ends)
		isEmpty := term.False()
		m.eachStep(i, m.entries[0], looks[i], func(s step, taken *term.Term) {
			if !m.read(at, i, s, taken) {
				isEmpty = term.Or(isEmpty, taken)
			}
		})
		replaces := term.Or(ends, isEmpty)
		most := i + len(with)*i
		writeAt(text, instead, size, replaces, 0, most)
		size = term.Ite(replaces, term.Add(size, term.Int(64, int64(len(with)))), size)
		if i == len(bytes) {
			break
		}
		passes := all(looks[i], m.exist[i], term.Or(isEmpty, term.Not(m.enters[i][m.entries[0]])))
		for w := 1; w <= utf8.UTFMax; w++ {
			isWide := term.And(passes, m.isWide(i, w))
			looks[i+w] = term.Or(looks[i+w], isWide)
			for k := range w {
				keeps[i+k] = term.Or(keeps[i+k], isWide)
			}
		}
		writeAt(text, bytes[i:i+1], size, keeps[i], 0, most+len(with))
		size = term.Ite(keeps[i], term.Add(size, term.Int(64, 1)), size)
	}
	return text, size
}

// isIn reports whether in, which reads a character, accepts r.
func isIn(r *term.Term, in *syntax.Inst) *term.Term {
	is := func(char rune) *term.Term { return term.Eq(r, term.Int(32, int64(char))) }
	switch {
	case in.Op == syntax.InstRuneAny:
		return term.True()
	case in.Op == syntax.InstRuneAnyNotNL:
		return term.Not(is('\n'))
	case len(in.Rune) == 1:
		result := is(in.Rune[0])
		if syntax.Flags(in.Arg)&syntax.FoldCase != 0 {
			for other := unicode.SimpleFold(in.Rune[0]); other != in.Rune[0]; other = unicode.SimpleFold(other) {
				result = term.Or(result, is(other))
			}
		}
		return result
	}
	result := term.False()
	for i := 0; i+1 < len(in.Rune); i += 2 {
		result = term.Or(result, term.And(term.Uge(r, term.Int(32, int64(in.Rune[i]))), term.Ule(r, term.Int(32, int64(in.Rune[i+1])))))
	}
	return result
}
