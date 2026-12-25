package claims_test

import (
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
)

// program is a random test, with a call to prove.ForAll and a claim in it, that
// the number the property works out is never some other one.
type program struct {
	id  int
	src string // with marks for what depends on how it is run
}

// The marks in the source of a program.
const (
	markForAll  = "@forall("
	markOptions = "@options("
	markGiven   = "@given("
	markCheck   = "@check("
)

// outsideTypes are those of the variables that a test declares before its property.
var outsideTypes = []string{"int", "int", "[]int", "[]int", "string", "map", "item", "*int", "func", "error", "time", "bool", "[]string"}

// inputTypes are those that a property takes.
var inputTypes = []string{"int", "int", "int8", "uint8", "bool", "string", "[]int", "map", "*int", "*int", "item", "tree", "*chain", "*holder", "*holder", "time", "error", "float64", "[]string", "[]item", "parcel", "parcel", "*parcel"}

// localTypes are those of the variables that a property declares.
var localTypes = []string{"int", "int", "[]int", "[]int", "string", "item", "map", "*int", "tree", "*chain", "*holder", "parcel", "*parcel", "buffer", "buffer", "[]byte", "[]byte"}

// changes are statements that change a variable without making it any bigger, as a
// property that is run often would then use up all memory.
var changes = []string{"{=int}++", "{=[]int}[0] = {int}", "*{=*int} = {int}", `{=map}["a"] = {int}`, "{=item}.ID = {int}", "{=row}.limit = {int}"}

func newProgram(seed uint64, id int) program {
	w := &writer{Rand: rand.New(rand.NewPCG(seed, uint64(id))), uses: map[string]bool{"int": true, "bool": true, "do": true}, bans: map[string]bool{}}
	isPlain := w.IntN(3) == 0
	from := themes
	if isPlain {
		from = outsideThemes
	}
	for range 1 + w.IntN(5)/4 {
		for _, typ := range from[w.IntN(len(from))] {
			w.uses[typ] = true
		}
	}
	p := program{id: id}
	outside := scope{"base": {"(&base)"}}
	for range w.IntN(4) {
		w.declareOutside(outside)
	}
	if w.uses["rows"] {
		w.table(outside)
	}
	for range w.IntN(3) {
		w.between(outside)
	}
	if isPlain && w.IntN(3) > 0 {
		w.overtaken(outside)
	}
	inside := outside.copy()
	ends := w.loops(inside)
	switch {
	case isPlain:
		w.plainProperty(inside)
	case w.IntN(10) == 0:
		w.sharingProperty()
	default:
		w.property(inside)
	}
	w.line("%s", ends)
	if w.IntN(3) == 0 {
		w.between(outside)
	}
	w.line("}")
	p.src = "(t *testing.T) {\n" + w.lines.String()
	return p
}

// declareOutside writes a variable for the test, worked out from constants or
// from those before it.
func (w *writer) declareOutside(outside scope) {
	switch choice := w.IntN(8); {
	case choice == 0 && w.uses["array"]:
		w.declare("o", "array", outside, fmt.Sprintf("[2]int{%s, %s}", w.expression("int", outside, 0), w.expression("int", outside, 0)))
	case choice <= 2 && w.uses["pointers"]:
		w.declare("o", "pointers", outside, fmt.Sprintf("[]*int{%s, %s}", w.pointer(outside), w.pointer(outside)))
	case choice >= 5 && w.uses["counter"]:
		name := w.name("next")
		w.line("%s := counter(%d)\n_ = %s", name, w.IntN(3), name)
		outside["counter"] = append(outside["counter"], name)
		if w.IntN(2) == 0 {
			w.line("%s()", name)
		}
	default:
		typ := w.oneOf(w.about(outsideTypes))
		w.declare("o", typ, outside, w.expression(typ, outside, 1))
	}
}

// pointer returns a value of type *int, most often a new variable of its own.
func (w *writer) pointer(outside scope) string {
	if w.IntN(3) == 0 {
		return w.expression("*int", outside, 0)
	}
	return fmt.Sprintf("new(%d)", w.IntN(9))
}

// table writes a table of rows.
func (w *writer) table(outside scope) {
	var rows []string
	names := []string{"small", "big one", "a", "a", "", "x/y"}
	for range 1 + w.IntN(3) {
		fields := []string{fmt.Sprintf("name: %q", w.oneOf(names)), "limit: " + w.element("int", outside), "pick: " + w.expression("func", outside, 0)}
		for _, field := range []struct{ name, typ string }{{"text", "string"}, {"sizes", "[]int"}, {"at", "*int"}, {"labels", "map"}} {
			if w.IntN(2) == 0 {
				fields = append(fields, field.name+": "+w.expression(field.typ, outside, 1))
			}
		}
		rows = append(rows, "{"+strings.Join(fields, ", ")+"},")
	}
	w.declare("o", "rows", outside, "[]row{\n"+strings.Join(rows, "\n")+"\n}")
	outside["row"] = append(outside["row"], outside["rows"][len(outside["rows"])-1]+"[0]")
}

// between writes a statement that reads or changes the test's variables.
func (w *writer) between(outside scope) {
	forms := []string{
		"{=int} = {int}", "{=int}++", "{=[]int}[0] = {int}", "{=[]int} = append({=[]int}, {int})", "{=rows}[0].limit = {int}", "{=rows}[0], {=rows}[1] = {=rows}[1], {=rows}[0]",
		"{=map}[{string}] = {int}", "*{=*int} = {int}", "{=item}.ID = {int}", "*{=pointers}[0] = {int}", "{=pointers}[1] = {=pointers}[0]", "{=array}[1] = {int}",
		"{=counter}()", "{=rows}[0].sizes = {[]int}", "for i := range {=rows} {\n{=rows}[i].limit += i\n}", "slices.Reverse({=rows})", "{=string} += {string}", "{=func} = {func}",
	}
	if w.IntN(2) == 0 {
		typ := w.oneOf(w.about([]string{"int", "row", "row", "*int", "*int", "[]int", "string", "item"}))
		if typ == "row" {
			if rows := outside["rows"]; len(rows) > 0 {
				w.declare("o", "row", outside, w.oneOf(rows)+"[0]")
			}
			return
		}
		w.declare("o", typ, outside, w.expression(typ, outside, 1))
		return
	}
	for range 10 {
		if text, ok := w.filled(w.oneForm(forms), outside, 0); ok {
			w.line("%s", text)
			return
		}
	}
}

// overtaken writes variables that read from a list, twice in one place, and perhaps
// before and after it changes.
func (w *writer) overtaken(outside scope) {
	list := w.oneOf(w.about([]string{"rows", "pointers", "pointers", "array"}))
	typ, elem := list, map[string]string{"rows": "row", "pointers": "*int", "array": "int", "int": "int"}[list]
	if list == "int" {
		typ = "[]int"
	}
	if len(outside[typ]) == 0 {
		if elem == "row" {
			return
		}
		value := func() string { return w.expression(elem, outside, 0) }
		if elem == "*int" {
			value = func() string { return w.pointer(outside) }
		}
		fresh := fmt.Sprintf("%s{%s, %s}", goType(typ), value(), value())
		w.declare("o", typ, outside, fresh)
	}
	name := w.oneOf(outside[typ])
	before := w.declare("o", elem, outside, name+"[0]")
	switch w.IntN(4) {
	case 0, 1:
		if elem == "row" {
			w.line("%s[0].limit = %s", name, w.expression("int", outside, 0))
			break
		}
		w.line("%s[0] = %s", name, w.expression(elem, outside, 0))
	case 2:
		if elem == "*int" {
			w.line("if %s != nil {\n*%[1]s = %s\n}", before, w.expression("int", outside, 0))
		}
	}
	w.declare("o", elem, outside, fmt.Sprintf("%s[%d]", name, w.IntN(4)/3))
}

// loops writes what goes around the property: a loop over a table, perhaps with a
// subtest for each row. It returns what ends it.
func (w *writer) loops(outside scope) string {
	if w.IntN(4) == 0 && (w.uses["pointers"] || w.uses["counter"] || w.uses["array"]) {
		return w.listLoops(outside)
	}
	tables := outside["rows"]
	if len(tables) == 0 {
		if w.IntN(4) == 0 {
			name := w.name("i")
			w.line("for %s := range 2 {\n_ = %s", name, name)
			return "}"
		}
		if values := outside["[]int"]; len(values) > 0 && w.IntN(2) == 0 {
			name := w.name("x")
			w.line("for _, %s := range %s {\n_ = %s", name, w.oneOf(values), name)
			outside["int"] = append(outside["int"], name)
			return "}"
		}
		return ""
	}
	name, rows := w.name("tt"), w.oneOf(tables)
	switch w.IntN(6) {
	case 0:
		return ""
	case 1:
		i := w.name("i")
		w.line("for %s := range %s {\n%s := %s[%s]\n_ = %s", i, rows, name, rows, i, name)
	default:
		w.line("for _, %s := range %s {\n_ = %s", name, rows, name)
	}
	outside["row"] = append(outside["row"], name, name, name)
	ends := "}"
	if w.IntN(3) > 0 {
		if w.IntN(5) == 0 {
			w.line("t.Run(\"all\", func(t *testing.T) {")
			ends = "})\n" + ends
		}
		called := w.oneOf([]string{".name", ".name", ".name", ".text"})
		w.line("t.Run(%s%s, func(t *testing.T) {", name, called)
		ends = "})\n" + ends
	}
	return ends
}

// listLoops writes one loop inside another, each over a list written there or
// one that they share.
func (w *writer) listLoops(outside scope) string {
	typ, elem := "[]int", "int"
	if w.uses["pointers"] {
		typ, elem = "pointers", "*int"
	}
	ends := ""
	outer := outside.copy()
	for range 1 + w.IntN(2) {
		list := w.name("x")
		from := fmt.Sprintf("%s{%s, %s}", goType(typ), w.element(elem, outer), w.element(elem, outer))
		if len(outer[typ]) > 0 && w.IntN(3) > 0 {
			from = w.oneOf(outer[typ])
		}
		w.line("for _, %s := range %s {\n_ = %[1]s", list, from)
		outside[elem] = append(outside[elem], list, list)
		ends += "}"
	}
	return ends
}

// element returns a value for a list in the test, which may come from a closure that
// gives another each time.
func (w *writer) element(typ string, outside scope) string {
	if counters := outside["counter"]; typ == "int" && len(counters) > 0 && w.IntN(3) > 0 {
		return w.oneOf(counters) + "()"
	}
	return w.expression(typ, outside, 0)
}

// plainProperty writes the call to prove.ForAll with a property that only reads
// variables from outside it, those made last.
func (w *writer) plainProperty(outside scope) {
	w.line("%sfunc(in int) {\nlast := in & 1", markForAll)
	reads := map[string]string{"int": "%s", "row": "%s.limit", "[]int": "sum(%s)", "string": "ofText(%s)", "map": "total(%s)", "array": "%s[0]", "*int": "follow(%s)"}
	for _, typ := range []string{"int", "row", "[]int", "string", "map", "array", "*int"} {
		vars := outside[typ]
		for _, name := range vars[max(0, len(vars)-1-w.IntN(2)):] {
			w.line("last = last*10 + "+reads[typ], name)
		}
	}
	if vars := outside["*int"]; len(vars) > 1 {
		w.line("last = last*10 + flag(%s == %s)", vars[len(vars)-1], vars[w.IntN(len(vars)-1)])
	}
	w.line("%slast)\n}%s", markCheck, w.options())
}

// sharingWays are ways to change what an input leads to, to read it, and to compare
// a pointer with one into it, by the input's type.
var sharingWays = []struct{ typ, change, read, isInside string }{
	{"*int", "if %[1]s != nil {\n*%[1]s = %[2]d\n}", "follow(%s)", "%[2]s == %[1]s"},
	{"[]int", "if len(%[1]s) > 0 {\n%[1]s[0] = %[2]d\n}", "sum(%s)", "len(%[1]s) > 0 && %[2]s == &%[1]s[len(%[1]s)-1]"},
	{"[]int", "for i := range %[1]s {\n%[1]s[i] = %[2]d\n}", "sum(%s[:min(1, len(%[1]s))])", "len(%[1]s) > 0 && %[2]s == &%[1]s[0]"},
	{"[]int", "_ = append(%[1]s[:min(1, len(%[1]s))], %[2]d)", "sum(%s)", "len(%[1]s) > 1 && %[2]s == &%[1]s[1]"},
	{"*holder", "if %[1]s != nil {\n%[1]s.N = %[2]d\n}", "held(%s)", "%[1]s != nil && %[2]s == &%[1]s.N"},
	{"*holder", "put(%s, %d, 4)", "held(%s)", "%[1]s != nil && %[2]s == %[1]s.P"},
	{"[]holder", "for i := range %[1]s {\n%[1]s[i].N = %[2]d\n}", "heldFirst(%s)", "len(%[1]s) > 0 && %[2]s == &%[1]s[0].N"},
	{"*[2]int", "if %[1]s != nil {\n%[1]s[1] = %[2]d\n}", "ofPair(%s)", "%[1]s != nil && %[2]s == &%[1]s[1]"},
	{"*box", "if %[1]s != nil {\n%[1]s.Held.N, %[1]s.Pair[1] = %[2]d, 5\n}", "boxed(%s)", "%[1]s != nil && %[2]s == &%[1]s.Count"},
	{"*box", "if %[1]s != nil {\n%[1]s.Pair = [2]int{%[2]d, 6}\n}", "boxed(%s)", "%[1]s != nil && %[2]s == &%[1]s.Pair[0]"},
	{"*chain", "if %[1]s != nil {\n%[1]s.Cost = %[2]d\n}", "costs(%s)", "%[1]s != nil && %[2]s == &%[1]s.Cost"},
}

// sharingProperty writes the call to prove.ForAll with a property of two inputs that
// may lead to the same place. It may change what each leads to, or package-level
// variables, and then reads some of them, to see whether they are as before, or
// compares the two.
func (w *writer) sharingProperty() {
	one, other := sharingWays[w.IntN(len(sharingWays))], sharingWays[w.IntN(len(sharingWays))]
	if w.IntN(3) == 0 {
		one = sharingWays[0]
	}
	w.line("%sfunc(one %s, other %s) {", markForAll, one.typ, other.typ)
	changes := []string{fmt.Sprintf(one.change, "one", w.IntN(3)), fmt.Sprintf(other.change, "other", w.IntN(3))}
	reads := []string{fmt.Sprintf(one.read, "one"), fmt.Sprintf(other.read, "other"), "fixed", "packaged[1]"}
	if one.typ == "*int" {
		reads = append(reads, "flag("+fmt.Sprintf(other.isInside, "other", "one")+")", "flag(one == &base)")
	}
	last := w.oneOf(reads)
	if w.IntN(2) == 0 {
		w.line("before := %s", last)
		last = "flag(before == " + last + ")"
	}
	w.Shuffle(len(changes), func(i, j int) { changes[i], changes[j] = changes[j], changes[i] })
	for _, change := range changes[:w.IntN(3)] {
		w.line("%s", change)
	}
	if w.IntN(3) == 0 {
		last += "*10 + " + w.oneOf(reads)
	}
	w.line("%s%s)\n}%s", markCheck, last, w.options())
}

// property writes the call to prove.ForAll.
func (w *writer) property(outside scope) {
	own := scope{}
	var params []string
	for range w.IntN(3) {
		typ, name := w.oneOf(w.about(inputTypes)), w.name("in")
		own[typ] = append(own[typ], name)
		params = append(params, name+" "+goType(typ))
	}
	w.line("%sfunc(%s) {", markForAll, strings.Join(params, ", "))
	all := func() scope { // what may be read
		both := outside.copy()
		delete(both, "counter")
		for typ, names := range own {
			both[typ] = append(both[typ], slices.Repeat(names, 2)...)
		}
		return both
	}
	if w.IntN(3) == 0 {
		w.line("%s%s)", markGiven, w.expression("bool", all(), 1))
	}
	for range 1 + w.IntN(3) {
		typ := w.oneOf(w.about(localTypes))
		w.declare("v", typ, own, w.expression(typ, all(), 1))
	}
	for range w.IntN(4) {
		if w.IntN(12) == 0 { // prove should notice if this changes the test's own variables
			if text, ok := w.filled(w.oneOf(changes), all(), 1); ok {
				w.line("%s", text)
				continue
			}
		}
		w.line("%s", w.action(own, 1))
	}
	if w.IntN(4) == 0 {
		w.line("if %s {\nearly := %s\n%searly)\nreturn\n}", w.expression("bool", all(), 1), w.expression("int", all(), 1), markCheck)
	}
	reads := []string{w.expression("int", all(), 2)}
	for range w.IntN(3) {
		reads = append(reads, fmt.Sprintf("%d*%s", 2+w.IntN(9), w.expression("int", all(), 1)))
	}
	w.line("last := %s\n%slast)", strings.Join(reads, " + "), markCheck)
	w.line("}%s", w.options())
}

func (w *writer) options() string {
	length := ""
	if w.IntN(5) > 0 {
		length = fmt.Sprintf(", prove.MaxLength(%d)", 2+w.IntN(2))
	}
	if w.IntN(4) == 0 {
		length += ", prove.MaxTextLength(3)"
	}
	return markOptions + length + ")"
}

// toRun returns the program as a test that runs its property on small inputs.
func (p program) toRun() string {
	return p.written(fmt.Sprintf("TestClaim%d", p.id), func(line string) string {
		if before, _, found := strings.Cut(line, markOptions); found {
			return before + ")"
		}
		return strings.NewReplacer(markForAll, fmt.Sprintf("probe(t, %d, ", p.id), markGiven, "given(", markCheck, "check(").Replace(line)
	})
}

// toProve returns the program as a test that proves its property never works out
// the number never.
func (p program) toProve(name string, never int) string {
	return p.written(name, func(line string) string {
		if numbers, found := strings.CutPrefix(line, markCheck); found {
			return fmt.Sprintf("prove.Check(%s != %d)", strings.TrimSuffix(numbers, ")"), never)
		}
		return strings.NewReplacer(markForAll, "prove.ForAll(t, ", markGiven, "prove.Given(", markOptions, ", prove.Timeout(proofTime)").Replace(line)
	})
}

// written returns the program as a test called name, with each line changed by
// change. The test survives a panic outside the property.
func (p program) written(name string, change func(string) string) string {
	var src strings.Builder
	fmt.Fprintf(&src, "func %s(t *testing.T) {\n\tdefer func() { _ = recover() }()\n\tfollow%s(t)\n}\n\nfunc follow%[1]s", name, name)
	for line := range strings.Lines(p.src) {
		src.WriteString(change(strings.TrimSuffix(line, "\n")) + "\n")
	}
	return src.String()
}
