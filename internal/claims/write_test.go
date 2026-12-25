package claims_test

import (
	"fmt"
	"math/rand/v2"
	"regexp"
	"slices"
	"strings"
)

// forms are ways to write a value of each type. A type in braces stands for any
// value of that type, and one after = for a variable of it. Those with an error
// or a function that isn't simple stay out of loops of their own.
var forms = map[string][]string{
	"int": {
		"0", "1", "2", "3", "7", "-1", "99",
		"({int} + {int})", "({int} - {int})", "{int} * 3", "({int} & 7)", "({=int} ^ {int})",
		"len({[]int})", "len({string})", "len({map})", "append({[]int}, 1)[0]", "{=[]int}[0]", "{[]int}[{int}&1]",
		"sum({[]int})", "total({map})", "ofText({string})", "follow({*int})", "flag({bool})", "half({float64})",
		"{map}[{string}]", "int({int8})", "int({uint8})", "int(int8({=int}))", "int(uint8({=int}))",
		"{item}.ID", "len({item}.Name)", "{func}({int})", "double({int})", "minus({int})",
		"or({bool}, {int}, {int})", "min({int}, {int})", "max({int}, {int})",
		"sizeOf({tree})", "costs({*chain})", "ofText(textOf({error}))",
		"slices.Index({[]int}, {int})", "strings.Index({string}, {string})", "strings.Count({string}, \"a\")",
		"int({time}.Sub({time}) / time.Hour)", "{time}.Compare({time})", "len({[]item})", "len({[]string})",
		"cap({[]int}[:0:0])", "{=row}.limit", "len({=row}.text)", "{=row}.pick({int})", "len({=rows})", "{=rows}[0].limit", "{=rows}[1].limit", "follow({=row}.at)",
		"{int} % 5", "{int} / 3", "{int} / {=int}", "({=int} << ({int} & 3))", "({=int} >> ({int} & 3))", "({=int} &^ {int})", "int({int8} * 3)", "int({uint8} >> 1)", "int({int8} >> 1)", "int({uint8}) << ({uint8} & 7)",
		"sum(stable({[]int}))", "order({[]item})", "len([]rune({string}))", "len(fmt.Sprintf(\"%5d|%-4d|%03d\", {int8}, {int8}, {int8}))", "len(fmt.Sprint({int8}, {string}, {int8}))",
		"flag({bool})", "flag({bool})*2 + flag({bool})", "recovered(func() { {do} })", "called(func() { {do} })", "int({float64})", "half({float64} * {float64})", "follow({=pointers}[0])", "follow({=pointers}[1])",
		"held({*holder})", "held({*holder})", "{=buffer}.Len()", "ofText({=buffer}.String())", "ofText(string({[]byte}))", "strings.IndexRune({string}, rune({uint8}))", "bytes.IndexByte({[]byte}, {uint8})",
		"strings.Compare({string}, {string})", "[2]int(append({[]int}, {int}, {int}))[1]", "sum(append([]int(nil), {[]int}...))", "len(packaged)", "packaged[1]", "fixed", "packagedM[{string}]", "weigh(&{=parcel})", "weigh({*parcel})", "weigh(&{=parcel})", "{parcel}.ID", "use(&{=parcel}, {int})", "use({*parcel}, {int})", "numberIn({=parcel}.Any)", "numberIn({=parcel}.ID)", "{=parcel}.Addr.BitLen()", "{=array}[1]", "{=array}[{int}&1]",
	},
	"bool": {
		"true", "{int} < {int}", "{int} == {int}", "{int} >= {int}", "{int} <= {int}", "{=int} != {int}",
		"{string} == {string}", "{string} < {string}", "{string} >= {string}", "{string} != \"\"", "!({bool})", "({bool}) && ({bool})", "({bool}) || ({bool})",
		"reflect.DeepEqual({[]int}, {[]int})", "reflect.DeepEqual({item}, {item})", "reflect.DeepEqual({map}, {map})", "reflect.DeepEqual({tree}, {tree})",
		"reflect.DeepEqual({*chain}, {*chain})", "reflect.DeepEqual({[]string}, {[]string})", "reflect.DeepEqual({*int}, {*int})",
		"slices.Equal({[]int}, {[]int})", "slices.Contains({[]int}, {int})", "slices.Contains({[]string}, {string})",
		"strings.EqualFold({string}, {string})", "append([]int(nil), {[]int}...) == nil", "strings.HasPrefix({string}, {string})", "strings.HasSuffix({string}, {string})", "strings.Contains({string}, {string})",
		"{*int} == {*int}", "{=*int} == {=*int}", "{=*int} == {=*int}", "{*int} == nil", "{*chain} == {*chain}", "{[]int} == nil", "{map} == nil", "{error} == nil", "errors.Is({error}, errKnown)", "{error} == errKnown",
		"{time}.Before({time})", "{time}.Equal({time})", "{time}.IsZero()", "{time} == {time}", "{float64} < {float64}", "{float64} == {float64}",
		"{=parcel}.Any == nil", "{=parcel}.Fn == nil", "{parcel}.Any == any({int})", "{=parcel}.Any == {=parcel}.Any", "{=parcel}.Says == nil", "{=parcel}.Addr == {=parcel}.Addr", "{=parcel}.Addr == homeAddr", "{=parcel}.Loc == time.UTC", "{=parcel}.Loc == home", "{=parcel}.Loc == nil", "{=parcel}.Loc == {=parcel}.Loc", "{=parcel}.Room == nil", "reflect.DeepEqual({=parcel}, {=parcel})", "{=*parcel} == {=*parcel}",
		"{=row}.over({int})", "{=row}.name == {string}", "{=pointers}[0] == {=pointers}[1]", "{=row}.at == {*int}", "{=row}.at == {=row}.at", "{*int} == {=base}", "{*holder} == {*holder}", "{int8} < {int8}", "{uint8} <= {uint8}", "{int8} == {int8}", "{time}.After({time})", "{=rows}[0].at == {=row}.at",
	},
	"string": {
		`""`, `"a"`, `"b"`, `"ab"`, `"A "`, `"7"`,
		"({string} + {string})", "strings.ToLower({string})", "strings.ToUpper({string})", "strings.TrimSpace({string})", "strings.TrimPrefix({string}, {string})",
		`fmt.Sprintf("%d", {int8})`, `fmt.Sprintf("%3d", {uint8})`, `fmt.Sprintf("%-3s|", {string})`, `fmt.Sprintf("%T", {*holder})`, `fmt.Sprintf("%T", {item})`, "string(rune({uint8}))", `fmt.Sprintf("%v-%s", {bool}, {string})`, "{item}.Name", "textOf({error})", "string([]byte({string}))",
		`strings.Join({[]string}, ",")`, `strings.Repeat({string}, 2)`, "{=row}.text", "{=row}.name", "or({bool}, {string}, {string})", "{[]string}[0]",
	},
	"[]int": {
		"[]int(nil)", "[]int{}", "[]int{{int}}", "[]int{{int}, {int}}", "[]int{{int}, {int}, {int}}",
		"append({[]int}, {int})", "append({[]int}[:1], {int})", "append({[]int}, {[]int}...)", "{[]int}[1:]", "{[]int}[:1]", "slices.Clone({[]int})",
		"sorted({[]int})", "{item}.Sizes", "{=row}.sizes", "slices.Insert({[]int}, 0, {int})", "make([]int, 2)", "{=array}[:]",
	},
	"map": {
		"map[string]int(nil)", "map[string]int{}", "map[string]int{{string}: {int}}", `map[string]int{"a": {int}, "b": {int}}`, "{=row}.labels",
	},
	"[]string": {"[]string(nil)", "[]string{{string}}", "[]string{{string}, {string}}", "append({[]string}, {string})", `strings.Split({string}, "a")`, "strings.Fields({string})"},
	"*int":     {"(*int)(nil)", "new({int})", "&{=int}", "{=row}.at", "{=pointers}[0]", "{=pointers}[1]", "&{=array}[1]", "&{=[]int}[0]"},
	"item":     {"(item{})", "(item{ID: {int}})", "(item{{int}, {string}, {[]int}})"},
	"[]item":   {"[]item(nil)", "[]item{{item}}", "[]item{{item}, {item}}", "append({[]item}, {item})"},
	"tree":     {"(tree{})", "(tree{Size: {int}})", "(tree{{int}, []tree{{tree}, {tree}}})", "grown({tree}, {int})"},
	"*chain":   {"(*chain)(nil)", "(&chain{Cost: {int}})", "(&chain{{int}, {*chain}})"},
	"*holder":  {"(*holder)(nil)", "(&holder{N: {int}})", "(&holder{{int}, {*int}})"},
	"parcel":   {"(parcel{})", "(parcel{ID: {int}})", "(parcel{ID: {int}, Any: {int}, Fn: {func}, Loc: home})", "(parcel{ID: {int}, Next: {*parcel}, Says: time.Duration({int})})", "readdressed({parcel}, {int})", "or({bool}, {parcel}, {parcel})"},
	"*parcel":  {"(*parcel)(nil)", "(&parcel{ID: {int}})", "&{=parcel}", "{=parcel}.Next"},
	"error":    {"error(nil)", "errKnown", "errors.New({string})", `fmt.Errorf("wrapped: %w", {error})`},
	"time":     {"noon", "(time.Time{})", "{time}.Add(time.Hour)", "{time}.Add(time.Duration({int8}) * time.Second)", "{time}.UTC()", "time.Now()"},
	"int8":     {"int8({=int})", "{int8} + {int8}"},
	"uint8":    {"uint8({=int})", "{uint8} - {uint8}"},
	"float64":  {"or(true, 0.5, 0)", "float64({=int8})", "{=float64} / 3", "{=float64} + 1", "float64({=int}&15)"},
	"[]byte":   {"[]byte(nil)", "[]byte({string})", "[]byte{1, 2, 3}", "append({[]byte}, {uint8})", "{[]byte}[:1]", "{=buffer}.Bytes()", "{=buffer}.Bytes()", `fmt.Appendf({[]byte}, "%d", {int8})`, "strconv.AppendInt({[]byte}, int64({int8}), 10)"},
	"buffer":   {"(&bytes.Buffer{})", "bytes.NewBuffer({[]byte})", "bytes.NewBufferString({string})"},
	"func":     {"double", "minus", "func(n int) int { return n + {int} }", "{=row}.pick", "or({bool}, double, minus)"},
}

// themes are the types that a program uses, as well as int and bool. A program about a few
// things finds more than one that uses a little of everything.
var themes = [][]string{
	{"rows", "row", "*int", "pointers", "counter", "string"},
	{"rows", "row", "func", "string", "[]int", "counter"},
	{"rows", "row", "map", "string"},
	{"*int", "pointers", "array", "[]int"},
	{"[]int", "array", "item"},
	{"[]int", "func"},
	{"item", "[]item", "string", "[]int"},
	{"string", "[]string", "error"},
	{"string", "int8", "uint8"},
	{"string"},
	{"map", "string"},
	{"tree"},
	{"tree", "[]int"},
	{"*chain", "*int"},
	{"*holder", "*int", "[]int", "base"},
	{"time", "int8"},
	{"parcel", "*parcel", "func"},
	{"parcel", "*parcel"},
	{"float64", "int8"},
	{"int8", "uint8"},
	{"[]int", "*int", "map", "item", "string"},
	{"buffer", "[]byte", "string", "int8", "uint8"},
	{"buffer", "[]byte", "uint8"},
}

// outsideThemes are those of programs about what is outside their property.
var outsideThemes = [][]string{
	{"rows", "row", "counter"},
	{"rows", "row", "*int", "pointers", "string"},
	{"counter", "[]int"},
	{"*int", "pointers"},
	{"array", "[]int", "*int"},
	{"rows", "row", "map", "string", "[]int"},
}

// actions are statements for the inside of a property, which change only its own
// variables. The first of the types in braces after = is what must be there. None
// can make a tree that leads back to itself, as sizeOf would never end.
var actions = []string{
	"{=int} = {int}", "{=int} += {int}", "{=int} -= {int}", "{=int}, {=int} = {int}, {int}",
	"{=[]int}[0] = {int}", "{=[]int}[1]++", "{=[]int} = {[]int}", "{=[]int} = append({=[]int}, {int})", "copy({=[]int}, {[]int})", "slices.Reverse({=[]int})", "slices.Sort({=[]int})",
	"{=parcel}.Fn = {func}", "{=parcel}.Any = {int}", "{=parcel}.Any = {=parcel}.Any", "{=parcel} = {parcel}", "{=parcel}.ID = {int}", "{=parcel}.Big, {=parcel}.Addr = {=parcel}.Big, homeAddr", "if {=*parcel} != nil {\n*{=*parcel} = {parcel}\n}",
	"{=item}.ID = {int}", "{=item}.Sizes = {[]int}", "{=item}.Sizes[0] = {int}", "{=item}.Name = {string}",
	"{=string} = {string}", "{=string} += {string}", "{=map}[{string}] = {int}", "delete({=map}, {string})", "clear({=map})",
	"*{=*int} = {int}", "{=*int} = {*int}", "put({=*holder}, {int}, {int})", "put({=*holder}, {int}, {int})", "if {=*chain} != nil {\n{=*chain}.Cost = {int}\n}", "{=tree}.Below = append(slices.Clone({=tree}.Below), {tree})", "{=tree}.Below[0].Size = {int}",
	"for i, x := range {[]int} {\n{=int} += x * (i + 1)\n}", "for k, v := range {map} {\n{=int} += len(k) + v\n}", "for i := range {=[]int} {\n{=[]int}[i] += {int}\n}",
	"for _, r := range {string} {\n{=int} += int(r)\n}", "for _, x := range {[]item} {\n{=int} += x.ID\n}", "for i := range 3 {\nif i == {int} {\nbreak\n}\n{=int} += i\n}",
	"if {bool} {\n{do}\n} else {\n{do}\n}", "if {bool} {\n{do}\n}", "switch {int} {\ncase 0:\n{do}\ncase 1, 2:\n{do}\ndefault:\n{do}\n}", "func() {\n{do}\n}()",
	"if n, err := withLimit({int}, {int}); err == nil {\n{=int} += n\n} else {\n{=string} = err.Error()\n}",
	"if n, ok := {map}[{string}]; ok {\n{=int} = n\n}", "for _, r := range {=rows} {\n{=int} += r.limit\n}",
	"{=buffer}.WriteByte({uint8})", "{=buffer}.WriteString({string})", "{=buffer}.WriteRune(rune({uint8}) * 5)", "{=buffer}.Write({[]byte})", "{=buffer}.Reset()", "{=buffer}.Grow({int} & 3)",
	"if {=buffer}.Len() > 1 {\n{=buffer}.Truncate(1)\n}", "if c, err := {=buffer}.ReadByte(); err == nil {\n{=int} += int(c)\n}", "{=int} += len({=buffer}.Next({int} & 1))", `fmt.Fprintf({=buffer}, "%d%s", {int8}, {string})`,
	"{=[]byte}[0] = {uint8}", "{=[]byte} = {[]byte}", "{=[]byte} = append({=[]byte}, {uint8})",
	"sort.Slice({=[]int}, func(i, j int) bool { return {=[]int}[i] > {=[]int}[j] })",
}

// goTypes are how Go spells the types that aren't called what they are here.
var goTypes = map[string]string{"map": "map[string]int", "time": "time.Time", "func": "func(int) int", "array": "[2]int", "rows": "[]row", "pointers": "[]*int", "buffer": "*bytes.Buffer"}

func goType(typ string) string {
	if spelt, ok := goTypes[typ]; ok {
		return spelt
	}
	return typ
}

// scope is the variables that code can use, by type.
type scope map[string][]string

func (s scope) copy() scope {
	c := scope{}
	for typ, names := range s {
		c[typ] = slices.Clip(slices.Clone(names))
	}
	return c
}

// writer writes random code.
type writer struct {
	*rand.Rand
	lines strings.Builder
	made  int // how many variables so far

	uses map[string]bool // the types it may use
	bans map[string]bool // the forms that it doesn't use, to use more of the others
}

// typesIn finds the types that a form needs.
var typesIn = regexp.MustCompile(`{=?([][*a-z0-9]+)}`)

// oneForm returns one of forms that w may use, or "" if there is none. Those that
// need more than an int or a bool are likelier.
func (w *writer) oneForm(forms []string) string {
	var may []string
	for _, form := range forms {
		types := typesIn.FindAllStringSubmatch(form, -1)
		if slices.ContainsFunc(types, func(m []string) bool { return !w.uses[m[1]] }) || w.isBanned(form) {
			continue
		}
		may = append(may, form)
		if slices.ContainsFunc(types, func(m []string) bool { return m[1] != "int" && m[1] != "bool" && m[1] != "do" }) {
			may = append(may, form, form)
		}
	}
	if len(may) == 0 {
		return ""
	}
	return w.oneOf(may)
}

func (w *writer) isBanned(form string) bool {
	banned, known := w.bans[form]
	if !known {
		banned = w.IntN(3) == 0
		w.bans[form] = banned
	}
	return banned
}

// about returns those of types that w may use, or just int if there are none.
func (w *writer) about(types []string) []string {
	var may []string
	for _, typ := range types {
		if w.uses[typ] {
			may = append(may, typ)
		}
	}
	return append(may, "int")
}

func (w *writer) line(format string, args ...any) { fmt.Fprintf(&w.lines, format+"\n", args...) }

func (w *writer) oneOf(from []string) string { return from[w.IntN(len(from))] }

func (w *writer) name(prefix string) string {
	w.made++
	return fmt.Sprintf("%s%d", prefix, w.made)
}

// expression returns a value of type typ, with others at most deep inside it.
func (w *writer) expression(typ string, in scope, deep int) string {
	if vars := in[typ]; len(vars) > 0 && (deep <= 0 || w.IntN(3) == 0) {
		return w.oneOf(vars)
	}
	if deep < -1 {
		return w.simplest(typ)
	}
	for range 20 {
		form := w.oneForm(forms[typ])
		if form == "" {
			break
		}
		if deep <= 0 && strings.Contains(form, "{"+typ+"}") {
			continue
		}
		if text, ok := w.filled(form, in, deep-1); ok {
			return text
		}
	}
	return w.simplest(typ)
}

// simplest returns a value of type typ that needs no variables.
func (w *writer) simplest(typ string) string {
	switch typ {
	case "int8", "uint8", "float64":
		return goType(typ) + "(1)"
	case "bool":
		return "true"
	}
	return forms[typ][0]
}

// filled returns form with each type in braces replaced by a value of it. It
// returns false if form needs a variable that isn't there.
func (w *writer) filled(form string, in scope, deep int) (string, bool) {
	var text strings.Builder
	for i := 0; i < len(form); i++ {
		end := strings.IndexByte(form[i:], '}')
		if form[i] != '{' || end < 0 {
			text.WriteByte(form[i])
			continue
		}
		typ := form[i+1 : i+end]
		name, needsVar := strings.CutPrefix(typ, "=")
		_, known := forms[typ]
		switch {
		case needsVar && len(in[name]) == 0:
			return "", false
		case needsVar:
			text.WriteString(w.oneOf(in[name]))
		case typ == "do" && deep <= 0:
			return "", false
		case typ == "do":
			text.WriteString(w.action(in, deep))
		case known:
			text.WriteString(w.expression(typ, in, deep))
		default: // a brace of Go's own
			text.WriteByte(form[i])
			continue
		}
		i += end
	}
	return text.String(), true
}

// action returns a statement that changes one of the variables in own.
func (w *writer) action(own scope, deep int) string {
	for range 20 {
		form := w.oneForm(actions)
		if form == "" || deep <= 0 && strings.Contains(form, "{do}") {
			continue
		}
		if text, ok := w.filled(form, own, deep-1); ok {
			return text
		}
	}
	return "_ = 0"
}

// declare writes a new variable of type typ, and adds it to in.
func (w *writer) declare(prefix, typ string, in scope, value string) string {
	name := w.name(prefix)
	w.line("var %s %s = %s", name, goType(typ), value)
	w.line("_ = %s", name)
	in[typ] = append(in[typ], name)
	return name
}
