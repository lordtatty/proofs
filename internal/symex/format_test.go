package symex_test

import (
	"errors"
	"flag"
	"fmt"
	"math"
	"math/rand/v2"
	"reflect"
	"strconv"
	"strings"
	"testing"
	"time"
	"unicode/utf8"

	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// formatCase is a format, the Go types of its arguments, and the arguments
// to try it with. A format of "Sprint" or "Sprintln" is a call to that
// function instead of fmt.Sprintf.
type formatCase struct {
	format string
	types  []string
	args   [][]any
}

// printed is what Go writes for c with args.
func (c formatCase) printed(args []any) string {
	switch c.format {
	case "Sprint":
		return fmt.Sprint(args...)
	case "Sprintln":
		return fmt.Sprintln(args...)
	}
	return fmt.Sprintf(c.format, args...)
}

// call is c as Go source, with args as its arguments.
func (c formatCase) call(args string) string {
	if c.format == "Sprint" || c.format == "Sprintln" {
		return fmt.Sprintf("fmt.%s(%s)", c.format, args)
	}
	return fmt.Sprintf("fmt.Sprintf(%q, %s)", c.format, args)
}

// one is a formatCase for a format with one argument.
func one(format, typ string, values ...any) formatCase {
	c := formatCase{format: format, types: []string{typ}}
	for _, v := range values {
		c.args = append(c.args, []any{v})
	}
	return c
}

// ints8 is three copies of each of vs, as int8s.
func ints8(vs ...int8) [][]any {
	var args [][]any
	for _, v := range vs {
		args = append(args, repeated(v, 3))
	}
	return args
}

// aroundPowersOfTen is each power of ten that fits in an int, one less, and
// the power below zero.
func aroundPowersOfTen() []any {
	var vs []any
	for p := 1; p <= 1e18; p *= 10 {
		vs = append(vs, p-1, p, -p)
	}
	return vs
}

// repeated is n copies of v.
func repeated(v any, n int) []any {
	vs := make([]any, n)
	for i := range vs {
		vs[i] = v
	}
	return vs
}

func TestSprintfWritesWhatGoWrites(t *testing.T) {
	t.Parallel()
	for _, c := range []formatCase{
		one("%d", "int8", int8(0), int8(7), int8(-1), int8(10), int8(-100), int8(127), int8(-128)),
		one("%d", "uint8", uint8(0), uint8(9), uint8(99), uint8(100), uint8(255)),
		one("%d", "int", 0, 1, -1, 1234567, -9223372036854775808, 9223372036854775807),
		one("%d", "int", aroundPowersOfTen()...),
		one("%d", "uint64", uint64(0), uint64(18446744073709551615), uint64(9999999999999999999), uint64(10000000000000000000), uint64(10000000000000000001)),
		{"%d|%d|%d|%d", []string{"int16", "int32", "uint16", "uint32"}, [][]any{
			{int16(-32768), int32(-2147483648), uint16(0), uint32(0)},
			{int16(32767), int32(2147483647), uint16(65535), uint32(4294967295)},
		}},
		one("<%s>", "string", "", "a", "ğ"),
		{"%v|%t", []string{"bool", "bool"}, [][]any{{true, false}, {false, true}}},
		{"%d|%s|%t", []string{"string", "int8", "uint8"}, [][]any{{"hi", int8(-5), uint8(1)}}},
		{"%d %s|100%%|%", []string{"int8"}, [][]any{{int8(3)}}},
		{"%s", []string{"string", "nil", "int8", "bool"}, [][]any{{"a", nil, int8(2), true}}},
		{"%v|%d|%s", []string{"nil", "nil", "nil"}, [][]any{{nil, nil, nil}}},
		{"%5d|%-5d|%05d", []string{"int8", "int8", "int8"}, ints8(-3, 7, 127, -128)},
		{"%+d|% d|%+v", []string{"int8", "int8", "int8"}, ints8(-3, 7, 127, -128)},
		{"%-05d|%+05d|%2d", []string{"int8", "int8", "int8"}, ints8(-3, 7, 127, -128)},
		{"%3s|%-3s|%03s", []string{"string", "string", "string"}, [][]any{repeated("", 3), repeated("ğ", 3), repeated("abcd", 3), repeated("\x80", 3)}},
		{"%+s|%0-3s", []string{"string", "string"}, [][]any{repeated("", 2), repeated("ğ", 2)}},
		{"%6v|%-6t|%07v|%6d", []string{"nil", "bool", "bool", "string"}, [][]any{{nil, true, false, "hi"}}},
		{"%d|%s|%v", []string{"celsius", "celsius", "label"}, [][]any{{celsius(-4), celsius(9), label("x")}}},
		{"%d|%w|%t", []string{"month", "month", "byte"}, [][]any{{month(3), month(4), byte('a')}}},
		{"%s|%é", []string{"rune", "int8"}, [][]any{{'a', int8(1)}}},
		{"Sprint", []string{"int8", "int8", "string", "label", "bool", "nil", "string"}, [][]any{{int8(1), int8(-2), "a", label("b"), true, nil, "c"}}},
		{"Sprintln", []string{"int8", "string", "bool"}, [][]any{{int8(1), "a", false}}},
		{"%T|%T|%-9T|%T|%T", []string{"int8", "label", "nil", "month", "float64"}, [][]any{{int8(1), label("a"), nil, month(1), 1.5}}},
		{"%x|%X|%+05x", []string{"int8", "int8", "int8"}, ints8(0, 10, -1, -128, 127)},
		{"%x|%X|%5x", []string{"uint64", "int", "int"}, [][]any{{uint64(18446744073709551615), -9223372036854775808, 4096}}},
		{"%x|%X|%-7x", []string{"string", "string", "string"}, [][]any{repeated("", 3), repeated("a\xff", 3)}},
		one("%q", "string", "", "a\"", "ğ\xff"),
		one("%-5q", "string", "", "ğ", "\n"),
		one("%.2f", "float64", 0.0, math.Copysign(0, -1), -0.004, 0.005, 0.125, 0.375, 1.005, 2.675, -9.996, 99.995, 1e15+0.5, float64(1<<62), 1e-300, math.Inf(1), math.Inf(-1), math.NaN()),
		one("%.0f", "float64", 0.5, 1.5, 2.5, -0.5, 9.5, 99.5),
		one("%f", "float32", float32(0.1), float32(16777216), float32(-1.0/3), float32(math.Inf(-1))),
		one("%8.2f", "float64", -1.25, math.Inf(1)),
		one("%-8.1f", "float64", 3.0, math.NaN()),
		one("%08.3f", "float64", -1.25, math.Inf(1), math.NaN()),
		one("%+.1f", "float32", float32(3), float32(math.NaN())),
		one("% .1F", "float32", float32(3), float32(-3), float32(math.Inf(1)), float32(math.Inf(-1)), float32(math.NaN())),
		one("%+09.f", "float32", float32(3), float32(math.Inf(1))),
	} {
		t.Run(c.format, func(t *testing.T) {
			t.Parallel()
			tr := formatTranslation(t, c)
			for _, args := range c.args {
				t.Run(fmt.Sprintf("%#v", args), func(t *testing.T) {
					t.Parallel()
					// The named types here are p's in the translation.
					want := strings.ReplaceAll(c.printed(args), "symex_test.", "p.")
					got, only, err := written(time.Now().Add(60*time.Second), tr, args)
					require.NoError(t, err)
					require.Equal(t, want, got)
					require.True(t, only, "it could also write something else")
				})
			}
		})
	}
}

// celsius, label and month are named types to format, the last with a String
// method. namedTypes declares them in Go.
type (
	celsius int8
	label   string
	month   int8
)

func (m month) String() string { return "month" }

const namedTypes = `type (
	celsius int8
	label   string
	month   int8
)

func (m month) String() string { return "month" }
`

// writers starts a package that may use fmt or strconv.
const writers = `package p

import (
	"fmt"
	"strconv"
)

var _, _ = fmt.Sprint, strconv.Itoa

`

// formatTranslation translates F(x0, x1, ..., w), which is whether c with x0,
// x1, ... writes w.
func formatTranslation(t *testing.T, c formatCase) *symex.Translation {
	t.Helper()
	tr, err := symex.Translate(build(t, formatSource(c)).Func("F"), symex.Options{MaxLength: formatLength(c)})
	require.NoError(t, err)
	return tr
}

// formatSource is Go source for F(x0, x1, ..., w), which is whether c with
// x0, x1, ... writes w. An argument of type "nil" is nil, and not a
// parameter.
func formatSource(c formatCase) string {
	var params, args []string
	for i, typ := range c.types {
		if typ == "nil" {
			args = append(args, "nil")
			continue
		}
		params = append(params, fmt.Sprintf("x%d %s", i, typ))
		args = append(args, fmt.Sprintf("x%d", i))
	}
	params = append(params, "w string")
	return fmt.Sprintf("package p\n\nimport \"fmt\"\n\n%s\nfunc F(%s) bool { return %s == w }\n", namedTypes,
		strings.Join(params, ", "), c.call(strings.Join(args, ", ")))
}

// formatLength is how long strings must be to hold what Go writes for c, and
// a byte more.
func formatLength(c formatCase) int {
	longest := 0
	for _, args := range c.args {
		longest = max(longest, len(c.printed(args)))
	}
	return longest + 1
}

// written returns the string w that makes tr, a translation of F(x0, x1, ...,
// w), true for these args, and whether it is the only one. A nil arg is not
// a parameter. The error is solve.ErrOutOfTime, or that there is no such w.
func written(deadline time.Time, tr *symex.Translation, args []any) (text string, only bool, err error) {
	given, params := tr.Assumptions, tr.Params
	for _, v := range args {
		if v != nil {
			given = term.And(given, inputIs(params[0], v))
			params = params[1:]
		}
	}
	w := params[0]
	noPanic := term.Not(anyOf(tr.Panics))
	model, found, err := solve.Simplest(deadline, nil, given, noPanic, tr.Result)
	if err != nil {
		return "", false, err
	}
	if !found {
		return "", false, fmt.Errorf("nothing is written for %#v", args)
	}
	length := model[w.Len.Name()]
	var got []byte
	for i := range length {
		got = append(got, byte(model[w.Parts[i].Var.Name()]))
	}
	other := term.Not(inputIs(w, string(got)))
	_, found, err = solve.Simplest(deadline, nil, given, noPanic, tr.Result, other)
	return string(got), !found, err
}

// inputIs is true when in is v.
func inputIs(in symex.Input, v any) *term.Term {
	if l, ok := v.(label); ok {
		v = string(l)
	}
	if s, ok := v.(string); ok {
		is := term.Eq(in.Len, term.Int(64, int64(len(s))))
		for i := range len(s) {
			is = term.And(is, term.Eq(in.Parts[i].Var, term.Int(8, int64(s[i]))))
		}
		return is
	}
	switch f := v.(type) {
	case float32:
		return term.Eq(in.Var, term.Const(in.Var.Sort(), uint64(math.Float32bits(f))))
	case float64:
		return term.Eq(in.Var, term.Const(in.Var.Sort(), math.Float64bits(f)))
	}
	return term.Eq(in.Var, term.Const(in.Var.Sort(), bitsOf(v)))
}

// bitsOf is the integer or bool v as a uint64, as Go converts it.
func bitsOf(v any) uint64 {
	r := reflect.ValueOf(v)
	switch {
	case r.CanInt():
		return uint64(r.Int())
	case r.CanUint():
		return r.Uint()
	case r.Kind() == reflect.Bool && r.Bool():
		return 1
	case r.Kind() == reflect.Bool:
		return 0
	}
	panic(fmt.Sprintf("no bits for %T", v))
}

// anyOf is true when any of the sites happens.
func anyOf(sites []symex.Site) *term.Term {
	happens := term.False()
	for _, s := range sites {
		happens = term.Or(happens, s.When)
	}
	return happens
}

func TestSprintfThatSymexCantWriteIsUnsupportedSayingWhy(t *testing.T) {
	for _, c := range []struct{ call, why string }{
		{`fmt.Sprintf("%v", 1.5)`, "fmt.Sprintf with %v for float64"},
		{`fmt.Sprintf("%.1e", 1.5)`, "fmt.Sprintf with a precision and %e for float64"},
		{`fmt.Sprintf("%d", 1.5)`, "fmt.Sprintf with %v for float64"}, // it writes %!d(float64=1.5)
		{`fmt.Sprintf("%.16f", 1.5)`, "fmt.Sprintf with a precision of more than 15"},
		{`strconv.FormatFloat(1.5, 'g', 2, 64)`, "strconv.FormatFloat with the format 'g'"},
		{`strconv.FormatFloat(1.5, 'f', -1, 64)`, "strconv.FormatFloat with as many digits as are needed"},
		{`strconv.FormatFloat(1.5, 'f', 2, 16)`, "strconv.FormatFloat with a size of 16"},
		{`strconv.FormatFloat(1.5, 'f', len(s), 64)`, "strconv.FormatFloat with a format, precision or size that isn't a constant"},
		{`fmt.Sprintf("%v", struct{}{})`, "fmt.Sprintf of struct{}"},
		{`fmt.Sprintf("%d", &x)`, "fmt.Sprintf of *int8"},
		{`fmt.Sprintf("%+q", "a")`, "fmt.Sprintf with %+q"},
		{`fmt.Sprintf("%c", x)`, "fmt.Sprintf with %c for int8"},
		{`fmt.Sprintf("%v", month(1))`, "fmt.Sprintf of p.month, which has a String method"},
		{`fmt.Sprintf("%.2d", x)`, "fmt.Sprintf with a precision and %d for int8"},
		{`fmt.Sprintf("%.2s", s)`, "fmt.Sprintf with a precision and %s for string"},
		{`fmt.Sprintf("%.2T", s)`, "fmt.Sprintf with a precision and %T for string"},
		{`fmt.Sprintf("%*d", 2, x)`, "fmt.Sprintf with a width or precision taken from an argument"},
		{`fmt.Sprintf("%[1]d", x)`, "fmt.Sprintf with an argument index"},
		{`fmt.Sprintf("%#x", x)`, "fmt.Sprintf with the # flag"},
		{`fmt.Sprintf("% x", "a")`, "fmt.Sprintf with % x for a string"},
		{`fmt.Sprintf("%65d", x)`, "fmt.Sprintf with a width of more than 64"},
		{`fmt.Sprintf(s, x)`, "fmt.Sprintf with a format that isn't a constant"},
		{`fmt.Sprintf("%d", []any{x, x}[len(s):]...)`, "fmt.Sprintf with arguments from a slice whose length can vary"},
	} {
		t.Run(c.call, func(t *testing.T) {
			src := fmt.Sprintf("%s%s\nfunc F(x int8, s string) bool { return %s == \"\" }\n", writers, namedTypes, c.call)
			_, err := symex.Translate(build(t, src).Func("F"), symex.Options{})
			var unsupported *symex.UnsupportedError
			require.ErrorAs(t, err, &unsupported)
			require.Equal(t, c.why, unsupported.What)
		})
	}
}

// formatTime is how long to spend on each format that is fuzzed. Go 1.26 stops
// a fuzz test that spends over ten seconds on one input, without saying why,
// and checking the solver's answer takes some time after this. Formats with
// long numbers and several verbs can need more.
const formatTime = 4 * time.Second

// isFuzzing reports whether inputs are being made up, and not only those that
// are saved or given as seeds.
func isFuzzing() bool { return flag.Lookup("test.fuzz").Value.String() != "" }

// FuzzSprintfWritesWhatGoWrites makes a format and its arguments out of
// program, and checks that what the translation writes for them is what Go
// writes, and the only thing it can write.
func FuzzSprintfWritesWhatGoWrites(f *testing.F) {
	f.Add([]byte{0, 1, 2, 3, 4, 5, 6, 7}, uint64(5), "ab")
	f.Add([]byte{9, 200, 31, 7, 99, 14, 3, 250, 18}, uint64(1)<<63, "ğ\x80")
	seeds := rand.New(rand.NewPCG(3, 4))
	for range 10 {
		program := make([]byte, 16)
		for i := range program {
			program[i] = byte(seeds.Uint32())
		}
		f.Add(program, seeds.Uint64(), string(program[:seeds.IntN(4)]))
	}
	limit := 60 * time.Second
	if isFuzzing() {
		limit = formatTime
	}
	f.Fuzz(func(t *testing.T, program []byte, number uint64, text string) {
		if len(text) > 3 {
			text = text[:3]
		}
		if strings.ContainsFunc(text, func(r rune) bool { return r >= 0x370 && r != utf8.RuneError }) {
			t.Skip("whether it can be printed isn't worked out")
		}
		c := formatOf(program, number, text)
		tr, err := symex.Translate(build(t, formatSource(c)).Func("F"), symex.Options{MaxLength: formatLength(c)})
		var unsupported *symex.UnsupportedError
		if errors.As(err, &unsupported) {
			t.Skip(unsupported.What)
		}
		require.NoError(t, err)
		want := strings.ReplaceAll(c.printed(c.args[0]), "symex_test.", "p.")
		got, only, err := written(time.Now().Add(limit), tr, c.args[0])
		if errors.Is(err, solve.ErrOutOfTime) && isFuzzing() {
			t.Skip("too slow to check")
		}
		require.NoError(t, err, "%q with %#v", c.format, c.args[0])
		require.Equal(t, want, got, "%q with %#v", c.format, c.args[0])
		require.True(t, only, "%q with %#v could also write something else", c.format, c.args[0])
	})
}

// formatOf makes a format, with one set of arguments, out of program, using
// number and text for their values.
func formatOf(program []byte, number uint64, text string) formatCase {
	next := func() byte {
		if len(program) == 0 {
			return 0
		}
		b := program[0]
		program = program[1:]
		return b
	}
	float := float64(int32(number)) / float64(number>>32%2000+1) // of a size that people write out
	values := []struct {
		typ string
		v   any
	}{
		{"int8", int8(number)}, {"uint8", uint8(number)}, {"int16", int16(number)}, {"int", int(number)},
		{"uint64", number}, {"string", text}, {"bool", number%2 == 1}, {"celsius", celsius(number)},
		{"label", label(text)}, {"nil", nil}, {"float64", float}, {"float32", float32(float)},
	}
	c := formatCase{args: [][]any{nil}}
	var format strings.Builder
	for range 1 + next()%3 {
		format.WriteString([]string{"", "<", " x="}[next()%3])
		format.WriteByte('%')
		for _, flag := range "-+ 0" {
			if next()%4 == 0 {
				format.WriteRune(flag)
			}
		}
		if width := next() % 16; width < 12 {
			format.WriteString(strconv.Itoa(int(width)))
		}
		v := values[int(next())%len(values)]
		if strings.HasPrefix(v.typ, "float") {
			fmt.Fprintf(&format, ".%df", next()%6)
		} else {
			format.WriteRune([]rune("vdsxXtTéq%")[next()%10])
		}
		c.types = append(c.types, v.typ)
		c.args[0] = append(c.args[0], v.v)
	}
	if next()%4 == 0 { // one argument too many, or too few
		c.types, c.args[0] = c.types[:len(c.types)-1], c.args[0][:len(c.args[0])-1]
	}
	c.format = format.String()
	return c
}

// shareCase is a call that writes x0, an integer, over a power of ten.
type shareCase struct {
	call string
	typ  string
	xs   []any
	want func(x any) string
}

func TestIntegersOverPowersOfTenAreWrittenAsGoWritesThem(t *testing.T) {
	t.Parallel()
	const edge = 1 << 52 // up to here, dividing first makes no difference to the text
	for _, c := range []shareCase{
		{`fmt.Sprintf("%.2f", float64(x0)/100)`, "int64", []any{int64(0), int64(-5), int64(edge - 1), int64(-edge), int64(edge*8 + 9), int64(math.MinInt64)},
			func(x any) string { return fmt.Sprintf("%.2f", float64(x.(int64))/100) }},
		{`fmt.Sprintf("%+09.3f", float64(x0)/100)`, "int16", []any{int16(0), int16(5), int16(-32768)},
			func(x any) string { return fmt.Sprintf("%+09.3f", float64(x.(int16))/100) }},
		{`fmt.Sprintf("%.1f", float64(x0)/100)`, "uint8", []any{uint8(5), uint8(15), uint8(25), uint8(95), uint8(250)},
			func(x any) string { return fmt.Sprintf("%.1f", float64(x.(uint8))/100) }},
		{`fmt.Sprintf("%.3f", float64(x0)/1000)`, "uint8", []any{uint8(0), uint8(255)},
			func(x any) string { return fmt.Sprintf("%.3f", float64(x.(uint8))/1000) }},
		{`fmt.Sprintf("%.0f", float64(x0))`, "uint64", []any{uint64(0), uint64(edge*2 + 1), uint64(edge*2 + 3), uint64(math.MaxInt64 - 1024)},
			func(x any) string { return fmt.Sprintf("%.0f", float64(x.(uint64))) }},
		{`fmt.Sprintf("%.2f", float32(x0)/100)`, "int32", []any{int32(8388607), int32(8388609), int32(16777217), int32(99999999)},
			func(x any) string { return fmt.Sprintf("%.2f", float32(x.(int32))/100) }},
		{`fmt.Sprintf("%.11f", float32(x0)/1e11)`, "int32", []any{int32(8351965), int32(7171494)}, // 1e11 isn't a float32
			func(x any) string { return fmt.Sprintf("%.11f", float32(x.(int32))/1e11) }},
		{`strconv.FormatFloat(float64(x0)/10/10, 'f', 2, 64)`, "int16", []any{int16(-1999), int16(3)},
			func(x any) string { return strconv.FormatFloat(float64(x.(int16))/10/10, 'f', 2, 64) }},
		{`strconv.FormatFloat(float64(x0)/3, 'f', 4, 32)`, "int16", []any{int16(-20000), int16(1)},
			func(x any) string { return strconv.FormatFloat(float64(x.(int16))/3, 'f', 4, 32) }},
	} {
		t.Run(strings.ReplaceAll(c.call, "/", "÷")+" of "+c.typ, func(t *testing.T) {
			t.Parallel()
			checkWritten(t, c)
		})
	}
}

func TestStrconvWritesIntegersAsGoDoes(t *testing.T) {
	t.Parallel()
	for _, c := range []shareCase{
		{"strconv.Itoa(x0)", "int", []any{0, -1, 1234567, math.MinInt64, math.MaxInt64}, func(x any) string { return strconv.Itoa(x.(int)) }},
		{"strconv.FormatInt(x0, 10)", "int64", []any{int64(-90)}, func(x any) string { return strconv.FormatInt(x.(int64), 10) }},
		{"strconv.FormatInt(x0, 16)", "int64", []any{int64(-90), int64(math.MinInt64)}, func(x any) string { return strconv.FormatInt(x.(int64), 16) }},
		{"strconv.FormatInt(int64(x0), 16)", "int8", []any{int8(-90), int8(-128)}, func(x any) string { return strconv.FormatInt(int64(x.(int8)), 16) }},
		{"strconv.Itoa(int(x0))", "uint", []any{uint(math.MaxUint64), uint(7)}, func(x any) string { return strconv.Itoa(int(x.(uint))) }},
		{"strconv.Itoa(int(x0))", "uint8", []any{uint8(200)}, func(x any) string { return strconv.Itoa(int(x.(uint8))) }},
		{"strconv.FormatUint(uint64(x0), 10)", "int8", []any{int8(-1), int8(5)}, func(x any) string { return strconv.FormatUint(uint64(x.(int8)), 10) }},
		{"strconv.FormatUint(x0, 10)", "uint64", []any{uint64(math.MaxUint64), uint64(0)}, func(x any) string { return strconv.FormatUint(x.(uint64), 10) }},
	} {
		t.Run(c.call, func(t *testing.T) {
			t.Parallel()
			checkWritten(t, c)
		})
	}
}

// checkWritten checks that c's call writes just what Go writes.
func checkWritten(t *testing.T, c shareCase) {
	t.Helper()
	src := fmt.Sprintf("%s\nfunc F(x0 %s, w string) bool { return %s == w }\n", writers, c.typ, c.call)
	tr, err := symex.Translate(build(t, src).Func("F"), symex.Options{MaxLength: 24})
	require.NoError(t, err)
	for _, x := range c.xs {
		got, only, err := written(time.Now().Add(60*time.Second), tr, []any{x})
		require.NoError(t, err)
		require.Equal(t, c.want(x), got, "for %d", x)
		require.True(t, only, "it could also write something else for %d", x)
	}
}

// TestNumbersAreEqualJustIfTheirDigitsAre proves what is assumed about every two
// numbers that are written, for numbers of 8 bits and of 10.
func TestNumbersAreEqualJustIfTheirDigitsAre(t *testing.T) {
	number := func(name string, bits, places int) (*term.Term, []*term.Term) {
		var digits []*term.Term
		for i := range places {
			digits = append(digits, term.ZeroExt(term.Var(fmt.Sprintf("%s%d", name, i), term.BV(4)), bits))
		}
		return term.Var(name, term.BV(bits)), digits
	}
	small, smallDigits := number("a", 8, 3)
	for _, bits := range []int{8, 10} {
		other, otherDigits := number("b", bits, len(strconv.Itoa(1<<bits-1)))
		_, found, err := solve.Simplest(time.Now().Add(60*time.Second), nil,
			symex.SpelledBy(small, smallDigits), symex.SpelledBy(other, otherDigits),
			term.Not(symex.AlikeIfSame(small, smallDigits, other, otherDigits)))
		require.NoError(t, err)
		require.False(t, found, "equal numbers with different digits, or the other way round")
	}
}

// TestEveryEightBitNumberIsSpelledByExactlyItsDecimalDigits proves that the
// digits tied to a number are its digits in base 10, worked out by dividing,
// and that no other digits are. Wider numbers take too long to prove this
// way; TestReadingADigitMoreFitsExactlyWhenTheNumberDoes covers them.
func TestEveryEightBitNumberIsSpelledByExactlyItsDecimalDigits(t *testing.T) {
	deadline := time.Now().Add(60 * time.Second)
	n := term.Var("n", term.BV(8))
	var divided, other []*term.Term
	differ := term.False()
	for i, power := range []int64{1, 10, 100} {
		divided = append(divided, term.Urem(term.Udiv(n, term.Int(8, power)), term.Int(8, 10)))
		other = append(other, term.ZeroExt(term.Var(fmt.Sprintf("d%d", i), term.BV(4)), 8))
		differ = term.Or(differ, term.Not(term.Eq(divided[i], other[i])))
	}
	_, found, err := solve.Simplest(deadline, nil, term.Not(symex.SpelledBy(n, divided)))
	require.NoError(t, err)
	require.False(t, found, "some number isn't spelled by its own digits")
	_, found, err = solve.Simplest(deadline, nil, symex.SpelledBy(n, other), differ)
	require.NoError(t, err)
	require.False(t, found, "some number is spelled by other digits")
}

// TestReadingADigitMoreFitsExactlyWhenTheNumberDoes proves, for every width,
// that reading one more digit d after read is allowed exactly when read*10 + d
// doesn't overflow, which is worked out here from carries instead. So every
// number read is the true value of its digits, with no wrapping round. As
// digits up to 9 spell each number one way, each number then has exactly one
// text, and none is ruled out.
func TestReadingADigitMoreFitsExactlyWhenTheNumberDoes(t *testing.T) {
	for _, bits := range []int{8, 16, 32, 64} {
		t.Run(strconv.Itoa(bits), func(t *testing.T) {
			read, d := term.Var("read", term.BV(bits)), term.ZeroExt(term.Var("d", term.BV(4)), bits)
			times8, times2 := term.Shl(read, term.Int(bits, 3)), term.Shl(read, term.Int(bits, 1))
			times10 := term.Add(times8, times2)
			noOverflow := term.And(
				term.Eq(term.Lshr(read, term.Int(bits, int64(bits-3))), term.Int(bits, 0)), // read*8 fits
				term.And(term.Uge(times10, times8), term.Uge(term.Add(times10, d), times10)))
			_, found, err := solve.Simplest(time.Now().Add(60*time.Second), nil,
				term.Ule(d, term.Int(bits, 9)), term.Not(term.Eq(symex.FitsAfter(read, d), noOverflow)))
			require.NoError(t, err)
			require.False(t, found, "reading a digit more is allowed when it overflows, or refused when it doesn't")
		})
	}
}
