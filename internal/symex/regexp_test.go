package symex_test

import (
	"fmt"
	"math/rand/v2"
	"regexp"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// matcher returns a function that finds the match of an expression in a text of up to most
// bytes, and its groups, as symex's formulas say.
func matcher(t *testing.T, expression string, most int) func(text string) []int {
	t.Helper()
	groups := regexp.MustCompile(expression).NumSubexp() + 1
	src := fmt.Sprintf(`package p

import "regexp"

func F(s string, i int) int {
	m := regexp.MustCompile(%q).FindStringSubmatchIndex(s)
	if len(m) != 0 && len(m) != %d {
		return -3
	}
	if m == nil {
		return -2
	}
	return m[i]
}
`, expression, 2*groups)
	tr, err := symex.Translate(build(t, src).Func("F"), symex.Options{MaxLength: most})
	require.NoError(t, err)
	return func(text string) []int {
		var ends []int
		for i := range 2 * groups {
			env := term.Env{}
			for _, v := range tr.Vars {
				env[v.Name()] = 0
			}
			in := tr.Params[0]
			env[in.Len.Name()] = uint64(len(text))
			for j := range len(text) {
				env[in.Parts[j].Var.Name()] = uint64(text[j])
			}
			env[tr.Params[1].Var.Name()] = uint64(i)
			end := int(int64(term.Eval(tr.Result, env)))
			if end == -2 {
				return nil
			}
			ends = append(ends, end)
		}
		return ends
	}
}

// replacer returns a function that reports whether symex's formulas say that text becomes
// after once each match of expression, in up to most bytes, is replaced by with.
func replacer(t *testing.T, expression, with string, most int) func(text, after string) bool {
	t.Helper()
	src := fmt.Sprintf(`package p

import "regexp"

func F(s, after string) bool { return regexp.MustCompile(%q).ReplaceAllString(s, %q) == after }
`, expression, with)
	tr, err := symex.Translate(build(t, src).Func("F"), symex.Options{MaxLength: most + (most+1)*len(with)})
	require.NoError(t, err)
	return func(text, after string) bool {
		env := term.Env{}
		for _, v := range tr.Vars {
			env[v.Name()] = 0
		}
		for i, text := range []string{text, after} {
			env[tr.Params[i].Len.Name()] = uint64(len(text))
			for j := range len(text) {
				env[tr.Params[i].Parts[j].Var.Name()] = uint64(text[j])
			}
		}
		return term.Eval(tr.Result, env) == 1
	}
}

// randomExpression returns an expression with up to size parts. Its characters are
// those that randomText writes, and a few others.
func randomExpression(random *rand.Rand, size int) string {
	if size <= 1 {
		return []string{"a", "b", "é", ".", "[ab]", "[^a]", "^", "$", `\b`, `\B`, "(?i:B)", `(?s:.)`, "", `\d`, "(?m:^)", "(?m:$)", `\A`, `\z`, `[a-zé]`}[random.IntN(19)]
	}
	left := 1 + random.IntN(size-1)
	a := randomExpression(random, left)
	switch random.IntN(8) {
	case 0, 1:
		return a + randomExpression(random, size-left)
	case 2:
		return "(?:" + a + "|" + randomExpression(random, size-left) + ")"
	case 3:
		return "(" + a + "|" + randomExpression(random, size-left) + ")"
	case 4:
		return "(" + randomExpression(random, size-1) + ")"
	default:
		times := []string{"*", "+", "?", "*?", "+?", "??", "{2}", "{1,2}", "{0,2}?", "{0}"}[random.IntN(10)]
		return "(?:" + randomExpression(random, size-1) + ")" + times
	}
}

func randomText(random *rand.Rand, most int) string {
	var text strings.Builder
	for range random.IntN(most + 1) {
		text.WriteString([]string{"a", "b", "B", "é", "\n", "7", "\xff", " "}[random.IntN(8)])
	}
	return text.String()[:min(text.Len(), most)]
}

func TestExpressionsMatchWhatGoSaysTheyDo(t *testing.T) {
	t.Parallel()
	random := rand.New(rand.NewPCG(7, 8))
	const most = 4
	matched, replaced := 0, 0
	for range 200 {
		expression := randomExpression(random, 1+random.IntN(7))
		if _, err := regexp.Compile(expression); err != nil {
			continue
		}
		find := matcher(t, expression, most)
		with := []string{"", "_", "ab"}[random.IntN(3)]
		isReplaced := replacer(t, expression, with, most)
		for range 12 {
			text := randomText(random, most)
			want := regexp.MustCompile(expression).FindStringSubmatchIndex(text)
			require.Equal(t, want, find(text), "%q in %q", expression, text)
			if want != nil {
				matched++
			}
			after := regexp.MustCompile(expression).ReplaceAllString(text, with)
			require.True(t, isReplaced(text, after), "%q with %q for %q is %q", text, with, expression, after)
			if after != text {
				replaced++
			}
		}
	}
	require.Greater(t, matched, 800)
	require.Greater(t, replaced, 800)
}

func TestExpressionsThatMayChange(t *testing.T) {
	pkg := build(t, `package p

import "regexp"

var (
	plain   = regexp.MustCompile("a|ab")
	inInit  *regexp.Regexp
	longest *regexp.Regexp
	kept    *regexp.Regexp
	alter   func()
	later   = regexp.MustCompile("a|ab")
	over    = regexp.MustCompile("a|ab")
	other   = regexp.MustCompile("b")
)

func init() { inInit = regexp.MustCompile("a|ab") }
func init() { longest = regexp.MustCompile("a|ab"); longest.Longest() }
func init() { re := regexp.MustCompile("a|ab"); kept = re; alter = func() { re.Longest() } }

func change() { alter(); later.Longest(); *over = *other }

func Plain(s string) bool    { return len(plain.FindString(s)) < 2 }
func InInit(s string) bool   { return len(inInit.FindString(s)) < 2 }
func Longest(s string) bool  { return len(longest.FindString(s)) < 2 }
func Kept(s string) bool     { return len(kept.FindString(s)) < 2 }
func Later(s string) bool    { return len(later.FindString(s)) < 2 }
func Over(s string) bool     { return len(over.FindString(s)) < 2 }
func Changes(s string) bool  { re := regexp.MustCompile("a|ab"); re.Longest(); return re.MatchString(s) }
func Value(s string) bool    { re := regexp.MustCompile("a|ab"); f := re.Longest; f(); return re.MatchString(s) }
func Copies(s string) bool   { re := *regexp.MustCompile("a|ab"); return re.MatchString(s) }
func Variable(s string) bool { return regexp.MustCompile(s).MatchString("a") }
func Expands(s string) bool  { return plain.ReplaceAllString(s, "$0") == s }
`)
	for fn, why := range map[string]string{
		"Plain":    "",
		"InInit":   "",
		"Longest":  "the method Longest of a regexp.Regexp",
		"Kept":     "package-level variable kept, which other code may change",
		"Later":    "calling (*regexp.Regexp).Longest, as its Go source isn't available",
		"Over":     "package-level variable over, which other code may change",
		"Changes":  "the method Longest of a regexp.Regexp",
		"Value":    "the method Longest of a regexp.Regexp",
		"Copies":   "looking inside a regexp.Regexp, or changing or copying one",
		"Variable": "regexp.MustCompile with an expression that isn't a constant",
		"Expands":  "the method ReplaceAllString of a regexp.Regexp with a replacement that isn't a constant or has $ in it",
	} {
		_, err := symex.Translate(pkg.Func(fn), symex.Options{MaxLength: 3})
		if why == "" {
			require.NoError(t, err, fn)
			continue
		}
		assert.ErrorContains(t, err, why, fn)
	}
}
