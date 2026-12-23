package symex_test

import (
	"math/rand/v2"
	"strings"
	"testing"
	"unicode"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// awkward is text that case, spaces and invalid UTF-8 make hard to get right.
var awkward = []string{
	" ", "\t", "\u0085", "\u00a0", "\u2003", "\u2028", "\u3000", "\u1680", "\u202f", "\xc2", "\x85", "\xe2\x80", "\xff", "\x80",
	"a", "A", "k", "K", "\u212a", "s", "ſ", "ß", "ẞ", "İ", "ı", "É", "é", "Σ", "ς", "σ", "\ufffd", "\xed\xa0\x80", "Ǆ", "ǅ", "ǆ", "Ⱥ", "𐐀", "𐐨", "x", "\u200b",
}

// textPairs returns n pairs of awkward texts, many of them alike.
func textPairs(n int) [][2]string {
	random := rand.New(rand.NewPCG(1, 2))
	some := func() string {
		s := ""
		for range random.IntN(5) {
			s += awkward[random.IntN(len(awkward))]
		}
		return s
	}
	changes := []func(string) string{strings.ToLower, strings.ToUpper, strings.TrimSpace, func(string) string { return some() }}
	var pairs [][2]string
	for i := range n {
		a := some()
		pairs = append(pairs, [2]string{a, changes[i%len(changes)](a)})
	}
	return pairs
}

func TestCaseAndSpacesInTextAreAsInGo(t *testing.T) {
	folds := 0
	for _, p := range textPairs(1000) {
		a, b := p[0], p[1]
		assert.Equal(t, strings.ToLower(a), symex.Folded("strings.ToLower", a), "%q", a)
		assert.Equal(t, strings.ToUpper(a), symex.Folded("strings.ToUpper", a), "%q", a)
		assert.Equal(t, strings.TrimSpace(a), symex.Folded("strings.TrimSpace", a), "%q", a)
		assert.Equal(t, strings.EqualFold(a, b), symex.Folded("strings.EqualFold", a, b), "%q, %q", a, b)
		if strings.EqualFold(a, b) && a != b {
			folds++
		}
	}
	assert.Greater(t, folds, 50)
}

func TestCaseOfEveryRuneIsAsInGo(t *testing.T) {
	check := func(r rune) {
		assert.Equal(t, unicode.ToLower(r), symex.Folded("unicode.ToLower", r))
		assert.Equal(t, unicode.ToUpper(r), symex.Folded("unicode.ToUpper", r))
	}
	for _, r := range []rune{-1 << 31, -1, unicode.MaxRune + 1, 1 << 21, 1<<21 | 'A', 1<<31 - 1} {
		check(r)
	}
	// Few runes past these have a case.
	for r := range rune(unicode.MaxRune + 1) {
		if r < 0x20000 || r%101 == 0 {
			check(r)
		}
	}
	for r := range rune(0x20000) {
		if other := unicode.SimpleFold(r); other != r {
			assert.Equal(t, true, symex.Folded("strings.EqualFold", string(r), string(other)), "%x", r)
			assert.Equal(t, strings.EqualFold(string(r), string(r+1)), symex.Folded("strings.EqualFold", string(r), string(r+1)), "%x", r)
		}
	}
}

// The tests above are of texts that are known, which leaves out most of what a
// proof is made of.
func TestCaseAndSpacesInUnknownTextAreAsInGo(t *testing.T) {
	pkg := build(t, `package p

import (
	"bytes"
	"strings"
)

func Lower(a, b string) bool { return strings.ToLower(a) == b }
func Upper(a, b string) bool { return strings.ToUpper(a) == b }
func Trim(a, b string) bool { return strings.TrimSpace(a) == b }
func Fold(a, b string) bool { return strings.EqualFold(a, b) && bytes.EqualFold([]byte(a), []byte(b)) }
`)
	for name, inGo := range map[string]func(a, b string) bool{
		"Lower": func(a, b string) bool { return strings.ToLower(a) == b },
		"Upper": func(a, b string) bool { return strings.ToUpper(a) == b },
		"Trim":  func(a, b string) bool { return strings.TrimSpace(a) == b },
		"Fold":  strings.EqualFold,
	} {
		tr := translate(t, pkg, name)
		for _, p := range append(textPairs(30), [2]string{"a\xc2", "a"}, [2]string{"\xc2", "\xc2"}) {
			a, b := p[0], p[1]
			if max(len(a), len(b)) > symex.DefaultMaxLength {
				continue
			}
			env := term.Env{}
			setText(env, tr.Params[0], a)
			setText(env, tr.Params[1], b)
			assert.Equal(t, inGo(a, b), term.Eval(tr.Result, env) == 1, "%s(%q, %q)", name, a, b)
			assert.False(t, anyFires(tr.Limits, env) || anyFires(tr.Panics, env), "%s(%q, %q)", name, a, b)
		}
	}
}

// setText makes env say that in, a string, is s. The bytes past its end could
// make a space with the last one, and mustn't count.
func setText(env term.Env, in symex.Input, s string) {
	env[in.Len.Name()] = uint64(len(s))
	for i, p := range in.Parts {
		env[p.Var.Name()] = 0x85
		if i < len(s) {
			env[p.Var.Name()] = uint64(s[i])
		}
	}
}
