package prove_test

import (
	"strings"
	"testing"
	"unicode"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

func looksSame(a, b string) bool {
	return strings.EqualFold(strings.TrimSpace(a), strings.TrimSpace(b))
}

func allLookDifferent(texts []string) bool {
	for i := range texts {
		for j := range i {
			if looksSame(texts[i], texts[j]) {
				return false
			}
		}
	}
	return true
}

func TestRulesAboutCaseAndSpacesAreProved(t *testing.T) {
	for name, proof := range map[string]func(testing.TB, prove.Option){
		"texts that look different are different": func(t testing.TB, upTo prove.Option) {
			prove.ForAll(t, func(texts []string) {
				if len(texts) > 1 && allLookDifferent(texts) {
					prove.Check(texts[0] != texts[1])
				}
			}, upTo)
		},
		"looking the same goes both ways": func(t testing.TB, upTo prove.Option) {
			prove.ForAll(t, func(a, b string) bool { return looksSame(a, b) == looksSame(b, a) }, upTo)
		},
		"nothing is left to trim": func(t testing.TB, upTo prove.Option) {
			prove.ForAll(t, func(s string) {
				if s = strings.TrimSpace(s); s != "" {
					prove.Check(s[0] != ' ' && s[len(s)-1] != '\n')
				}
			}, upTo)
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			proof(r, prove.MaxLength(3))
			assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
			assert.Empty(t, r.errors)
		})
	}
}

func TestLowerCaseHasNoLowerCase(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(r rune) bool { return unicode.ToLower(unicode.ToLower(r)) == unicode.ToLower(r) })
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}

func TestRulesThatSomeTextBreaks(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		`fails when a = "s", b = "ſ"`: func(t testing.TB) {
			prove.ForAll(t, func(a, b string) {
				inA, inB := strings.ToLower(a), strings.ToLower(b)
				if strings.EqualFold(a, b) {
					prove.Check(inA == inB)
				}
			}, prove.MaxLength(2))
		},
		`counterexample: s = "\u0085"`: func(t testing.TB) {
			prove.ForAll(t, func(s string) bool { return s == "" || s[0] < 0x80 || s == "\u00a0" || strings.TrimSpace(s) != "" }, prove.MaxLength(2))
		},
		`counterexample: a = "", b = "a"`: func(t testing.TB) {
			prove.ForAll(t, func(a, b string) bool { return strings.EqualFold(a, b) || a != "" }, prove.MaxLength(2))
		},
		`counterexample: s = "\x`: func(t testing.TB) {
			prove.ForAll(t, func(s string) bool { return len(strings.ToUpper(s)) == len(s) }, prove.MaxLength(1))
		},
	})
}
