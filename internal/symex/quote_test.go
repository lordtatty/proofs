package symex_test

import (
	"math/rand/v2"
	"strconv"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

func TestQuoteWritesWhatGoWrites(t *testing.T) {
	t.Parallel()
	const most = 4
	src := "package p\n\nimport \"strconv\"\n\nfunc F(s, quoted string) bool { return strconv.Quote(s) == quoted }\n"
	tr, err := symex.Translate(build(t, src).Func("F"), symex.Options{MaxLength: 4*most + 2})
	require.NoError(t, err)
	check := func(s string) {
		env := term.Env{}
		for i, text := range []string{s, strconv.Quote(s)} {
			in := tr.Params[i]
			env[in.Len.Name()] = uint64(len(text))
			for j, part := range in.Parts {
				env[part.Var.Name()] = 0
				if j < len(text) {
					env[part.Var.Name()] = uint64(text[j])
				}
			}
		}
		require.Len(t, tr.Choices, 4*most+2) // whether the character at each index can be printed
		for i, c := range tr.Choices {
			env[c.Name()] = 0
			if i < len(s) {
				if r, _ := utf8.DecodeRuneInString(s[i:]); strconv.IsPrint(r) {
					env[c.Name()] = 1
				}
			}
		}
		assert.Equal(t, uint64(1), term.Eval(tr.Result, env), "%q", s)
	}
	for r := range rune(0x180) {
		check(string(r))
	}
	for b := range 0x100 {
		check(string([]byte{byte(b)}))
	}
	random := rand.New(rand.NewPCG(5, 6))
	for range 150 {
		check(string(rune(random.IntN(utf8.MaxRune + 1))))
		mixed := []byte(string(rune(random.IntN(0x3000))) + "\xe2\x80\x8b\n")
		at := random.IntN(len(mixed) - 1)
		check(string(mixed[at:min(at+most, len(mixed))]))
	}
}
