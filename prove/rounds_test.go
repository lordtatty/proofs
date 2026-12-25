package prove_test

import (
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

// halvings returns how often n can be halved before it is 0.
func halvings(n uint8) (rounds int) {
	for ; n > 0; n /= 2 {
		rounds++
	}
	return rounds
}

func TestLoopsThatGoRoundMoreOftenThanAnInputIsLong(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(n uint8) { prove.Check(halvings(n) <= 8) }, prove.MaxLength(2))
	r := newRecorder(t)
	prove.ForAll(r, func(n uint8) { prove.Check(halvings(n) <= 7) }, prove.MaxLength(2))
	prove.ForAll(r, func(n uint8) { prove.Check(halvings(n) != 5) }, prove.MaxLength(2))
	prove.ForAll(r, func(n uint8) { prove.Check(halvings(n) != 3) }, prove.MaxLength(2))
	require.Len(t, r.errors, 3)
	assert.Contains(t, r.errors[0], "fails when n = 128")
	assert.Contains(t, r.errors[1], "fails when n = 16")
	assert.Contains(t, r.errors[2], "fails when n = 4")
}

// matches reports whether text matches pattern, in which a star is any characters.
func matches(text, pattern string) bool {
	for pattern != "" {
		if pattern[0] == '*' {
			return matches(text, pattern[1:]) || text != "" && matches(text[1:], pattern)
		}
		char, size := utf8.DecodeRuneInString(pattern)
		if got, _ := utf8.DecodeRuneInString(text); text == "" || got != char {
			return false
		}
		text, pattern = text[size:], pattern[size:]
	}
	return text == ""
}

func TestCodeThatCallsItselfInsideALoop(t *testing.T) {
	t.Parallel()
	prove.ForAll(t, func(text, end string) {
		prove.Given(utf8.ValidString(text) && utf8.ValidString(end))
		prove.Check(matches(text+end, "*"+end))
	}, prove.MaxLength(2))
}
