package prove_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

const (
	line60  = "Answer in one short sentence, and say so if you are not sure"
	text1k  = line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60 + line60
	text8k  = text1k + text1k + text1k + text1k + text1k + text1k + text1k + text1k
	text60k = text8k + text8k + text8k + text8k + text8k + text8k + text8k
	tooLong = text60k + text8k
)

type message struct{ role, text string }

func conversation(ask string) []message {
	return []message{{"system", text60k}, {"user", ask}}
}

func ignoresText(_ string, x int) int { return x }

func TestLongConstantText(t *testing.T) {
	for name, prove := range map[string]func(*testing.T){
		"passed on": func(t *testing.T) {
			prove.ForAll(t, func(x int) {
				prove.Check(ignoresText(text60k, x) == x)
			}, prove.MaxLength(3))
		},
		"in a list": func(t *testing.T) {
			prove.ForAll(t, func(ask string) {
				got := conversation(ask)
				prove.Check(got[0].text == text60k && got[1].text == ask)
			}, prove.MaxLength(3))
		},
		"joined": func(t *testing.T) {
			prove.ForAll(t, func(ask string) {
				got := text60k + ask
				prove.Check(len(got) == len(text60k)+len(ask) && strings.HasPrefix(got, "Answer"))
				prove.Check(got[len(text60k):] == ask)
			}, prove.MaxLength(3))
		},
		"in a builder": func(t *testing.T) {
			prove.ForAll(t, func(ask string) {
				var b strings.Builder
				b.WriteString(text60k)
				b.WriteString(ask)
				prove.Check(strings.HasSuffix(b.String(), ask))
			}, prove.MaxLength(3))
		},
		"formatted": func(t *testing.T) {
			prove.ForAll(t, func(ask string) {
				prove.Check(strings.HasSuffix(fmt.Sprintf("%s: %s", text60k, ask), ask))
			}, prove.MaxLength(3))
		},
		"compared": func(t *testing.T) {
			prove.ForAll(t, func(ask string) {
				prove.Check(ask != text60k)
			}, prove.MaxLength(3))
		},
		"changed": func(t *testing.T) {
			prove.ForAll(t, func(b byte) {
				bytes := []byte(text60k)
				bytes[1] = b
				prove.Check(bytes[0] == 'A' && bytes[1] == b && bytes[2] == 's')
			}, prove.MaxLength(3))
		},
	} {
		t.Run(name, prove)
	}
}

func TestFalseRulesAboutLongConstantText(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(ask string) { prove.Check(conversation(ask)[1].text != "a") }, prove.MaxLength(3))
	prove.ForAll(r, func(i uint16) {
		prove.Given(int(i) < len(text60k))
		prove.Check(text60k[i] != 'z' && text60k[i] != ',')
	})
	prove.ForAll(r, func(ask string) {
		prove.Check((text60k + ask)[len(text60k)-1:] != "e!")
	}, prove.MaxLength(3))
	prove.ForAll(r, func(x int) { prove.Check(ignoresText(tooLong, x) == x) })

	require.Len(t, r.errors, 4)
	assert.Contains(t, r.errors[0], `fails when ask = "a"`)
	assert.Contains(t, r.errors[1], "fails when i = ")
	assert.Contains(t, r.errors[2], `fails when ask = "!"`)
	assert.Contains(t, r.errors[3], "unsupported: string of more than 65536 bytes")
}

func TestTextWrittenAfterMore(t *testing.T) {
	r := newRecorder(t)
	write := func(first, second string) string {
		into := []byte("------")
		copy(into, first)
		copy(into[2:], second)
		return string(into)
	}
	prove.ForAll(r, func(first, second string) {
		got := write(first, second)
		prove.Check(got[5] == '-' && (len(first) < 2 || got[:2] == first[:2]) && got[2:2+len(second)] == second)
		prove.Check(len(second) > 0 || len(first) > 2 || got[2] == '-')
	}, prove.MaxLength(3))
	require.Empty(t, r.errors)

	prove.ForAll(r, func(first, second string) {
		prove.Check(write(first, second)[2] != '-')
	}, prove.MaxLength(3))
	require.Len(t, r.errors, 1)
	assert.Contains(t, r.errors[0], "fails when")
}
