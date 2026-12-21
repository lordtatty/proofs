package bugs_test

import (
	"slices"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/lordtatty/go-proof/examples/bugs"
	"github.com/lordtatty/go-proof/proof"
)

// readable reports whether text has no broken characters.
func readable(text string) bool {
	for _, char := range text {
		if char == utf8.RuneError {
			return false
		}
	}
	return true
}

func TestShortTextIsStillReadable(t *testing.T) {
	rule := func(f func(string, int) string, text string, max int) bool {
		proof.Given(readable(text) && max >= 0)
		short := f(text, max)
		return readable(short) && len(short) <= max && strings.HasPrefix(text, short)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			proof.ForAll(t, func(text string, max int) bool { return rule(bugs.Shorten, text, max) }, proof.MaxLength(4))
		},
		func(t testing.TB) {
			proof.ForAll(t, func(text string, max int) bool { return rule(bugs.ShortenFixed, text, max) }, proof.MaxLength(4))
		})
}

func TestOnlyTheTagIsRemoved(t *testing.T) {
	rule := func(f func(string) string, name string) bool {
		return f("id-"+name) == name
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			proof.ForAll(t, func(name string) bool { return rule(bugs.WithoutTag, name) }, proof.MaxLength(4))
		},
		func(t testing.TB) {
			proof.ForAll(t, func(name string) bool { return rule(bugs.WithoutTagFixed, name) }, proof.MaxLength(4))
		})
}

func TestEveryVowelIsKnown(t *testing.T) {
	rule := func(f func(byte) bool, letter byte) bool {
		return f(letter) == slices.Contains([]byte("aeiou"), letter)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			proof.ForAll(t, func(letter byte) bool { return rule(bugs.IsVowel, letter) })
		},
		func(t testing.TB) {
			proof.ForAll(t, func(letter byte) bool { return rule(bugs.IsVowelFixed, letter) })
		})
}

func TestDifferentPairsHaveDifferentKeys(t *testing.T) {
	proves(t, "counterexample: ",
		func(t testing.TB) {
			proof.ForAll(t, func(user, item, user2, item2 string) bool {
				return (bugs.Key(user, item) == bugs.Key(user2, item2)) == (user == user2 && item == item2)
			}, proof.MaxLength(3))
		},
		func(t testing.TB) {
			proof.ForAll(t, func(user, item, user2, item2 string) bool {
				return (bugs.KeyFixed(user, item) == bugs.KeyFixed(user2, item2)) == (user == user2 && item == item2)
			}, proof.MaxLength(3))
		})
}
