package bugs_test

import (
	"slices"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/bugs"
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
		provably.Given(readable(text) && max >= 0)
		short := f(text, max)
		return readable(short) && len(short) <= max && strings.HasPrefix(text, short)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(text string, max int) bool { return rule(bugs.Shorten, text, max) }, provably.MaxLength(4))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(text string, max int) bool { return rule(bugs.ShortenFixed, text, max) }, provably.MaxLength(4))
		})
}

func TestOnlyTheTagIsRemoved(t *testing.T) {
	rule := func(f func(string) string, name string) bool {
		return f("id-"+name) == name
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(name string) bool { return rule(bugs.WithoutTag, name) }, provably.MaxLength(4))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(name string) bool { return rule(bugs.WithoutTagFixed, name) }, provably.MaxLength(4))
		})
}

func TestEveryVowelIsKnown(t *testing.T) {
	rule := func(f func(byte) bool, letter byte) bool {
		return f(letter) == slices.Contains([]byte("aeiou"), letter)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(letter byte) bool { return rule(bugs.IsVowel, letter) })
		},
		func(t testing.TB) {
			provably.ForAll(t, func(letter byte) bool { return rule(bugs.IsVowelFixed, letter) })
		})
}

func TestDifferentPairsHaveDifferentKeys(t *testing.T) {
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(user, item, user2, item2 string) bool {
				return (bugs.Key(user, item) == bugs.Key(user2, item2)) == (user == user2 && item == item2)
			}, provably.MaxLength(3))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(user, item, user2, item2 string) bool {
				return (bugs.KeyFixed(user, item) == bugs.KeyFixed(user2, item2)) == (user == user2 && item == item2)
			}, provably.MaxLength(3))
		})
}

func TestFirstWordHasNoSpaces(t *testing.T) {
	rule := func(f func(string) string, text string) bool { return !slices.Contains([]byte(f(text)), ' ') }
	proves(t, `panics with text = "": index out of range`,
		func(t testing.TB) {
			provably.ForAll(t, func(text string) bool { return rule(bugs.FirstWord, text) }, provably.MaxLength(3))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(text string) bool { return rule(bugs.FirstWordFixed, text) }, provably.MaxLength(3))
		})
}

func TestSpacesAreBlank(t *testing.T) {
	rule := func(f func(string) bool, text string) bool {
		hasLetter := slices.ContainsFunc([]byte(text), func(b byte) bool { return 'a' <= b && b <= 'z' })
		return f("  ") && (!hasLetter || !f(text))
	}
	proves(t, "counterexample: text = ",
		func(t testing.TB) {
			provably.ForAll(t, func(text string) bool { return rule(bugs.IsBlank, text) }, provably.MaxLength(2))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(text string) bool { return rule(bugs.IsBlankFixed, text) }, provably.MaxLength(2))
		})
}

func TestCleanTextIsAlwaysValid(t *testing.T) {
	rule := func(f func(string) string, text string) bool { return utf8.ValidString(f(text)) }
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(text string) bool { return rule(bugs.Clean, text) }, provably.MaxLength(3))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(text string) bool { return rule(bugs.CleanFixed, text) }, provably.MaxLength(3))
		})
}
