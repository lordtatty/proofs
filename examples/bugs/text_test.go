package bugs_test

import (
	"slices"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/lordtatty/proofs/examples/bugs"
	"github.com/lordtatty/proofs/prove"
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
	rule := func(f func(string, int) string, text string, limit int) bool {
		prove.Given(readable(text) && limit >= 0)
		short := f(text, limit)
		return readable(short) && len(short) <= limit && strings.HasPrefix(text, short)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(text string, limit int) bool { return rule(bugs.Shorten, text, limit) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(text string, limit int) bool { return rule(bugs.ShortenFixed, text, limit) }, prove.MaxLength(4))
		})
}

func TestOnlyTheTagIsRemoved(t *testing.T) {
	rule := func(f func(string) string, name string) bool {
		return f("id-"+name) == name
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(name string) bool { return rule(bugs.WithoutTag, name) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(name string) bool { return rule(bugs.WithoutTagFixed, name) }, prove.MaxLength(4))
		})
}

func TestEveryVowelIsKnown(t *testing.T) {
	rule := func(f func(byte) bool, letter byte) bool {
		return f(letter) == slices.Contains([]byte("aeiou"), letter)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(letter byte) bool { return rule(bugs.IsVowel, letter) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(letter byte) bool { return rule(bugs.IsVowelFixed, letter) })
		})
}

func TestDifferentPairsHaveDifferentKeys(t *testing.T) {
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(user, item, user2, item2 string) bool {
				return (bugs.Key(user, item) == bugs.Key(user2, item2)) == (user == user2 && item == item2)
			}, prove.MaxLength(3))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(user, item, user2, item2 string) bool {
				return (bugs.KeyFixed(user, item) == bugs.KeyFixed(user2, item2)) == (user == user2 && item == item2)
			}, prove.MaxLength(3))
		})
}

func TestFormattedLabelsAreDifferent(t *testing.T) {
	rule := func(f func(string, string) string, user, item, user2, item2 string) bool {
		return (f(user, item) == f(user2, item2)) == (user == user2 && item == item2)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(user, item, user2, item2 string) bool {
				return rule(bugs.Label, user, item, user2, item2)
			}, prove.MaxLength(2))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(user, item, user2, item2 string) bool {
				return rule(bugs.LabelFixed, user, item, user2, item2)
			}, prove.MaxLength(2))
		})
}

func TestFirstWordHasNoSpaces(t *testing.T) {
	rule := func(f func(string) string, text string) bool { return !slices.Contains([]byte(f(text)), ' ') }
	proves(t, `panics with text = "": index out of range`,
		func(t testing.TB) {
			prove.ForAll(t, func(text string) bool { return rule(bugs.FirstWord, text) }, prove.MaxLength(3))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(text string) bool { return rule(bugs.FirstWordFixed, text) }, prove.MaxLength(3))
		})
}

func TestSpacesAreBlank(t *testing.T) {
	rule := func(f func(string) bool, text string) bool {
		hasLetter := slices.ContainsFunc([]byte(text), func(b byte) bool { return 'a' <= b && b <= 'z' })
		return f("  ") && (!hasLetter || !f(text))
	}
	proves(t, "counterexample: text = ",
		func(t testing.TB) {
			prove.ForAll(t, func(text string) bool { return rule(bugs.IsBlank, text) }, prove.MaxLength(2))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(text string) bool { return rule(bugs.IsBlankFixed, text) }, prove.MaxLength(2))
		})
}

func TestCleanTextIsAlwaysValid(t *testing.T) {
	rule := func(f func(string) string, text string) bool { return utf8.ValidString(f(text)) }
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(text string) bool { return rule(bugs.Clean, text) }, prove.MaxLength(3))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(text string) bool { return rule(bugs.CleanFixed, text) }, prove.MaxLength(3))
		})
}

func TestQuantityIsNeverNegative(t *testing.T) {
	rule := func(f func(string) (int, bool), text string) bool {
		n, ok := f(text)
		return n >= 0 || !ok
	}
	proves(t, `counterexample: text = "-1"`,
		func(t testing.TB) {
			prove.ForAll(t, func(text string) bool { return rule(bugs.Quantity, text) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(text string) bool { return rule(bugs.QuantityFixed, text) }, prove.MaxLength(4))
		})
}

func TestPathStaysInItsFolder(t *testing.T) {
	rule := func(f func(string) bool, path string) bool {
		return !f(path) || !slices.Contains(strings.Split(path, "/"), "..")
	}
	proves(t, "counterexample: path = ",
		func(t testing.TB) {
			prove.ForAll(t, func(path string) bool { return rule(bugs.InFolder, path) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(path string) bool { return rule(bugs.InFolderFixed, path) }, prove.MaxLength(4))
		})
}

func TestValueOfAnyPairCanBeRead(t *testing.T) {
	rule := func(f func(string) string, pair string) bool { return strings.HasSuffix(pair, f(pair)) }
	proves(t, "panics with pair = ",
		func(t testing.TB) {
			prove.ForAll(t, func(pair string) bool { return rule(bugs.Value, pair) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(pair string) bool { return rule(bugs.ValueFixed, pair) }, prove.MaxLength(4))
		})
}

func TestCapitalsDoNotMatterInAnswers(t *testing.T) {
	rule := func(f func(string) bool, answer string) bool {
		return f(answer) == (answer == "y" || answer == "Y")
	}
	proves(t, `counterexample: answer = "Y"`,
		func(t testing.TB) {
			prove.ForAll(t, func(answer string) bool { return rule(bugs.IsYes, answer) }, prove.MaxLength(1))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(answer string) bool { return rule(bugs.IsYesFixed, answer) }, prove.MaxLength(1))
		})
}

func TestListHasCommasOnlyBetweenItems(t *testing.T) {
	rule := func(f func(...string) string, a, b string) bool { return f(a, b) == a+","+b }
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(a, b string) bool { return rule(bugs.List, a, b) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(a, b string) bool { return rule(bugs.ListFixed, a, b) }, prove.MaxLength(4))
		})
}

func TestInitialIsAWholeLetter(t *testing.T) {
	rule := func(f func(string) string, name string) bool {
		prove.Given(readable(name))
		return readable(f(name))
	}
	proves(t, "counterexample: name = ",
		func(t testing.TB) {
			prove.ForAll(t, func(name string) bool { return rule(bugs.Initial, name) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(name string) bool { return rule(bugs.InitialFixed, name) }, prove.MaxLength(4))
		})
}
