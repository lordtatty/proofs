package names_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/names"
)

func TestValidNamesAreAlreadyLowerCase(t *testing.T) {
	provably.ForAll(t, func(name string) bool {
		provably.Given(names.Valid(name))

		return names.Lower(name) == name
	})
}

func TestLowerTwiceIsTheSameAsOnce(t *testing.T) {
	provably.ForAll(t, func(s string) bool {
		return names.Lower(names.Lower(s)) == names.Lower(s)
	}, provably.MaxLength(6))
}

func TestShorteningAValidNameKeepsItValid(t *testing.T) {
	provably.ForAll(t, func(name string, max int) bool {
		provably.Given(names.Valid(name))
		provably.Given(max >= 1)

		return names.Valid(names.Shorten(name, max))
	})
}
