package names_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/names"
	"github.com/lordtatty/go-proof/proof"
)

func TestValidNamesAreAlreadyLowerCase(t *testing.T) {
	proof.ForAll(t, func(name string) bool {
		proof.Given(names.Valid(name))

		return names.Lower(name) == name
	})
}

func TestLowerTwiceIsTheSameAsOnce(t *testing.T) {
	proof.ForAll(t, func(s string) bool {
		proof.Given(len(s) <= 6)

		return names.Lower(names.Lower(s)) == names.Lower(s)
	})
}

func TestShorteningAValidNameKeepsItValid(t *testing.T) {
	proof.ForAll(t, func(name string, max int) bool {
		proof.Given(names.Valid(name))
		proof.Given(max >= 1)

		return names.Valid(names.Shorten(name, max))
	})
}
