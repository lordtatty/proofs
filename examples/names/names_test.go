package names_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/names"
	"github.com/lordtatty/proofs/prove"
)

func TestValidNamesAreAlreadyLowerCase(t *testing.T) {
	prove.ForAll(t, func(name string) {
		prove.Given(names.Valid(name))

		prove.Check(names.Lower(name) == name)
	})
}

func TestLowerTwiceIsTheSameAsOnce(t *testing.T) {
	prove.ForAll(t, func(s string) {
		prove.Check(names.Lower(names.Lower(s)) == names.Lower(s))
	}, prove.MaxLength(6))
}

func TestShorteningAValidNameKeepsItValid(t *testing.T) {
	prove.ForAll(t, func(name string, limit int) {
		prove.Given(names.Valid(name))
		prove.Given(limit >= 1)

		prove.Check(names.Valid(names.Shorten(name, limit)))
	})
}
