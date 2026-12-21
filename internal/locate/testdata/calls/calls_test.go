package calls

import (
	"testing"

	"github.com/lordtatty/go-proof/proof"
)

func isSmall(x int) bool { return x < 10 }

func TestLiteral(t *testing.T) {
	proof.ForAll(t, func(x int) bool { return x == x }) // literal
}

func TestNamed(t *testing.T) {
	proof.ForAll(t, isSmall) // named
}

func TestSpread(t *testing.T) {
	proof.ForAll(t,
		func(x int) bool {
			return x > 0
		},
		proof.MaxLength(3), // spread
	)
}

func TestTwo(t *testing.T) {
	proof.ForAll(t, func(a int) bool { return a > 1 })
	proof.ForAll(t, func(b int) bool { return b > 2 }) // second
}

func TestCaptures(t *testing.T) {
	limit := len(t.Name())
	proof.ForAll(t, func(x int) bool { return x < limit }) // captures
}

func TestVariable(t *testing.T) {
	prop := isSmall
	if t.Name() == "" {
		prop = nil
	}
	proof.ForAll(t, prop) // variable
}

func TestShared(t *testing.T) {
	both := func() { proof.ForAll(t, isSmall); proof.ForAll(t, func(x int) bool { return x > 3 }) } // shared
	both()
}
