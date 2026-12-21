package calls

import (
	"testing"

	"github.com/lordtatty/provably"
)

func isSmall(x int) bool { return x < 10 }

func TestLiteral(t *testing.T) {
	provably.ForAll(t, func(x int) bool { return x == x }) // literal
}

func TestNamed(t *testing.T) {
	provably.ForAll(t, isSmall) // named
}

func TestSpread(t *testing.T) {
	provably.ForAll(t,
		func(x int) bool {
			return x > 0
		},
		provably.MaxLength(3), // spread
	)
}

func TestTwo(t *testing.T) {
	provably.ForAll(t, func(a int) bool { return a > 1 })
	provably.ForAll(t, func(b int) bool { return b > 2 }) // second
}

func TestCaptures(t *testing.T) {
	limit := len(t.Name())
	provably.ForAll(t, func(x int) bool { return x < limit }) // captures
}

func TestVariable(t *testing.T) {
	prop := isSmall
	if t.Name() == "" {
		prop = nil
	}
	provably.ForAll(t, prop) // variable
}

func TestShared(t *testing.T) {
	both := func() { provably.ForAll(t, isSmall); provably.ForAll(t, func(x int) bool { return x > 3 }) } // shared
	both()
}
