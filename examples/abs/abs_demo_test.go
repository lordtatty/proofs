//go:build demo

package abs_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/abs"
)

// This looks obviously true, and fails. Run it with:
//
//	go test -tags demo ./examples/abs
func TestAbsIsNeverNegative(t *testing.T) {
	provably.ForAll(t, func(x int) bool {
		return abs.Abs(x) >= 0
	})
}
