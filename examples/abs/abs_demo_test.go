//go:build demo

package abs_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/abs"
	"github.com/lordtatty/proofs/prove"
)

// This looks obviously true, and fails. Run it with:
//
//	go test -tags demo ./examples/abs
func TestAbsIsNeverNegative(t *testing.T) {
	prove.ForAll(t, func(x int) {
		prove.Check(abs.Abs(x) >= 0)
	})
}
