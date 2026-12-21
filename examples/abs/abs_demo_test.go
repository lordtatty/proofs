//go:build demo

package abs_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/abs"
	"github.com/lordtatty/go-proof/proof"
)

// This looks obviously true, and fails. Run it with:
//
//	go test -tags demo ./examples/abs
func TestAbsIsNeverNegative(t *testing.T) {
	proof.ForAll(t, func(x int) bool {
		return abs.Abs(x) >= 0
	})
}
