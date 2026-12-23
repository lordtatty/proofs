//go:build demo

package names_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/names"
	"github.com/lordtatty/proofs/prove"
)

// Forgetting that some characters take several bytes: Shorten can cut one
// in half. Run it with:
//
//	go test -tags demo ./examples/names
func TestShorteningKeepsTextReadable(t *testing.T) {
	prove.ForAll(t, func(s string) {
		prove.Given(len(s) <= 4 && names.Readable(s))

		prove.Check(names.Readable(names.Shorten(s, 3)))
	})
}
