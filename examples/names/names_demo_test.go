//go:build demo

package names_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/names"
	"github.com/lordtatty/go-proof/proof"
)

// Forgetting that some characters take several bytes: Shorten can cut one
// in half. Run it with:
//
//	go test -tags demo ./examples/names
func TestShorteningKeepsTextReadable(t *testing.T) {
	proof.ForAll(t, func(s string) bool {
		proof.Given(len(s) <= 4 && names.Readable(s))

		return names.Readable(names.Shorten(s, 3))
	})
}
