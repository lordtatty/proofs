//go:build demo

package names_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/names"
)

// Forgetting that some characters take several bytes: Shorten can cut one
// in half. Run it with:
//
//	go test -tags demo ./examples/names
func TestShorteningKeepsTextReadable(t *testing.T) {
	provably.ForAll(t, func(s string) bool {
		provably.Given(len(s) <= 4 && names.Readable(s))

		return names.Readable(names.Shorten(s, 3))
	})
}
