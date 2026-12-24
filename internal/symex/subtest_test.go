package symex_test

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/symex"
)

func TestSubtestsAreNamedAsTestingNamesThem(t *testing.T) {
	var all strings.Builder
	for r := range rune(0x3100) {
		all.WriteRune(r)
	}
	for _, name := range []string{all.String(), "\xff\xc3", "'\"`\\", "\U0001f600\U000e0001\ufeff\ufffd", "a#01"} {
		t.Run(name, func(sub *testing.T) {
			assert.Equal(t, t.Name()+"/"+symex.Rewritten(name), sub.Name())
		})
	}
}
