package symex_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/provably/internal/term"
)

// go vet doesn't allow this conversion, so there is no compiled copy.
func TestNegativeNumberAsTextIsTheReplacementCharacter(t *testing.T) {
	tr := translate(t, build(t, `package p

func Size(a int8) int { return len(string(a)) }`), "Size")
	sizes := map[int8]uint64{}
	for _, a := range []int8{-128, -1, 0, 127} {
		sizes[a] = term.Eval(tr.Result, term.Env{"a": uint64(uint8(a))})
	}
	assert.Equal(t, map[int8]uint64{-128: 3, -1: 3, 0: 1, 127: 1}, sizes)
}
