package symex_test

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
)

func TestSumOfAProductIsPastALimitIfItMayRoundOnce(t *testing.T) {
	pkg := build(t, `package p

func Product(x, y, z float64) bool { return x*y+z > 0 }

func Negated(x, y, z float64) bool { return z-(-(x*y)) > 0 }

func times(x, y float64) float64 { return x * y }

func Elsewhere(x, y, z float64) bool { return z+times(x, y) > 0 }

func Sometimes(x, y, z float64) bool {
	sum := z
	if x > y {
		sum = x * y
	}
	return sum-z > 0
}

func Halved(x, y, z float64) bool { return x*y/2+z > 0 }

func Sum(x, y, z float64) bool { return x+y+z > 0 }`)
	limits := func(mayFuse bool) map[string]int {
		found := map[string]int{}
		for _, name := range []string{"Product", "Negated", "Elsewhere", "Sometimes", "Halved", "Sum"} {
			tr, err := symex.Translate(pkg.Func(name), symex.Options{MayFuse: mayFuse})
			require.NoError(t, err)
			found[name] = len(tr.Limits)
		}
		return found
	}
	assert.Equal(t, map[string]int{"Product": 1, "Negated": 1, "Elsewhere": 1, "Sometimes": 1, "Halved": 0, "Sum": 0}, limits(true))
	assert.Equal(t, map[string]int{"Product": 0, "Negated": 0, "Elsewhere": 0, "Sometimes": 0, "Halved": 0, "Sum": 0}, limits(false))
}
