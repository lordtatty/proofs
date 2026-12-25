package float_test

import (
	"math"
	"math/rand/v2"
	"strconv"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/float"
	"github.com/lordtatty/proofs/internal/term"
)

// decimal is the text of the term x, a float's bits, to a number of places.
func decimal(f float.Format, x *term.Term, places int) (text string, isLost bool) {
	whole, digits, lost := f.Decimal(x, places)
	if lost.IsTrue() {
		return "", true
	}
	text = strconv.FormatUint(whole.Value(), 10)
	if places > 0 {
		text += "."
	}
	for _, d := range digits {
		text += strconv.FormatUint(d.Value(), 10)
	}
	return text, false
}

func TestDecimalsAreRoundedAsStrconvDoes(t *testing.T) {
	t.Parallel()
	check := func(x float64, places int) {
		text, isLost := decimal(float.Float64, bits64(x), places)
		require.Equal(t, !(math.Abs(x) < 1<<63), isLost, x)
		if !isLost {
			require.Equal(t, strconv.FormatFloat(math.Abs(x), 'f', places, 64), text, "%x to %d places", x, places)
		}
		small := float32(x)
		text, isLost = decimal(float.Float32, bits32(small), places)
		require.Equal(t, !(math.Abs(float64(small)) < 1<<63), isLost, small)
		if !isLost {
			require.Equal(t, strconv.FormatFloat(math.Abs(float64(small)), 'f', places, 32), text, "%x to %d places", small, places)
		}
	}
	some := awkward64()
	for places := range float.MostPlaces + 1 {
		unit := math.Pow10(-places)
		some = append(some, unit, unit/2, math.Nextafter(unit/2, 0), math.Nextafter(unit/2, 1), 1-unit/2, 10-unit/2, 0.125, 0.375, 2.675, 1.005)
	}
	for bits := 40; bits < 130; bits++ { // around each half of a fraction, and past them
		some = append(some, math.Ldexp(1, -bits), math.Ldexp(3, -bits), math.Ldexp(1<<53-1, -bits))
	}
	for _, x := range some {
		for places := range float.MostPlaces + 1 {
			check(x, places)
		}
	}
	r := rand.New(rand.NewPCG(1, 2))
	for range randomTries {
		check(math.Ldexp(1+r.Float64(), r.IntN(200)-130), r.IntN(float.MostPlaces+1))
		check(float64(r.IntN(1e6))/1000, r.IntN(4))
		check(float64(r.IntN(1<<20))/256, r.IntN(8))
	}
}
