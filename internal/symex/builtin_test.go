package symex_test

import "testing"

// As in results_test.go, each function is written as source and as Go.
const builtinSrc = `package p

func MinMax(a, b int8) int8 {
	return min(a, b, 20) - max(a, -3)*2
}

func MinMaxUnsigned(a, b int8) int8 {
	return int8(min(uint8(a), uint8(b))) ^ int8(max(uint8(a), uint8(b), 9))<<1
}

func MinMaxText(a, b int8) int8 {
	x, y := "hello"[:a&3], "help"[b&1:]
	return int8(len(min(x, y))) + 10*int8(len(max(x, "heb", y)))
}

func Cleared(a, b int8) int8 {
	xs := []int8{a, b, 3, 4}
	clear(xs[b&1 : 3])
	return xs[0] + 2*xs[1] + 3*xs[2] + 5*xs[3]
}

func ClearedNil(a, b int8) int8 {
	var none []string
	clear(none)
	words := []string{"ab", "c"}[:1]
	clear(words)
	return a + int8(len(none)+len(words[0])+len(words[:2][1]))
}

// end of source
`

func TestBuiltinsMatchGo(t *testing.T) {
	t.Parallel()
	assertMatchesGo(t, build(t, builtinSrc), map[string]func(a, b int8) int8{
		"MinMax":         minMax,
		"MinMaxUnsigned": minMaxUnsigned,
		"MinMaxText":     minMaxText,
		"Cleared":        cleared,
		"ClearedNil":     clearedNil,
		// more cases
	})
}

func minMax(a, b int8) int8 {
	return min(a, b, 20) - max(a, -3)*2
}

func minMaxUnsigned(a, b int8) int8 {
	return int8(min(uint8(a), uint8(b))) ^ int8(max(uint8(a), uint8(b), 9))<<1
}

func minMaxText(a, b int8) int8 {
	x, y := "hello"[:a&3], "help"[b&1:]
	return int8(len(min(x, y))) + 10*int8(len(max(x, "heb", y)))
}

func cleared(a, b int8) int8 {
	xs := []int8{a, b, 3, 4}
	clear(xs[b&1 : 3])
	return xs[0] + 2*xs[1] + 3*xs[2] + 5*xs[3]
}

func clearedNil(a, b int8) int8 {
	var none []string
	clear(none)
	words := []string{"ab", "c"}[:1]
	clear(words)
	return a + int8(len(none)+len(words[0])+len(words[:2][1]))
}
