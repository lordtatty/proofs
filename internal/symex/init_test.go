package symex_test

import (
	"strings"
	"testing"
)

const filledInSrc = `package p

var (
	isVowel  [128]bool
	vowels   int8
	doubled  [8]int8
	halved   [16]int8
	greeting = "hi"
	limits   struct{ low, high int8 }
)

func init() {
	for _, c := range "aeiou" {
		isVowel[c] = true
	}
	limits.low = -3
}

func init() {
	for i := range doubled {
		doubled[i] = int8(2 * i)
		halved[doubled[i]] = int8(i) // set along with doubled
	}
	for c := range isVowel {
		if isVowel[c] {
			vowels++
		}
	}
	greeting += "!"
	limits.high = limits.low + 10
}

func IsVowel(a, b int8) int8 {
	if isVowel[a&127] {
		return vowels
	}
	return 0
}

func Halved(a, b int8) int8 { return halved[a&15] + doubled[b&7] }

func Greets(a, b int8) int8 {
	if greeting == "hi!" {
		return limits.low
	}
	return limits.high
}
`

func TestVariablesSetInInitHoldWhatItLeavesThere(t *testing.T) {
	t.Parallel()
	assertMatchesGo(t, build(t, filledInSrc), map[string]func(a, b int8) int8{
		"IsVowel": func(a, _ int8) int8 {
			if strings.ContainsRune("aeiou", rune(a&127)) {
				return 5
			}
			return 0
		},
		"Halved": func(a, b int8) int8 {
			if a%2 == 0 {
				return (a&15)/2 + 2*(b&7)
			}
			return 2 * (b & 7)
		},
		"Greets": func(int8, int8) int8 { return -3 },
	})
}
