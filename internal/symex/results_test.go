package symex_test

import "testing"

// Each function here is written twice: as source for symex to translate, and
// below as Go, to compare with.
const resultsSrc = `package p

func divide(a, b int8) (quotient, rest int8) { return a / b, a % b }

func DivMod(a, b int8) int8 {
	q, r := divide(a, b)
	return q*3 + r
}

func find(xs []int8, x int8) (int, bool) {
	for i, v := range xs {
		if v == x {
			return i, true
		}
	}
	return -1, false
}

func EarlyReturn(a, b int8) int8 {
	i, ok := find([]int8{a, 3, b, a + b}, 7)
	if !ok {
		return -5
	}
	return int8(i)
}

func swap(x, y int8) (int8, int8) { return y, x + y }

func SwapInLoop(a, b int8) int8 {
	for range 5 {
		a, b = swap(a, b)
	}
	return a
}

func halves(xs []int8) (left, right []int8, first *int8) {
	mid := len(xs) / 2
	return xs[:mid], xs[mid:], &xs[0]
}

func ResultsShareMemory(a, b int8) int8 {
	left, right, first := halves([]int8{a, b, 5, 6})
	*first = 9
	right[0] = left[0] + left[1]
	left = append(left, 1)
	return right[0] + int8(len(left))
}

func refuse(a int8) (int8, bool) {
	panic(a)
}

func NeverReturns(a, b int8) int8 {
	if a > b {
		return 1
	}
	x, _ := refuse(a)
	return x
}

func both(a, b int8) (int8, int8) { return a - b, a ^ b }

func passed(a, b int8) (int8, int8) { return both(b, a) }

func PassedOn(a, b int8) int8 {
	x, y := passed(a, b)
	_, z := passed(x, y)
	return x + 2*y + z
}

// end of source
`

func TestSeveralResultsMatchGo(t *testing.T) {
	t.Parallel()
	assertMatchesGo(t, build(t, resultsSrc), map[string]func(a, b int8) int8{
		"DivMod":             divMod,
		"EarlyReturn":        earlyReturn,
		"SwapInLoop":         swapInLoop,
		"ResultsShareMemory": resultsShareMemory,
		"NeverReturns":       neverReturns,
		"PassedOn":           passedOn,
		// more cases
	})
}

func divideGo(a, b int8) (quotient, rest int8) { return a / b, a % b }

func divMod(a, b int8) int8 {
	q, r := divideGo(a, b)
	return q*3 + r
}

func findGo(xs []int8, x int8) (int, bool) {
	for i, v := range xs {
		if v == x {
			return i, true
		}
	}
	return -1, false
}

func earlyReturn(a, b int8) int8 {
	i, ok := findGo([]int8{a, 3, b, a + b}, 7)
	if !ok {
		return -5
	}
	return int8(i)
}

func swapGo(x, y int8) (int8, int8) { return y, x + y }

func swapInLoop(a, b int8) int8 {
	for range 5 {
		a, b = swapGo(a, b)
	}
	return a
}

func halvesGo(xs []int8) (left, right []int8, first *int8) {
	mid := len(xs) / 2
	return xs[:mid], xs[mid:], &xs[0]
}

func resultsShareMemory(a, b int8) int8 {
	left, right, first := halvesGo([]int8{a, b, 5, 6})
	*first = 9
	right[0] = left[0] + left[1]
	left = append(left, 1)
	return right[0] + int8(len(left))
}

func refuseGo(a int8) (int8, bool) {
	panic(a)
}

func neverReturns(a, b int8) int8 {
	if a > b {
		return 1
	}
	x, _ := refuseGo(a)
	return x
}

func bothGo(a, b int8) (int8, int8) { return a - b, a ^ b }

func passedGo(a, b int8) (int8, int8) { return bothGo(b, a) }

func passedOn(a, b int8) int8 {
	x, y := passedGo(a, b)
	_, z := passedGo(x, y)
	return x + 2*y + z
}
