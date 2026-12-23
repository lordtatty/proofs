package symex_test

import (
	"testing"
)

// As in results_test.go, each function is written as source and as Go.
const mapsSrc = `package p

type spot struct{ x, y int8 }

func ReadAndWrite(a, b int8) int8 {
	m := map[int8]int8{1: 10, a: 20}
	m[b] += 5
	spots := make(map[spot]string)
	spots[spot{a, b}] = "first"
	spots[spot{b, a}] = "second"
	v, ok := m[b+1]
	if !ok && v != 0 {
		return -99
	}
	if a > 50 {
		delete(m, 1)
		delete(m, 77)
	}
	n := int8(len(m))*16 + m[1] ^ m[a] ^ m[b] ^ v
	if spots[spot{a, b}] == "first" {
		n ^= 64
	}
	if a < -50 {
		clear(m)
	}
	return n + int8(len(m)) + int8(len(spots))
}

type stock struct{ counts map[int8]int8 }

func pickMap(a int8, x, y map[int8]int8) map[int8]int8 {
	if a > 0 {
		return x
	}
	if a > -50 {
		return y
	}
	return nil
}

func NilAndShared(a, b int8) int8 {
	var none map[int8]int8
	n := none[a] + int8(len(none))
	delete(none, a)
	clear(none)
	if none != nil {
		return -1
	}
	x, y := map[int8]int8{b: 1}, map[int8]int8{3: 2, 4: 3}
	s := stock{pickMap(a, x, y)}
	if b > 100 {
		s.counts[b] = 1 // panics if nil
	}
	if s.counts != nil {
		s.counts[b] += 7
		delete(s.counts, 4)
	}
	alias := s.counts
	if a == 5 {
		clear(alias)
	}
	return n + x[b]*3 + y[b]*5 + y[3] + int8(len(x))*7 + int8(len(y))*11 + int8(len(s.counts))
}

func Ranged(a, b int8) int8 {
	m := map[int8]int8{a: 1}
	m[b], m[5] = 2, 3
	if a > 90 {
		delete(m, b)
	}
	keys, sum, count := int8(0), int8(0), int8(0)
	for k, v := range m {
		keys ^= k
		sum += v
		count++
		for range m {
			sum++
		}
	}
	for k := range m {
		if k < 0 {
			delete(m, k)
		}
	}
	var none map[int8]int8
	for range none {
		return -1
	}
	return keys ^ sum ^ count*16 ^ int8(len(m))
}

func HoldsSlices(a, b int8) int8 {
	groups := map[int8][]int8{}
	for _, x := range [3]int8{a, b, 7} {
		groups[x&1] = append(groups[x&1], x)
	}
	nested := map[int8]map[int8]int8{1: {a: 1}}
	nested[1][b] += 2
	n := int8(len(groups[0]))*16 + int8(len(groups[1]))
	for _, x := range groups[1] {
		n ^= x
	}
	return n + nested[1][a]*5 + nested[2][a]
}

func GrowsWhileRanged(a, b int8) int8 {
	m := map[int8]int8{a: 1}
	rounds, seen := 0, int8(0)
	for k := range m {
		rounds++
		if rounds == 1 {
			seen = k
			delete(m, a)
			m[b] = 2
			m[a] = 3
		}
		if rounds == 3 {
			break
		}
	}
	return seen + int8(len(m))*4 + m[a] + m[b]
}

func Emptied(a, b int8) int8 {
	m := map[int8]int8{1: 10, a: 20}
	if b > 0 {
		clear(m)
		m[2] = 5
	}
	n := m[1] + m[a]*2
	for range m {
		n++
	}
	return n
}

// end of source
`

func TestMapsMatchGo(t *testing.T) {
	t.Parallel()
	assertMatchesGo(t, build(t, mapsSrc), map[string]func(a, b int8) int8{
		"ReadAndWrite":     readAndWrite,
		"NilAndShared":     nilAndShared,
		"Ranged":           ranged,
		"HoldsSlices":      holdsSlices,
		"GrowsWhileRanged": growsWhileRanged,
		"Emptied":          emptied,
		// more cases
	})
}

type spot struct{ x, y int8 }

func readAndWrite(a, b int8) int8 {
	m := map[int8]int8{1: 10, a: 20}
	m[b] += 5
	spots := make(map[spot]string)
	spots[spot{a, b}] = "first"
	spots[spot{b, a}] = "second"
	v, ok := m[b+1]
	if !ok && v != 0 {
		return -99
	}
	if a > 50 {
		delete(m, 1)
		delete(m, 77)
	}
	n := int8(len(m))*16 + m[1] ^ m[a] ^ m[b] ^ v
	if spots[spot{a, b}] == "first" {
		n ^= 64
	}
	if a < -50 {
		clear(m)
	}
	return n + int8(len(m)) + int8(len(spots))
}

type stock struct{ counts map[int8]int8 }

func pickMapGo(a int8, x, y map[int8]int8) map[int8]int8 {
	if a > 0 {
		return x
	}
	if a > -50 {
		return y
	}
	return nil
}

func nilAndShared(a, b int8) int8 {
	var none map[int8]int8
	n := none[a] + int8(len(none))
	delete(none, a)
	clear(none)
	if none != nil {
		return -1
	}
	x, y := map[int8]int8{b: 1}, map[int8]int8{3: 2, 4: 3}
	s := stock{pickMapGo(a, x, y)}
	if b > 100 {
		s.counts[b] = 1 // panics if nil
	}
	if s.counts != nil {
		s.counts[b] += 7
		delete(s.counts, 4)
	}
	alias := s.counts
	if a == 5 {
		clear(alias)
	}
	return n + x[b]*3 + y[b]*5 + y[3] + int8(len(x))*7 + int8(len(y))*11 + int8(len(s.counts))
}

func ranged(a, b int8) int8 {
	m := map[int8]int8{a: 1}
	m[b], m[5] = 2, 3
	if a > 90 {
		delete(m, b)
	}
	keys, sum, count := int8(0), int8(0), int8(0)
	for k, v := range m {
		keys ^= k
		sum += v
		count++
		for range m {
			sum++
		}
	}
	for k := range m {
		if k < 0 {
			delete(m, k)
		}
	}
	var none map[int8]int8
	for range none {
		return -1
	}
	return keys ^ sum ^ count*16 ^ int8(len(m))
}

func holdsSlices(a, b int8) int8 {
	groups := map[int8][]int8{}
	for _, x := range [3]int8{a, b, 7} {
		groups[x&1] = append(groups[x&1], x)
	}
	nested := map[int8]map[int8]int8{1: {a: 1}}
	nested[1][b] += 2
	n := int8(len(groups[0]))*16 + int8(len(groups[1]))
	for _, x := range groups[1] {
		n ^= x
	}
	return n + nested[1][a]*5 + nested[2][a]
}

func growsWhileRanged(a, b int8) int8 {
	m := map[int8]int8{a: 1}
	rounds, seen := 0, int8(0)
	for k := range m {
		rounds++
		if rounds == 1 {
			seen = k
			delete(m, a)
			m[b] = 2
			m[a] = 3
		}
		if rounds == 3 {
			break
		}
	}
	return seen + int8(len(m))*4 + m[a] + m[b]
}

func emptied(a, b int8) int8 {
	m := map[int8]int8{1: 10, a: 20}
	if b > 0 {
		clear(m)
		m[2] = 5
	}
	n := m[1] + m[a]*2
	for range m {
		n++
	}
	return n
}
