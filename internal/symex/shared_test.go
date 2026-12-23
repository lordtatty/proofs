package symex_test

import (
	"runtime/debug"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/symex"
)

// As in results_test.go, each function is written as source and as Go.
const sharedSrc = `package p

const stride = 7

type rate struct {
	percent int8
	on      bool
}

var (
	discount = 10
	greeting = "hello"
	primes   = [8]int8{2, 3, 5, 7, 5: 13}
	basic    = rate{percent: stride * 2, on: true}
	unset    int8
	combined = int8(discount) + primes[2]*2
	worked   = triangle(4)
)

func triangle(n int8) (sum int8) {
	for i := range n + 1 {
		sum += i
	}
	return sum
}

func PackageValues(a, b int8) int8 {
	n := primes[a&7] + int8(greeting[uint8(b)%5]) - int8(discount)
	if basic.on {
		n ^= basic.percent
	}
	for _, p := range primes {
		n += p
	}
	return n + unset + combined*worked
}

type fee struct {
	from, amount int8
	extra        []int8
}

var (
	allowed = []int8{3, 9, -4, 100}
	prices  = map[int8]int8{1: 10, 2: 25, 50: 7}
	names   = map[string]int8{"low": 1, "high": 2}
	fees    = []fee{{0, 1, nil}, {10, 2, []int8{5, 6}}, {from: 60, amount: 9}}
	gridShared    = [2][3]int8{{1, 2, 3}, {4, 5, 6}}
	rules   = map[string]func(int8) int8{"half": halved, "flip": func(x int8) int8 { return -x }}
	latest  = &fee{amount: 4}
	both    = append([]int8{1}, allowed...)
)

func halved(x int8) int8 { return x / 2 }

func isIn(list []int8, x int8) bool {
	for _, l := range list {
		if l == x {
			return true
		}
	}
	return false
}

func (f fee) total() (sum int8) {
	sum = f.amount
	for _, e := range f.extra {
		sum += e
	}
	return sum
}

func (f *fee) double() int8 { return f.amount * 2 }

func feeFor(a int8) (due int8) {
	for i := range fees {
		if a >= fees[i].from {
			due = fees[i].total()
		}
	}
	return due
}

func PackageTables(a, b int8) int8 {
	n := feeFor(a) ^ gridShared[b&1][uint8(a)%3]
	if isIn(allowed, a) {
		n++
	}
	if price, ok := prices[b]; ok {
		n += price
	}
	word := "low"
	if a > b {
		word = "high"
	}
	n += names[word] * int8(len(names))
	if rule := rules["flip"]; b < 0 {
		n = rule(n) + halved(n)
	}
	sum := int8(0)
	for _, p := range prices {
		sum += p
	}
	return n + latest.double() + sum + both[4]*allowed[a&3]
}

type table struct{ values []int8 }

var (
	small    = &table{values: []int8{4, 8}}
	Small    = small
	tables   = map[string]*table{"small": Small}
	position = 6
	pointer  = &position
)

func (t *table) at(i int8) int8 { return t.values[i&1] }

func LinkedVariables(a, b int8) int8 {
	return small.at(a) + Small.at(b)*tables["small"].at(1) + int8(*pointer+position)
}

const large = 5

var classes = [200]int8{0: 1, 1: 1, 2: 1, 3: large, 4: large, 64: 2, 65: 2, 66: 2, 67: 7, 128: 9, 199: -1}

func LargeTable(a, b int8) int8 {
	last := classes[199]
	n := classes[uint8(a)] // panics past the end
	for range 3 {
		n = classes[uint8(n+b)%200]
	}
	return n + last
}

var bands = []struct{ low, rate int8 }{{0, 5}, {10, 7}, {50, 9}, {90, 2}}

func TableOfStructs(a, b int8) int8 {
	band := &bands[a&3]
	return band.rate*2 + band.low + bands[b&3].rate
}

var steps2 = []fee{{from: 0, amount: 1}, {from: 20, amount: 6}, {from: 90, amount: -3}}

func stepFor(x int8) (*fee, bool) { return stepIn(steps2, x) }

func stepIn(list []fee, x int8) (found *fee, ok bool) {
	for i := range list {
		if x >= list[i].from {
			found = &list[i]
		}
	}
	return found, found != nil
}

func ReturnedEntries(a, b int8) int8 {
	f, ok := stepFor(a)
	if !ok {
		return b
	}
	return f.amount + b
}

// end of source
`

func TestPackageVariablesMatchGo(t *testing.T) {
	t.Parallel()
	assertMatchesGo(t, build(t, sharedSrc), map[string]func(a, b int8) int8{
		"PackageValues":   packageValues,
		"PackageTables":   packageTables,
		"LinkedVariables": linkedVariables,
		"LargeTable":      largeTable,
		"TableOfStructs":  tableOfStructs,
		"ReturnedEntries": returnedEntries,
		// more cases
	})
}

const stride = 7

type rate struct {
	percent int8
	on      bool
}

var (
	discount = 10
	greeting = "hello"
	primes   = [8]int8{2, 3, 5, 7, 5: 13}
	basic    = rate{percent: stride * 2, on: true}
	unset    int8
	combined = int8(discount) + primes[2]*2
	worked   = triangleGo(4)
)

func triangleGo(n int8) (sum int8) {
	for i := range n + 1 {
		sum += i
	}
	return sum
}

func packageValues(a, b int8) int8 {
	n := primes[a&7] + int8(greeting[uint8(b)%5]) - int8(discount)
	if basic.on {
		n ^= basic.percent
	}
	for _, p := range primes {
		n += p
	}
	return n + unset + combined*worked
}

type fee struct {
	from, amount int8
	extra        []int8
}

var (
	allowed    = []int8{3, 9, -4, 100}
	prices     = map[int8]int8{1: 10, 2: 25, 50: 7}
	names      = map[string]int8{"low": 1, "high": 2}
	fees       = []fee{{0, 1, nil}, {10, 2, []int8{5, 6}}, {from: 60, amount: 9}}
	gridShared = [2][3]int8{{1, 2, 3}, {4, 5, 6}}
	rules      = map[string]func(int8) int8{"halvedGo": halvedGo, "flip": func(x int8) int8 { return -x }}
	latest     = &fee{amount: 4}
	both       = append([]int8{1}, allowed...)
)

func halvedGo(x int8) int8 { return x / 2 }

func isInGo(list []int8, x int8) bool {
	for _, l := range list {
		if l == x {
			return true
		}
	}
	return false
}

func (f fee) total() (sum int8) {
	sum = f.amount
	for _, e := range f.extra {
		sum += e
	}
	return sum
}

func (f *fee) double() int8 { return f.amount * 2 }

func feeForGo(a int8) (due int8) {
	for i := range fees {
		if a >= fees[i].from {
			due = fees[i].total()
		}
	}
	return due
}

func packageTables(a, b int8) int8 {
	n := feeForGo(a) ^ gridShared[b&1][uint8(a)%3]
	if isInGo(allowed, a) {
		n++
	}
	if price, ok := prices[b]; ok {
		n += price
	}
	word := "low"
	if a > b {
		word = "high"
	}
	n += names[word] * int8(len(names))
	if rule := rules["flip"]; b < 0 {
		n = rule(n) + halvedGo(n)
	}
	sum := int8(0)
	for _, p := range prices {
		sum += p
	}
	return n + latest.double() + sum + both[4]*allowed[a&3]
}

type table struct{ values []int8 }

var (
	small    = &table{values: []int8{4, 8}}
	Small    = small
	tables   = map[string]*table{"small": Small}
	position = 6
	pointer  = &position
)

func (t *table) at(i int8) int8 { return t.values[i&1] }

func linkedVariables(a, b int8) int8 {
	return small.at(a) + Small.at(b)*tables["small"].at(1) + int8(*pointer+position)
}

const large = 5

var classes = [200]int8{0: 1, 1: 1, 2: 1, 3: large, 4: large, 64: 2, 65: 2, 66: 2, 67: 7, 128: 9, 199: -1}

func largeTable(a, b int8) int8 {
	last := classes[199]
	n := classes[uint8(a)] // panics past the end
	for range 3 {
		n = classes[uint8(n+b)%200]
	}
	return n + last
}

var bands = []struct{ low, rate int8 }{{0, 5}, {10, 7}, {50, 9}, {90, 2}}

func tableOfStructs(a, b int8) int8 {
	band := &bands[a&3]
	return band.rate*2 + band.low + bands[b&3].rate
}

func TestVariablesSetByCommentsCannotBeRead(t *testing.T) {
	pkg := build(t, `package p

import _ "embed"

//go:embed version.txt
var version string

func Unversioned(x int) bool { return version == "" }`)
	_, err := symex.Translate(pkg.Func("Unversioned"), symex.Options{})
	assert.ErrorContains(t, err, "package-level variable version, which may be set by something other than Go code")
}

var steps2 = []fee{{from: 0, amount: 1}, {from: 20, amount: 6}, {from: 90, amount: -3}}

func stepForGo(x int8) (*fee, bool) { return stepInGo(steps2, x) }

func stepInGo(list []fee, x int8) (found *fee, ok bool) {
	for i := range list {
		if x >= list[i].from {
			found = &list[i]
		}
	}
	return found, found != nil
}

func returnedEntries(a, b int8) int8 {
	f, ok := stepForGo(a)
	if !ok {
		return b
	}
	return f.amount + b
}

func TestFindsVariablesThatTheLinkerSets(t *testing.T) {
	settings := []debug.BuildSetting{{Key: "-ldflags", Value: "-s -X 'example.com/app/config.Mode=live'"}}

	assert.True(t, symex.SetByLinker("example.com/app/config.Mode", settings))
	assert.False(t, symex.SetByLinker("example.com/app/config.Mod", settings))
	assert.False(t, symex.SetByLinker("example.com/app/config.Mode", nil))
}
