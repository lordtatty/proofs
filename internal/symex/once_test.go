package symex_test

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
)

func TestVariablesThatOnceSetsHoldThat(t *testing.T) {
	t.Parallel()
	pkg := build(t, `package p

import (
	"regexp"
	"sync"
)

var (
	digitsOnce sync.Once
	digits     *regexp.Regexp

	vowelsOnce sync.Once
	isVowel    [128]bool
	vowels     int8
	first      string

	suffixOnce sync.Once
	suffix     string
	letters    = regexp.MustCompile("abc")
)

func onlyDigits() *regexp.Regexp {
	digitsOnce.Do(func() { digits = regexp.MustCompile("^" + "[0-9]+$") })
	return digits
}

func Digits(a, b int8) int8 {
	if onlyDigits().MatchString(string([]byte{byte(a), byte(b)})) && onlyDigits() == onlyDigits() {
		return 1
	}
	return 0
}

func Suffix(a, b int8) int8 {
	suffixOnce.Do(func() { suffix = letters.String()[1:] })
	if suffix == "bc" {
		return 1
	}
	return 0
}

func Vowels(a, b int8) int8 {
	vowelsOnce.Do(func() {
		for i, c := range "aeiou" {
			if i == 0 {
				first = string(c)
			}
			isVowel[c] = true
			vowels++
		}
	})
	if a < 0 || !isVowel[a] || first != "a" {
		return 0
	}
	return vowels
}
`)
	isDigit := func(b int8) bool { return b >= '0' && b <= '9' }
	assertMatchesGo(t, pkg, map[string]func(a, b int8) int8{
		"Digits": func(a, b int8) int8 {
			if isDigit(a) && isDigit(b) {
				return 1
			}
			return 0
		},
		"Suffix": func(int8, int8) int8 { return 1 },
		"Vowels": func(a, _ int8) int8 {
			if a > 0 && strings.ContainsRune("aeiou", rune(a)) {
				return 5
			}
			return 0
		},
	})
}

func TestVariablesThatMayNotHoldWhatOnceSets(t *testing.T) {
	t.Parallel()
	for name, src := range map[string]string{
		"the Once starts again": `
			func F(x int8) int { once.Do(func() { v = 1 }); return v }
			func again() { once = sync.Once{} }`,
		"there are two calls to Do": `
			func F(x int8) int { once.Do(func() { v = 1 }); once.Do(func() { w = 2 }); return w }`,
		"it is read before": `
			func F(x int8) int { was := v; once.Do(func() { v = 1 }); return was }`,
		"it is read before, in an earlier round": `
			func F(x int8) int {
				sum := 0
				for range 2 {
					sum += v
					once.Do(func() { v = 1 })
				}
				return sum
			}`,
		"it is read elsewhere": `
			func F(x int8) int { return v }
			func set() { once.Do(func() { v = 1 }) }`,
		"it is read in another function": `
			func F(x int8) int { get := func() int { return v }; was := get(); once.Do(func() { v = 1 }); return was }`,
		"Do may not be called": `
			func F(x int8) int {
				if x > 0 {
					once.Do(func() { v = 1 })
				}
				return v
			}`,
		"Do is called last": `
			func F(x int8) int { defer once.Do(func() { v = 1 }); return v }`,
		"it depends on who is first": `
			func F(x int8) int { once.Do(func() { v = int(x) }); return v }`,
		"something else sets it too": `
			func F(x int8) int { once.Do(func() { v = 1 }); return v }
			func other() { v = 2 }`,
		"it isn't always set, and has another first value": `
			var u = 7
			func F(x int8) int { once.Do(func() { u++ }); return u }`,
		"a pointer changes it": `
			func F(x int8) int { once.Do(func() { v = 1 }); p := &v; *p++; return v }`,
		"setting it panics": `
			func F(x int8) int { once.Do(func() { v = 1; panic("no") }); return v }`,
		"setting it may never end": `
			func F(x int8) int { once.Do(func() { for { v++ } }); return v }`,
		"a function made along with it changes it": `
			var change func()
			func F(x int8) int { once.Do(func() { v = 1; change = func() { v = 2 } }); return v }`,
		"a function inside sets it": `
			func F(x int8) int { once.Do(func() { func() { v = 1 }() }); return v }`,
		"it waits for itself": `
			func F(x int8) int { once.Do(func() { v = F(x) + 1 }); return v }
			func G() int { return F(1) }`,
		"it waits for itself, with no inputs": `
			func F(x int8) int { return get() }
			func get() int { once.Do(func() { v = get() + 1 }); return v }`,
		"it depends on what changes": `
			var count int
			func next() int { count++; return count }
			func F(x int8) int { once.Do(func() { v = next() }); return v }`,
		"it also changes something else": `
			var count int
			func F(x int8) int { count = 5; once.Do(func() { v = 1; count = 0 }); return v + count }`,
		"it changes something else by way of a function": `
			var count int
			func reset() { count = 0 }
			func F(x int8) int { once.Do(func() { v = 1; reset() }); return v }`,
		"it reads another that something sets earlier": `
			func F(x int8) int { once.Do(func() { v = w + 1; w = 1 }); return v }
			func early() { w = 7 }`,
		"init may need it before it fills in what that reads": `
			var table [4]int
			func get() int { once.Do(func() { v = table[1] }); return v }
			func init() { w = get() }
			func init() { table[1] = 7 }
			func F(x int8) int { return get() }`,
		"another first value may need it first, by way of a method": `
			type getter struct{}
			func (getter) Get() int { return F(0) }
			var g interface{ Get() int } = getter{}
			var early = g.Get()
			var late = regexp.QuoteMeta("a")
			func F(x int8) int { once.Do(func() { v = len(late) }); return v }`,
		"another first value may need it first, by way of another package": `
			type getter struct{}
			func (getter) Get() int { return F(0) }
			var g interface{ Get() int } = getter{}
			var early = regexp.MustCompile("a").ReplaceAllStringFunc("a", func(string) string { return string(rune(g.Get())) })
			var names = [2]string{"a", "b"}
			func F(x int8) int { once.Do(func() { v = len(names[1]) }); return v }`,
		"the expression is changed": `
			var re *regexp.Regexp
			func get() *regexp.Regexp { once.Do(func() { re = regexp.MustCompile("a|ab") }); return re }
			func F(x int8) int { return len(get().FindString("ab")) }
			func longest() { get().Longest() }`,
		"it is another's Once": `
			type holder struct { once sync.Once }
			var h holder
			func F(x int8) int { h.once.Do(func() { v = 1 }); return v }`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			pkg := build(t, "package p\n\nimport (\n\t\"regexp\"\n\t\"sync\"\n)\n\nvar (\n\tonce sync.Once\n\tv, w int\n\t_ = regexp.QuoteMeta\n)\n"+src)
			_, err := symex.Translate(pkg.Func("F"), symex.Options{MaxLength: 3})
			var unsupported *symex.UnsupportedError
			require.ErrorAs(t, err, &unsupported)
			assert.NotContains(t, err.Error(), "internal error")
			t.Log(err)
		})
	}
}

func TestSyncOnceThatRunsHalfwayThroughInit(t *testing.T) {
	t.Parallel()
	pkg := buildWithSource(t, `package p

import "sync"

var (
	once  sync.Once
	table [4]int
	v     int
)

func init() {
	table[1] = 4
	F()
	table[1] = 7
}

func F() int {
	once.Do(func() { v = table[1] })
	return v
}
`)
	_, err := symex.Translate(pkg.Func("F"), symex.Options{})
	require.ErrorContains(t, err, "package-level variable v, whose first value reads table before it is set")
}

func TestAppendingToASharedSliceCopiesItIfItIsFull(t *testing.T) {
	t.Parallel()
	pkg := build(t, `package p

var (
	few  = []int8{1, 2}
	more = append(few, 3)
)

func F(a, b int8) int8 {
	own := append(few, a)
	return append(few, b)[2] + own[2] + few[1] + more[2]
}
`)
	assertMatchesGo(t, pkg, map[string]func(a, b int8) int8{"F": func(a, b int8) int8 { return b + a + 5 }})
	for name, src := range map[string]string{
		"it has room": `
			var few = make([]int8, 2, 4)
			func F(a, b int8) int8 { own := append(few, a); _ = append(few, b); return own[2] }`,
		"a part of it has room": `
			var few = []int8{1, 2}
			func F(a, b int8) int8 { _ = append(few[:1], a); return few[1] }`,
		"there may be nothing to add": `
			var few = []int8{1, 2}
			func F(a, b int8) int8 { append(few, []int8{a}[:b&1]...)[0] = 9; return few[0] }`,
		"it may be another slice": `
			var few = []int8{1, 2}
			func F(a, b int8) int8 {
				s := few
				if a > 0 {
					s = few[:1]
				}
				_ = append(s, a)
				return few[1]
			}`,
	} {
		t.Run(name, func(t *testing.T) {
			_, err := symex.Translate(build(t, "package p\n"+src).Func("F"), symex.Options{MaxLength: 3})
			assert.ErrorContains(t, err, "package-level variable few, which other code may change")
		})
	}
}
