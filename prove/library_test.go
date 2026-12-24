package prove_test

import (
	"bytes"
	"errors"
	"slices"
	"strconv"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

// texts are for running a rule on what the standard library really does. A
// proof only shows what this package thinks it does.
var texts = []string{
	"", "a", ",", "ab", "a,b", ",,", ",a,", "aab", "abab", "aa,aa", "ba", "é", "aé,", "日本", "\xff", "a\xe9b", "\xe6\x97", "AbC", "ÀÉ", " x ", "12", "-7", "+0", "9x",
}

// holdsForText proves rule for every text up to a length, and runs it on texts.
func holdsForText(t *testing.T, rule func(string) bool, prove func(testing.TB)) {
	t.Helper()
	r := newRecorder(t)
	prove(r)
	assert.Len(t, r.logs, 1)
	assert.Empty(t, r.errors)
	for _, text := range texts {
		assert.True(t, rule(text), "%q", text)
	}
}

func compares(a, b string) bool {
	want := 0
	if a < b {
		want = -1
	} else if a > b {
		want = 1
	}
	return strings.Compare(a, b) == want && bytes.Compare([]byte(a), []byte(b)) == want
}

func TestComparingText(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, compares, prove.MaxLength(3))
	prove.ForAll(r, func(a, b string) { prove.Check(strings.Compare(a, b) != 1) }, prove.MaxLength(2))
	prove.ForAll(r, func(names []string) {
		slices.SortFunc(names, strings.Compare)
		prove.Check(slices.IsSorted(names))
	}, prove.MaxLength(2))
	prove.ForAll(r, func(b []byte) { prove.Check(bytes.Compare(b, nil) >= 0) }, prove.MaxLength(2))
	assert.Equal(t, []string{"proved for all inputs up to length 3", "proved for all inputs up to length 2", "proved for all inputs up to length 2"}, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "strings.Compare(a, b) is 1")
	}
	for _, a := range texts {
		for _, b := range texts {
			assert.True(t, compares(a, b), "%q and %q", a, b)
		}
	}
}

func indexOf(s, sub string) int {
	for i := 0; i+len(sub) <= len(s); i++ {
		if s[i:i+len(sub)] == sub {
			return i
		}
	}
	return -1
}

func searches(s string) bool {
	return strings.Index(s, "ab") == indexOf(s, "ab") && strings.IndexByte(s, 'b') == indexOf(s, "b") &&
		strings.Contains(s, ",") == (indexOf(s, ",") >= 0) && strings.Contains(s, "") &&
		bytes.Index([]byte(s), []byte("aa")) == indexOf(s, "aa") && bytes.IndexByte([]byte(s), 'a') == indexOf(s, "a")
}

func TestSearchingText(t *testing.T) {
	holdsForText(t, searches, func(r testing.TB) { prove.ForAll(r, searches, prove.MaxLength(4)) })
}

func searchesForAny(s, sub string) bool { return strings.Index(s, sub) == indexOf(s, sub) }

func TestSearchingForAnyText(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, searchesForAny, prove.MaxLength(3))
	assert.Equal(t, []string{"proved for all inputs up to length 3"}, r.logs)
	assert.Empty(t, r.errors)
	for _, s := range texts {
		for _, sub := range texts {
			assert.True(t, searchesForAny(s, sub), "%q in %q", sub, s)
		}
	}
}

func countsAndSplits(s string) bool {
	commas := 0
	for i := range len(s) {
		if s[i] == ',' {
			commas++
		}
	}
	parts := strings.Split(s, ",")
	left, right, found := strings.Cut(s, ",")
	return strings.Count(s, ",") == commas && len(parts) == commas+1 && parts[0] == left &&
		found == (commas > 0) && (!found || left+","+right == s) && !strings.Contains(parts[commas], ",")
}

func TestCountingAndSplittingText(t *testing.T) {
	holdsForText(t, countsAndSplits, func(r testing.TB) { prove.ForAll(r, countsAndSplits, prove.MaxLength(3)) })
}

func builds(s string) bool {
	var b strings.Builder
	b.Grow(len(s))
	for i := range len(s) {
		if err := b.WriteByte(s[i]); err != nil {
			return false
		}
	}
	before := b.String()
	n, _ := b.WriteString("é")
	b.WriteRune('é')
	b.Write([]byte{'!'})
	built := b.String()
	size := b.Len()
	b.Reset()
	return before == s && built == s+"éé!" && size == len(s)+5 && n == 2 && b.String() == "" && b.Len() == 0
}

func TestBuildingText(t *testing.T) {
	holdsForText(t, builds, func(r testing.TB) { prove.ForAll(r, builds, prove.MaxLength(3)) })
}

func TestBuilderPanicsAsInGo(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(s string) bool {
		var b strings.Builder
		b.WriteString(s)
		c := b
		c.WriteString(s)
		return true
	}, prove.MaxLength(2))
	prove.ForAll(r, func(n int) bool {
		var b strings.Builder
		b.Grow(n)
		return true
	})
	prove.ForAll(r, func(s string) bool {
		var b strings.Builder
		b.WriteString(s)
		return b.Cap() == len(s)
	}, prove.MaxLength(2))
	prove.ForAll(r, func(n int) bool {
		prove.Given(n >= 0)
		var b strings.Builder
		b.Grow(n) // may ask for more memory than there is
		return true
	})
	prove.ForAll(r, func(none bool) bool {
		b := &strings.Builder{}
		if none {
			b = nil
		}
		return b.String() == ""
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 5) {
		assert.Contains(t, r.errors[3], "strings.Builder grows by more than 1 GB")
		assert.Contains(t, r.errors[4], "panics with none = true: nil pointer dereference")
		assert.Contains(t, r.errors[0], "strings: illegal use of non-zero Builder copied by value")
		assert.Contains(t, r.errors[1], "strings.Builder.Grow: negative count")
		assert.Contains(t, r.errors[2], "the result depends on how much spare capacity a strings.Builder has, which Go doesn't promise")
	}
}

func roomFor(s string) bool {
	var b strings.Builder
	empty := b.Cap()
	b.Grow(len(s))
	grown := b.Cap()
	b.WriteString(s)
	written := b.Cap()
	b.Reset()
	return empty == 0 && (grown > 0) == (s != "") && written >= len(s) && b.Cap() == 0
}

func TestBuilderHasRoomForWhatItHolds(t *testing.T) {
	holdsForText(t, roomFor, func(r testing.TB) { prove.ForAll(r, roomFor, prove.MaxLength(2)) })
}

func lowers(s string) bool {
	low := strings.ToLower(s)
	if strings.ContainsFunc(s, func(r rune) bool { return r >= 0x80 }) {
		return true
	}
	for i := range len(s) {
		c := s[i]
		if c >= 'A' && c <= 'Z' {
			c += 'a' - 'A'
		}
		if low[i] != c {
			return false
		}
	}
	return len(low) == len(s)
}

func TestLowerCaseText(t *testing.T) {
	holdsForText(t, lowers, func(r testing.TB) { prove.ForAll(r, lowers, prove.MaxLength(2)) })
}

func joins(s string) bool {
	return strings.Join(strings.Split(s, ","), ",") == s && strings.Join([]string{s, "x", s}, "--") == s+"--x--"+s &&
		strings.Clone(s) == s && strings.ReplaceAll(s, ",", "") == strings.Join(strings.Split(s, ","), "")
}

func TestJoiningText(t *testing.T) {
	t.Parallel()
	holdsForText(t, joins, func(r testing.TB) { prove.ForAll(r, joins, prove.MaxLength(3)) })
}

func runesOf(s string) bool {
	runes, i := []rune(s), 0
	for _, r := range s {
		if i >= len(runes) || runes[i] != r {
			return false
		}
		i++
	}
	return len(runes) == i && (string(runes) == s) == utf8.ValidString(s) && (s == "" || string(runes[0]) == string(runes[:1]))
}

func TestTextAsRunes(t *testing.T) {
	holdsForText(t, runesOf, func(r testing.TB) { prove.ForAll(r, runesOf, prove.MaxLength(4)) })
}

func encodes(r rune) bool { return string(r) == string(utf8.AppendRune(nil, r)) }

func TestRuneAsText(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, encodes)
	prove.ForAll(r, func(n uint64) bool { return string(rune(n)) == "a" || n != 'a' })
	assert.Equal(t, []string{"proved for all inputs", "proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
	for _, char := range []rune{-1, 0, 'a', 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF, 0x110000} {
		assert.True(t, encodes(char), "%x", char)
	}
}

func reads(s string) bool {
	n, err := strconv.Atoi(s)
	digits, sign := s, 1
	if s != "" && (s[0] == '-' || s[0] == '+') {
		digits = s[1:]
		if s[0] == '-' {
			sign = -1
		}
	}
	want := 0
	for i := range len(digits) {
		if digits[i] < '0' || digits[i] > '9' {
			return err != nil && n == 0
		}
		want = want*10 + int(digits[i]-'0')
	}
	if digits == "" {
		return errors.Is(err, strconv.ErrSyntax) && n == 0
	}
	return err == nil && n == want*sign
}

func TestReadingNumbers(t *testing.T) {
	t.Parallel()
	holdsForText(t, reads, func(r testing.TB) { prove.ForAll(r, reads, prove.MaxLength(4)) })
}

func repeats(s string) bool {
	twice := strings.Repeat(s, 2)
	return twice == s+s && strings.Repeat("*", len(s)) == strings.Map(func(rune) rune { return '*' }, string(make([]byte, len(s)))) &&
		strings.Repeat(s, 0) == ""
}

func TestRepeatingText(t *testing.T) {
	holdsForText(t, repeats, func(r testing.TB) { prove.ForAll(r, repeats, prove.MaxLength(3)) })
	r := newRecorder(t)
	prove.ForAll(r, func(n int8) bool {
		prove.Given(n < 3)
		return len(strings.Repeat("ab", int(n))) == 2*int(n)
	})
	prove.ForAll(r, func(n int8) bool { return len(strings.Repeat("ab", int(n&127))) == 2*int(n&127) })
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 2) {
		assert.Contains(t, r.errors[0], "strings: negative Repeat count")
		assert.Contains(t, r.errors[1], "strings.Repeat repeats more than 16 times")
	}
}

const digits = "0123456789abcdef"

func TestPartsOfFixedTextForLongInputsAreNotRuledOutByGiven(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(s string) bool {
		prove.Given(s == "" || strings.Count(digits[:len(s)&15], "b") == 1)
		return s == "" // wrong for text of 12 bytes
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "string s may have more than 8 bytes")
	}
}

func TestReadingPastTheEndOfAConstantStringIsReportedAsAPanic(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool {
		s := "k"
		return len(append([]byte{1}, s[2:]...)) == 0
	})
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "slice bounds out of range")
	}
}
