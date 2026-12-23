package symex_test

import (
	"fmt"
	"reflect"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// goTimes are times made by Go in many ways, by name.
func goTimes() map[string]time.Time {
	now, zone := time.Now(), time.FixedZone("here", 3600)
	return map[string]time.Time{
		"zero":                    {},
		"now":                     now,
		"now in UTC":              now.UTC(),
		"now without the reading": now.Round(0),
		"now in another zone":     now.In(zone),
		"now moved by an hour":    now.Add(time.Hour),
		"now moved by centuries":  now.Add(1<<63 - 1),
		"now moved to before":     now.Add(-1 << 63),
		"1970":                    time.Unix(0, 0),
		"before 1970":             time.Unix(-5, 1),
		"the end of 1884":         time.Date(1884, 12, 31, 23, 59, 59, 999_999_999, time.UTC),
		"1885":                    time.Date(1885, 1, 1, 0, 0, 0, 0, time.UTC),
		"2157":                    time.Date(2157, 3, 17, 0, 0, 0, 0, zone),
		"far off":                 time.Date(9999, 12, 31, 23, 59, 59, 999_999_999, time.Local),
		"before year 1":           time.Date(-1000, 1, 1, 0, 0, 0, 0, time.UTC),
		"the last there is":       time.Unix(1<<63-1, 999_999_999),
		"the first there is":      time.Unix(-1<<63, 0),
	}
}

// isTime is when in, which describes a time.Time, is t in some time zone.
func isTime(in symex.Input, t time.Time) *term.Term {
	v := reflect.ValueOf(t)
	return term.And(
		term.Eq(in.Parts[0].Var, term.Const(term.BV(64), v.FieldByName("wall").Uint())),
		term.Eq(in.Parts[1].Var, term.Int(64, v.FieldByName("ext").Int())))
}

const timeSource = `package p

import "time"

func Any(t time.Time) bool { return true }
func IsNow(t time.Time) bool { return time.Now() == t }
`

func possible(t *testing.T, conds ...*term.Term) bool {
	t.Helper()
	_, found, err := solve.Simplest(time.Now().Add(time.Minute), nil, conds...)
	require.NoError(t, err)
	return found
}

func TestEveryTimeThatGoMakesIsAPossibleInput(t *testing.T) {
	tr := translate(t, build(t, timeSource), "Any")
	for name, made := range goTimes() {
		t.Run(name, func(t *testing.T) {
			assert.True(t, possible(t, tr.Assumptions, isTime(tr.Params[0], made)), "%v", made)
		})
	}
}

func TestNowMayBeAnyTimeThatGoMakes(t *testing.T) {
	tr := translate(t, build(t, timeSource), "IsNow")
	first := time.Date(1885, 1, 1, 0, 0, 0, 0, time.UTC)
	for name, made := range goTimes() {
		t.Run(name, func(t *testing.T) {
			got := possible(t, tr.Assumptions, tr.Result, isTime(tr.Params[0], made))
			assert.Equal(t, !made.Before(first), got, "%v", made)
		})
	}
}

// Go's own code relies on this too.
func TestATimeNeverHasMoreThanASecondOfNanoseconds(t *testing.T) {
	tr := translate(t, build(t, timeSource), "Any")
	nanoseconds := func(wall uint64) *term.Term { return term.Eq(tr.Params[0].Parts[0].Var, term.Const(term.BV(64), wall)) }
	for wall, want := range map[uint64]bool{999_999_999: true, 1_000_000_000: false, 1 << 40: false, 1<<63 | 1<<40: true, 1<<63 | 1_000_000_000: false} {
		t.Run(fmt.Sprintf("%#x", wall), func(t *testing.T) {
			assert.Equal(t, want, possible(t, tr.Assumptions, nanoseconds(wall)))
		})
	}
}
