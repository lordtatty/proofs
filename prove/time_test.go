package prove_test

import (
	"errors"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type visit struct {
	Name string
	Paid bool
	Left *time.Time
}

var errUnpaid = errors.New("unpaid")

func leave(v visit) (visit, error) {
	if !v.Paid {
		return v, errUnpaid
	}
	now := time.Now()
	v.Left = &now
	return v, nil
}

// leaveUnchecked is leave, but it forgets to check.
func leaveUnchecked(v visit) visit {
	now := time.Now()
	v.Left = &now
	return v
}

func isSame(a, b time.Time) bool { return a == b } //nolint:staticcheck // Equal ignores the zone

// opening is a time that never changes once the program has started.
var opening = time.Unix(1_000_000, 0)

func TestRulesAboutTimesAreProved(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"code that reads the clock": func(t testing.TB) {
			prove.ForAll(t, func(paid bool, before *time.Time) {
				left, err := leave(visit{Paid: paid, Left: before})
				prove.Check((err == nil) == paid)
				if err == nil {
					prove.Check(left.Left != nil && !left.Left.IsZero())
				} else {
					prove.Check(left.Left == before)
				}
			})
		},
		"each of two times is before the other or neither is": func(t testing.TB) {
			prove.ForAll(t, func(a, b time.Time) bool { return a.Before(b) == b.After(a) && a.Compare(b) == -b.Compare(a) })
		},
		"equal by == means the same instant": func(t testing.TB) {
			prove.ForAll(t, func(a, b time.Time) bool { return a != b || a.Equal(b) })
		},
		"changing zone leaves the instant": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool {
				return a.UTC().Equal(a) && a.Local().Equal(a) && a.UTC().Location() == time.UTC
			})
		},
		"order without monotonic readings": func(t testing.TB) {
			prove.ForAll(t, func(a, b, c time.Time) bool {
				a, b, c = a.Round(0), b.Round(0), c.Round(0)
				return !a.Before(b) || !b.Before(c) || a.Before(c)
			})
		},
		"to Unix time and back": func(t testing.TB) {
			prove.ForAll(t, func(seconds int32) bool { return time.Unix(int64(seconds), 0).Unix() == int64(seconds) })
		},
		"a package-level time": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return opening.Unix() == 1_000_000 && !(a.After(opening) && a.Before(opening)) })
		},
		"two ways to compare": func(t testing.TB) {
			prove.Same(t, time.Time.After, func(a, b time.Time) bool { return b.Before(a) })
		},
		"the zone of the same time in each function": func(t testing.TB) {
			prove.Same(t, isSame, func(a, b time.Time) bool { return isSame(b, a) })
		},
	})
}

func TestRulesThatSomeTimeBreaks(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		"fails when v = {Left:&0001-01-01 00:00:00 +0000 UTC}": func(t testing.TB) {
			prove.ForAll(t, func(v visit) {
				prove.Given(v.Name == "")
				prove.Check(leaveUnchecked(v).Paid)
			})
		},
		"counterexample: a = 0001-01-01 00:00:00.000000001 +0000 UTC": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return a.Nanosecond() != 1 })
		},
		"counterexample: a = 0001-01-01 00:00:00 +0000 UTC in time.Local": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return a.Location() != time.Local })
		},
		"counterexample: a = 0001-01-01 00:00:00 +0000 UTC, b = 0001-01-01 00:00:00 +0000 UTC in ": func(t testing.TB) {
			prove.ForAll(t, func(a, b time.Time) bool { return !a.Equal(b) || isSame(a, b) })
		},
		"counterexample: a = 0001-01-01 00:00:00 +0000 UTC in zone a.loc, b = 0001-01-01 00:00:00 +0000 UTC in zone a.loc": func(t testing.TB) {
			prove.ForAll(t, func(a, b time.Time) bool {
				zone := a.Location()
				return zone == time.UTC || zone == time.Local || zone != b.Location()
			})
		},
		"+0000 UTC m=": func(t testing.TB) {
			// Two with a monotonic reading are compared by it, and others by the
			// time of day.
			prove.ForAll(t, func(a, b, c time.Time) bool { return !a.Before(b) || !b.Before(c) || a.Before(c) })
		},
		"counterexample: a = 292277": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return a.Add(time.Hour).After(a) })
		},
		"counterexample: seen = &0001-01-01 00:00:00 +0000 UTC, then = seen": func(t testing.TB) {
			prove.ForAll(t, func(seen, then *time.Time) bool { return seen == nil || seen != then })
		},
	})
}

func TestRulesThatDependOnTheClockAreNotProved(t *testing.T) {
	for name, prop := range map[string]func(testing.TB){
		"Now: later than an input": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return time.Now().After(a) })
		},
		"Now: never equal to an input": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return time.Now() != a })
		},
		"Now: never in the zone of an input": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return a.Location() == time.UTC || a.Location() != time.Now().Location() })
		},
		"Now: never goes back": func(t testing.TB) {
			prove.ForAll(t, func(a bool) bool { first := time.Now(); return !time.Now().Before(first) })
		},
		"Now: always moves on": func(t testing.TB) {
			prove.ForAll(t, func(a bool) bool { first := time.Now(); return time.Now() != first })
		},
		"Now: in the local zone": func(t testing.TB) {
			prove.ForAll(t, func(a bool) bool { return time.Now().Location() == time.Local })
		},
		"Since: in the past": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return time.Since(a) > 0 })
		},
		"Until: in the next hour": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return time.Until(a) < time.Hour })
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			prop(r)
			called, _, _ := strings.Cut(name, ":")
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Regexp(t, `^cannot prove: time_test\.go:\d+:\d+: the result depends on the time that time\.`+called+
					` reads from the clock, for example with a = .*; take the time as a parameter instead$`, r.errors[0])
			}
		})
	}
}

func stamp() time.Time { return time.Now() }

// These have a time that the clock read before the test began.
var (
	started      = time.Now()
	startedLater = time.Now()
	stamped      = stamp()
	sinceOpening = time.Since(opening)
	firstVisit   = &visit{Left: &started}
)

func TestPackageLevelTimesThatTheClockGaveAreNotCertain(t *testing.T) {
	for name, prop := range map[string]func(testing.TB){
		"started: the clock never reads it again": func(t testing.TB) {
			prove.ForAll(t, func(bool) bool { return !isSame(time.Now(), started) })
		},
		"started: the clock always reads it": func(t testing.TB) {
			prove.ForAll(t, func(bool) bool { return isSame(time.Now(), started) })
		},
		"started: same as another": func(t testing.TB) {
			prove.ForAll(t, func(bool) bool { return isSame(started, startedLater) })
		},
		"stamped: by a function": func(t testing.TB) {
			prove.ForAll(t, func(bool) bool { return isSame(stamped, stamp()) })
		},
		"sinceOpening: a duration": func(t testing.TB) {
			prove.ForAll(t, func(bool) bool { return sinceOpening == time.Since(opening) })
		},
		"started: by way of a pointer": func(t testing.TB) {
			prove.ForAll(t, func(bool) bool { return isSame(*firstVisit.Left, time.Now()) })
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			prop(r)
			variable, _, _ := strings.Cut(name, ":")
			assert.Empty(t, r.logs)
			if assert.Len(t, r.errors, 1) {
				assert.Contains(t, r.errors[0], "unsupported: package-level variable "+variable+", ")
			}
		})
	}
}

func TestLessThatReadsTheClockIsUnsupported(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(times []time.Time) bool {
		sort.Slice(times, func(i, j int) bool { return times[i].Before(times[j]) && time.Now().After(times[i]) })
		return true
	}, prove.MaxLength(2))
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "sort.Slice with a less function that reads the clock")
	}
}

func TestCodeThatLooksInsideATimeZoneIsUnsupported(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		"looking up a time zone, as for the date or hour of a time": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return a.Year() > 0 })
		},
		"looking up a time zone": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { return a.Location().String() != "" })
		},
		"looking up a time zone, as": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { *a.Location() = time.Location{}; return true })
		},
		"looking up a time zone, as for": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) bool { zone := *a.Location(); return a.In(&zone).Equal(a) })
		},
	})
}
