package prove_test

import (
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/prove"
)

// isNear is whether t is from 1970 to 2100.
func isNear(t time.Time) bool { return t.Unix() >= 0 && t.Unix() < 4102444800 }

func startOfDay(t time.Time) time.Time {
	return time.Date(t.Year(), t.Month(), t.Day(), 0, 0, 0, 0, t.Location())
}

func isWeekend(t time.Time) bool {
	return t.Weekday() == time.Saturday || t.Weekday() == time.Sunday
}

// workday returns t, or if that is at a weekend, the same time on Monday.
func workday(t time.Time) time.Time {
	for isWeekend(t) {
		t = t.AddDate(0, 0, 1)
	}
	return t
}

func TestRulesAboutDatesAreProved(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"the start of a day is not after it": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(isNear(a))
				prove.Check(!startOfDay(a.UTC()).After(a))
			})
		},
		"tomorrow is after today, and a week later is the same day of the week": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(isNear(a))
				a = a.UTC()
				prove.Check(a.AddDate(0, 0, 1).After(a) && a.AddDate(0, 0, 7).Weekday() == a.Weekday())
			})
		},
		"a due date is never at a weekend": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(isNear(a))
				prove.Check(!isWeekend(workday(a.UTC())))
			})
		},
		"an hour after 11 pm is tomorrow": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				a = a.UTC()
				prove.Given(isNear(a) && a.Hour() == 23)
				later := a.Add(time.Hour)
				prove.Check(later.Hour() == 0 && later.Weekday() == (a.Weekday()+1)%7)
			})
		},
		"a date has the parts it was made from": func(t testing.TB) {
			prove.ForAll(t, func(year, month, day uint8) {
				prove.Given(month >= 1 && month <= 12 && day >= 1 && day <= 28)
				made := time.Date(2000+int(year), time.Month(month), int(day), 9, 30, 0, 0, time.UTC)
				prove.Check(made.Year() == 2000+int(year) && made.Month() == time.Month(month) && made.Day() == int(day))
				prove.Check(made.Hour() == 9 && made.Minute() == 30 && made.Second() == 0)
			})
		},
		"a time cut to the day or hour": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(isNear(a))
				a = a.UTC()
				prove.Check(a.Truncate(24*time.Hour).Hour() == 0)
				prove.Check(a.Truncate(time.Hour).Hour() == a.Hour() && a.Truncate(time.Hour).Minute() == 0)
			})
		},
		"parts of any time in any time zone": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(isNear(a))
				prove.Check(a.Hour() >= 0 && a.Hour() < 24 && a.Month() >= time.January && a.Month() <= time.December)
				prove.Check(a.Weekday() == a.Weekday()) //nolint:staticcheck // it's the same time zone each time
			})
		},
		"a time in a zone that code makes": func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(isNear(a))
				prove.Check(a.In(time.FixedZone("here", 3600)).Hour() == (a.UTC().Hour()+1)%24)
			})
		},
	})
}

func TestWrongRulesAboutDatesFail(t *testing.T) {
	t.Parallel()
	tests := map[string]struct {
		proof func(testing.TB)
		want  string
	}{
		"a month later is not always in the next month": {func(t testing.TB) {
			prove.ForAll(t, func(day uint8) {
				prove.Given(day >= 1 && day <= 31)
				prove.Check(time.Date(2023, 1, int(day), 0, 0, 0, 0, time.UTC).AddDate(0, 1, 0).Month() == time.February)
			})
		}, "fails when day = 29\n"},
		"not every year has a 29 February": {func(t testing.TB) {
			prove.ForAll(t, func(year uint8) {
				prove.Given(year%4 == 0)
				prove.Check(time.Date(1900+int(year), 2, 29, 0, 0, 0, 0, time.UTC).Month() == time.February)
			})
		}, "fails when year = (0|200)\n"},
		"what holds on one path only": {func(t testing.TB) {
			prove.ForAll(t, func(seconds uint32) {
				at := time.Unix(int64(seconds), 0).UTC()
				if seconds < 86400 {
					prove.Check(at.Year() == 1970 && at.Day() == 1)
				}
				prove.Check(at.Day() == 1)
			})
		}, "fails when seconds = "},
		"text": {func(t testing.TB) {
			prove.ForAll(t, func(hour uint8) {
				at := time.Date(2024, 2, 28, int(hour), 0, 0, 0, time.UTC)
				prove.Check(at.Format(time.DateOnly) == "2024-02-28")
			})
		}, "fails when hour = 24\n"},
		"a rule that only holds in UTC": {func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(isNear(a))
				prove.Check(a.Day() == a.UTC().Day())
			})
		}, "the result depends on the time zone, which could be any, .*; use UTC\\(\\) first"},
		"a day in a zone where clocks change": {func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(a.Unix() == 1_700_000_000 && a.Year() == 2023)
				prove.Check(a.Add(24*time.Hour).Hour() == a.Hour())
			})
		}, "the result depends on the time zone"},
		"when clocks next change is not always ahead": {func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) {
				prove.Given(isNear(a))
				_, end := a.ZoneBounds() // for 31 December 2040 in New York, that is on 30 December
				prove.Check(end.IsZero() || end.After(a))
			})
		}, "the result depends on the time zone"},
		"text in any zone": {func(t testing.TB) {
			prove.ForAll(t, func(a time.Time) { prove.Check(a.Format(time.Kitchen) != "") })
		}, "the name of a time zone other than UTC, .*; use UTC\\(\\) first"},
	}
	for name, tt := range tests {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			failures := prooftest.FailuresOf(t, tt.proof)
			if assert.Len(t, failures, 1) {
				assert.Regexp(t, tt.want, failures[0])
			}
		})
	}
}
