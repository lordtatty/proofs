package symex_test

import "time"

// dateStep changes a time in one of the ways that code does.
type dateStep struct {
	kind, years, months, days int
	by                        time.Duration
}

const dateKinds = 12

func (s dateStep) of(t time.Time) time.Time {
	switch s.kind {
	case 0:
		return t.AddDate(s.years, s.months, s.days)
	case 1:
		return t.AddDate(0, 0, s.days)
	case 2:
		return t.Add(s.by)
	case 3:
		return t.Truncate(24 * time.Hour)
	case 4:
		return t.Truncate(15 * time.Minute)
	case 5:
		return time.Date(t.Year(), t.Month(), t.Day(), 0, 0, 0, 0, time.UTC)
	case 6: // the last day of the month
		return time.Date(t.Year(), t.Month()+1, 0, t.Hour(), t.Minute(), t.Second(), t.Nanosecond(), t.Location())
	case 7: // the next working day
		for t.Weekday() == time.Saturday || t.Weekday() == time.Sunday {
			t = t.AddDate(0, 0, 1)
		}
		return t
	case 8:
		if t.Hour() >= 12 {
			return t.Add(s.by)
		}
		return t
	case 9:
		if t.Month() == time.February {
			return t.AddDate(0, 1, 0)
		}
		return t
	case 10: // the start of the week
		return t.AddDate(0, 0, -int(t.Weekday()))
	default: // the start of the quarter
		return time.Date(t.Year(), t.Month()-(t.Month()-1)%3, 1, 0, 0, s.days, 0, time.UTC)
	}
}

// end returns what is known about where steps from start end. If isNear, that is
// only for a start from 1970 to 2100.
func end(start time.Time, isNear bool, steps []dateStep) dateFacts {
	if isNear && (start.Unix() < 0 || start.Unix() > 4102444800) {
		return dateFacts{}
	}
	t := start.UTC()
	for _, s := range steps {
		t = s.of(t)
	}
	return factsOf(t)
}

// dateFacts is what code can ask of a time.
type dateFacts struct {
	year, yearDay, day, hour, minute, second, nanosecond int

	month   time.Month
	weekday time.Weekday
	unix    int64
}

func factsOf(t time.Time) dateFacts {
	return dateFacts{t.Year(), t.YearDay(), t.Day(), t.Hour(), t.Minute(), t.Second(), t.Nanosecond(), t.Month(), t.Weekday(), t.Unix()}
}
