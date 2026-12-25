package symex_test

import (
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// TestEveryDayOf400YearsHasItsOwnDate compares what symex says a date means with
// package time. After 400 years, the calendar starts again.
func TestEveryDayOf400YearsHasItsOwnDate(t *testing.T) {
	t.Parallel()
	year := symex.NewMarchYear(term.Var("day", term.BV(64)))
	steps := term.StepsOf(year.First, year.Number, year.Month, year.OfMonth, year.Has, year.HasNext)

	first := time.Date(2000, 3, 1, 0, 0, 0, 0, time.UTC)
	marchFirst := first
	for days := range 146097 {
		at := first.AddDate(0, 0, days)
		if at.Month() == time.March && at.Day() == 1 {
			marchFirst = at
		}
		ofYear, number := int(at.Sub(marchFirst)/(24*time.Hour)), marchFirst.Year()-first.Year()
		month := int(at.Month())
		if month < 3 {
			month += 12
		}
		hasNext := 1
		if at.AddDate(0, 0, 1).Equal(marchFirst.AddDate(1, 0, 0)) {
			hasNext = 0
		}
		got := steps.EvalAll(term.Env{
			year.Century.Name(): uint64(number / 100), year.OfCentury.Name(): uint64(number % 100), "day": uint64(ofYear),
		})
		var numbers []int
		for _, v := range got {
			numbers = append(numbers, int(v))
		}
		require.Equal(t, []int{days - ofYear, number, month, at.Day(), 1, hasNext}, numbers, "%v", at)
	}
}
