package symex_test

import (
	"math/rand/v2"
	"testing"
	"time"
	_ "time/tzdata" // so that they are the same everywhere

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// TestTimeZonesKeepTheirOffsetUntilClocksChange checks what symex takes for
// granted about time zones, in some that are unusual.
func TestTimeZonesKeepTheirOffsetUntilClocksChange(t *testing.T) {
	t.Parallel()
	for _, name := range []string{
		"America/New_York", "Europe/London", "Europe/Dublin", "Australia/Lord_Howe", "America/Nuuk",
		"Africa/Casablanca", "Africa/Cairo", "Asia/Gaza", "Asia/Tehran", "Pacific/Apia", "Antarctica/Troll", "Asia/Kathmandu",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			zone, err := time.LoadLocation(name)
			require.NoError(t, err)
			r := rand.New(rand.NewPCG(1, 1))
			for range 2000 {
				at := time.Unix(r.Int64N(8e9)-3e9, 0).In(zone)
				changed, changes := at.ZoneBounds()
				first, end := changed.Unix(), changes.Unix()
				if changed.IsZero() {
					first = at.Unix() - 1e8
				}
				if changes.IsZero() {
					end = at.Unix() + 1e8
				}
				if end <= first { // the end of a leap year, where package time puts the end too early
					continue
				}
				other := time.Unix(first+r.Int64N(end-first), 0).In(zone)
				_, offset := at.Zone()
				_, want := other.Zone()
				assert.Equal(t, want, offset, "%v and %v", at, other)
				assert.Equal(t, other.IsDST(), at.IsDST(), "%v and %v", at, other)
			}
		})
	}
}
