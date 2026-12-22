package prove

import "time"

// RecheckAtLeast sets the least time a recheck may take, however quick the
// proof was, a second by default.
func RecheckAtLeast(d time.Duration) Option {
	return func(c *config) { c.recheckAtLeast = d }
}

// RecheckAtMost sets the most time a recheck may take, however slow the proof
// was, two seconds by default.
func RecheckAtMost(d time.Duration) Option {
	return func(c *config) { c.recheckAtMost = d }
}
