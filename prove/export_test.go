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

// Config is what an Option changes, for tests that combine several.
type Config = config

// ShorterFor sets how long to try shorter lengths for after giving up, a
// quarter of the timeout by default.
func ShorterFor(d time.Duration) Option {
	return func(c *config) { c.shorterFor = d }
}
