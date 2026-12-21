package bugs_test

import (
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/bugs"
)

func TestEmptyAmountsAreAnError(t *testing.T) {
	rule := func(f func(int, bool) (int, error), amount int) bool {
		_, err := f(amount, true)
		return (err != nil) == (amount <= 0)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(amount int) bool { return rule(bugs.Read, amount) })
		},
		func(t testing.TB) {
			provably.ForAll(t, func(amount int) bool { return rule(bugs.ReadFixed, amount) })
		})
}

func TestErrorOnlyWhenOverTheLimit(t *testing.T) {
	rule := func(f func(amount, limit int) error, amount, limit int) bool {
		return (f(amount, limit) != nil) == (amount > limit)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(amount, limit int) bool { return rule(bugs.WithinLimit, amount, limit) })
		},
		func(t testing.TB) {
			provably.ForAll(t, func(amount, limit int) bool { return rule(bugs.WithinLimitFixed, amount, limit) })
		})
}

func TestOverTheLimitIsNoticed(t *testing.T) {
	rule := func(f func(amount, limit int) bool, amount, limit int) bool {
		return f(amount, limit) == (amount > limit)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(amount, limit int) bool { return rule(bugs.IsOverLimit, amount, limit) })
		},
		func(t testing.TB) {
			provably.ForAll(t, func(amount, limit int) bool { return rule(bugs.IsOverLimitFixed, amount, limit) })
		})
}

func TestAuditLogsEveryStep(t *testing.T) {
	rule := func(f func(uint8, func(uint8)), steps uint8) bool {
		logged := uint8(0)
		f(steps, func(done uint8) { logged = done })
		return logged == steps
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(steps uint8) bool { return rule(bugs.Audit, steps) })
		},
		func(t testing.TB) {
			provably.ForAll(t, func(steps uint8) bool { return rule(bugs.AuditFixed, steps) })
		})
}

func TestPanicsAreStopped(t *testing.T) {
	rule := func(f func(func()), x int) bool {
		f(func() { x = 10 / x })
		return true
	}
	proves(t, "panics with x = 0",
		func(t testing.TB) {
			provably.ForAll(t, func(x int) bool { return rule(bugs.Safely, x) })
		},
		func(t testing.TB) {
			provably.ForAll(t, func(x int) bool { return rule(bugs.SafelyFixed, x) })
		})
}

func TestCounterCounts(t *testing.T) {
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(count, n int) bool {
				c := bugs.Counter{Count: count}
				c.Add(n)
				return c.Count == count+n
			})
		},
		func(t testing.TB) {
			provably.ForAll(t, func(count, n int) bool {
				c := bugs.Counter{Count: count}
				c.AddFixed(n)
				return c.Count == count+n
			})
		})
}
