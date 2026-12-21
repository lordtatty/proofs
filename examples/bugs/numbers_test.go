package bugs_test

import (
	"testing"
	"time"

	"github.com/lordtatty/proofs/examples/bugs"
	"github.com/lordtatty/proofs/prove"
)

func TestMidpointIsInBetween(t *testing.T) {
	rule := func(f func(lo, hi int) int, lo, hi int) bool {
		prove.Given(0 <= lo && lo <= hi)
		mid := f(lo, hi)
		return lo <= mid && mid <= hi
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(lo, hi int) bool { return rule(bugs.Midpoint, lo, hi) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(lo, hi int) bool { return rule(bugs.MidpointFixed, lo, hi) })
		})
}

func TestCompareAgreesWithLessThan(t *testing.T) {
	rule := func(f func(a, b int) int, a, b int) bool {
		return (f(a, b) < 0) == (a < b)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(a, b int) bool { return rule(bugs.Compare, a, b) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(a, b int) bool { return rule(bugs.CompareFixed, a, b) })
		})
}

func TestNextToEveryOddNumberIsAnEvenOne(t *testing.T) {
	rule := func(f func(int) bool, n int) bool {
		return f(n) != f(n+1)
	}
	proves(t, "counterexample: n = -",
		func(t testing.TB) {
			prove.ForAll(t, func(n int) bool { return rule(bugs.IsOdd, n) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(n int) bool { return rule(bugs.IsOddFixed, n) })
		})
}

func TestPortIsTheNumberGiven(t *testing.T) {
	rule := func(f func(int) (uint16, bool), n int) bool {
		port, ok := f(n)
		return !ok || int(port) == n
	}
	proves(t, "counterexample: n = ",
		func(t testing.TB) {
			prove.ForAll(t, func(n int) bool { return rule(bugs.Port, n) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(n int) bool { return rule(bugs.PortFixed, n) })
		})
}

func TestPreviousIsOnTheRing(t *testing.T) {
	rule := func(f func(i, n int) int, i, n int) bool {
		prove.Given(0 <= i && i < n && n <= 1000)
		previous := f(i, n)
		return 0 <= previous && previous < n
	}
	proves(t, "counterexample: i = 0",
		func(t testing.TB) {
			prove.ForAll(t, func(i, n int) bool { return rule(bugs.Previous, i, n) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(i, n int) bool { return rule(bugs.PreviousFixed, i, n) })
		})
}

func TestNoRoomOnceFull(t *testing.T) {
	rule := func(f func(capacity, used uint) bool, capacity, used uint) bool {
		return f(capacity, used) == (used < capacity)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(capacity, used uint) bool { return rule(bugs.HasRoom, capacity, used) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(capacity, used uint) bool { return rule(bugs.HasRoomFixed, capacity, used) })
		})
}

func TestHalfIsFiftyPercent(t *testing.T) {
	rule := func(f func(part, whole int32) int64, half int32) bool {
		prove.Given(0 < half && half <= 100)
		return f(half, half*2) == 50
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(half int32) bool { return rule(bugs.Percent, half) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(half int32) bool { return rule(bugs.PercentFixed, half) })
		})
}

func TestPagesAreJustEnough(t *testing.T) {
	rule := func(f func(items, perPage uint32) uint32, items, perPage uint32) bool {
		prove.Given(items <= 1000 && 0 < perPage && perPage <= 100)
		room := uint64(f(items, perPage)) * uint64(perPage)
		return room >= uint64(items) && room < uint64(items)+uint64(perPage)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(items, perPage uint32) bool { return rule(bugs.Pages, items, perPage) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(items, perPage uint32) bool { return rule(bugs.PagesFixed, items, perPage) })
		})
}

func TestWaitNeverGetsShorter(t *testing.T) {
	rule := func(f func(attempt uint8) time.Duration, attempt uint8) bool {
		prove.Given(attempt < 255)
		return f(attempt) > 0 && f(attempt) <= f(attempt+1)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(attempt uint8) bool { return rule(bugs.Backoff, attempt) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(attempt uint8) bool { return rule(bugs.BackoffFixed, attempt) })
		})
}

func TestSumToIsTheUsualFormula(t *testing.T) {
	rule := func(f func(last uint8) int, last uint8) bool {
		return f(last) == int(last)*(int(last)+1)/2
	}
	proves(t, "loop runs more than 257 times, for example with last = 255",
		func(t testing.TB) {
			prove.ForAll(t, func(last uint8) bool { return rule(bugs.SumTo, last) }, prove.MaxIterations(257))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(last uint8) bool { return rule(bugs.SumToFixed, last) }, prove.MaxIterations(257))
		})
}

func TestLeapYearsRepeatEvery400Years(t *testing.T) {
	rule := func(f func(year uint16) bool, year uint16) bool {
		prove.Given(year < 400)
		return f(year) == f(year+400) && f(2000)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(year uint16) bool { return rule(bugs.IsLeap, year) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(year uint16) bool { return rule(bugs.IsLeapFixed, year) })
		})
}

func TestDiscountedPriceIsNeverNegative(t *testing.T) {
	rule := func(f func(uint8) int, price uint8) bool { return f(price) >= 0 && f(price) <= int(price) }
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(price uint8) bool { return rule(bugs.Discounted, price) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(price uint8) bool { return rule(bugs.DiscountedFixed, price) })
		})
}

func TestNoPenniesAreLost(t *testing.T) {
	rule := func(f func(float64) int, pence uint8) bool { return f(float64(pence)/100) == int(pence) }
	proves(t, "counterexample: pence = 29",
		func(t testing.TB) {
			prove.ForAll(t, func(pence uint8) bool { return rule(bugs.Pence, pence) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(pence uint8) bool { return rule(bugs.PenceFixed, pence) })
		})
}

func TestNothingHasChangedByItself(t *testing.T) {
	rule := func(f func(before, after float64) bool, x float64) bool { return !f(x, x) }
	proves(t, "counterexample: x = NaN",
		func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return rule(bugs.HasChanged, x) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(x float64) bool { return rule(bugs.HasChangedFixed, x) })
		})
}

func TestEveryMinuteCounts(t *testing.T) {
	rule := func(f func(uint16) float64, minutes uint16) bool { return minutes == 0 || f(minutes) > 0 }
	proves(t, "counterexample: minutes = 1",
		func(t testing.TB) {
			prove.ForAll(t, func(minutes uint16) bool { return rule(bugs.Hours, minutes) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(minutes uint16) bool { return rule(bugs.HoursFixed, minutes) })
		})
}
