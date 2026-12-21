package bugs_test

import (
	"testing"

	"github.com/lordtatty/proofs/examples/bugs"
	"github.com/lordtatty/proofs/prove"
)

func TestNoWalletHasNoCoins(t *testing.T) {
	rule := func(f func(*bugs.Wallet) uint8, w *bugs.Wallet) bool { return w != nil || f(w) == 0 }
	proves(t, "panics with w = nil: nil pointer dereference",
		func(t testing.TB) {
			prove.ForAll(t, func(w *bugs.Wallet) bool { return rule(bugs.Coins, w) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(w *bugs.Wallet) bool { return rule(bugs.CoinsFixed, w) })
		})
}

func TestGivingCoinsKeepsTheTotal(t *testing.T) {
	rule := func(f func(from, to *bugs.Wallet, coins uint8), from, to *bugs.Wallet, coins uint8) bool {
		prove.Given(from != nil && to != nil && coins <= from.Coins && to.Coins <= 255-coins)
		before := int(from.Coins) + int(to.Coins)
		f(from, to, coins)
		return int(from.Coins)+int(to.Coins) == before
	}
	proves(t, "counterexample: from = &{Coins:1}, to = from, coins = 1",
		func(t testing.TB) {
			prove.ForAll(t, func(from, to *bugs.Wallet, coins uint8) bool { return rule(bugs.Give, from, to, coins) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(from, to *bugs.Wallet, coins uint8) bool { return rule(bugs.GiveFixed, from, to, coins) })
		})
}

func TestReportsNeverPanic(t *testing.T) {
	proves(t, "panics with err = nil: nil pointer dereference",
		func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return bugs.Report(err) != "" }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(err error) bool { return bugs.ReportFixed(err) != "" }, prove.MaxLength(4))
		})
}

func TestEachSizeGoesUpToItsLimit(t *testing.T) {
	sizes := []struct {
		above, limit uint16
		size         string
	}{{0, 100, "letter"}, {100, 2000, "small"}}
	rule := func(f func(uint16) string, grams, above, limit uint16, size string) bool {
		return grams <= above || grams > limit || f(grams) == size
	}
	proves(t, "counterexample: grams = 100",
		func(t testing.TB) {
			for _, tc := range sizes {
				prove.ForAll(t, func(grams uint16) bool { return rule(bugs.Parcel, grams, tc.above, tc.limit, tc.size) })
			}
		},
		func(t testing.TB) {
			for _, tc := range sizes {
				prove.ForAll(t, func(grams uint16) bool { return rule(bugs.ParcelFixed, grams, tc.above, tc.limit, tc.size) })
			}
		})
}
