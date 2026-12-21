package bugs_test

import (
	"testing"

	"github.com/lordtatty/go-proof/examples/bugs"
	"github.com/lordtatty/go-proof/proof"
)

func TestFirstVisitCounts(t *testing.T) {
	rule := func(f func(*bugs.Visits, int), page int) bool {
		var visits bugs.Visits
		f(&visits, page)
		return visits.Pages[page] == 1
	}
	proves(t, "panics with ",
		func(t testing.TB) {
			proof.ForAll(t, func(page int) bool { return rule((*bugs.Visits).Add, page) })
		},
		func(t testing.TB) {
			proof.ForAll(t, func(page int) bool { return rule((*bugs.Visits).AddFixed, page) })
		})
}

func TestUnknownItemsHaveNoPrice(t *testing.T) {
	rule := func(f func(map[int]int, int) (int, bool), prices map[int]int, item int) bool {
		_, listed := prices[item]
		_, known := f(prices, item)
		return known == listed
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			proof.ForAll(t, func(prices map[int]int, item int) bool { return rule(bugs.Price, prices, item) }, proof.MaxLength(4))
		},
		func(t testing.TB) {
			proof.ForAll(t, func(prices map[int]int, item int) bool { return rule(bugs.PriceFixed, prices, item) }, proof.MaxLength(4))
		})
}

func TestWinnerIsAlwaysTheSame(t *testing.T) {
	rule := func(f func(map[int]int) int, a, b, score int) bool {
		proof.Given(score >= 0)
		scores := map[int]int{a: score, b: score}
		first, second := f(scores), f(scores)
		return first == second
	}
	// The message depends on the order Go picks when it runs the bug.
	proves(t, "a = 0, b = -1, score = 0",
		func(t testing.TB) {
			proof.ForAll(t, func(a, b, score int) bool { return rule(bugs.Winner, a, b, score) })
		},
		func(t testing.TB) {
			proof.ForAll(t, func(a, b, score int) bool { return rule(bugs.WinnerFixed, a, b, score) })
		})
}
