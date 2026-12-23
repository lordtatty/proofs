package bugs_test

import (
	"slices"
	"testing"

	"github.com/lordtatty/proofs/examples/bugs"
	"github.com/lordtatty/proofs/prove"
)

func TestLastFewAreAtTheEnd(t *testing.T) {
	rule := func(f func([]int, uint) []int, items []int, n uint) bool {
		return slices.Equal(f(items, n), items[len(items)-min(len(items), int(min(n, 100))):])
	}
	proves(t, "panics with ",
		func(t testing.TB) {
			prove.ForAll(t, func(items []int, n uint) bool { return rule(bugs.LastFew, items, n) }, prove.MaxLength(5))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(items []int, n uint) bool { return rule(bugs.LastFewFixed, items, n) }, prove.MaxLength(5))
		})
}

func TestSumOfOneMoreItem(t *testing.T) {
	rule := func(f func([]int8) int, items []int8, more int8) bool {
		prove.Given(len(items) < 5)
		return f(append(items, more)) == f(items)+int(more)
	}
	proves(t, "panics with ",
		func(t testing.TB) {
			prove.ForAll(t, func(items []int8, more int8) bool { return rule(bugs.Sum, items, more) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(items []int8, more int8) bool { return rule(bugs.SumFixed, items, more) })
		})
}

func TestFindsWhateverIsThere(t *testing.T) {
	rule := func(f func([]int, int) int, sorted []int, want int) bool {
		prove.Given(slices.IsSorted(sorted))
		return (f(sorted, want) >= 0) == slices.Contains(sorted, want)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(sorted []int, want int) bool { return rule(bugs.Find, sorted, want) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(sorted []int, want int) bool { return rule(bugs.FindFixed, sorted, want) }, prove.MaxLength(4))
		})
}

func TestEachResultKeepsItsOwnItem(t *testing.T) {
	rule := func(f func([]int, int, int) ([]int, []int), base []int, a, b int) bool {
		withA, withB := f(base, a, b)
		return withA[len(base)] == a && withB[len(base)] == b
	}
	proves(t, "spare capacity",
		func(t testing.TB) {
			prove.ForAll(t, func(base []int, a, b int) bool { return rule(bugs.WithEach, base, a, b) }, prove.MaxLength(4))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(base []int, a, b int) bool { return rule(bugs.WithEachFixed, base, a, b) }, prove.MaxLength(4))
		})
}

func TestNothingUnwantedIsLeft(t *testing.T) {
	rule := func(f func([]int, int) []int, items []int, unwanted int) bool {
		return !slices.Contains(f(items, unwanted), unwanted)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(items []int, unwanted int) bool { return rule(bugs.Without, items, unwanted) }, prove.MaxLength(5))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(items []int, unwanted int) bool { return rule(bugs.WithoutFixed, items, unwanted) }, prove.MaxLength(5))
		})
}

func TestInterestIsPaid(t *testing.T) {
	rule := func(f func([]bugs.Account, int), balance, interest int) bool {
		accounts := []bugs.Account{{Balance: balance}}
		f(accounts, interest)
		return accounts[0].Balance == balance+interest
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(balance, interest int) bool { return rule(bugs.PayInterest, balance, interest) })
		},
		func(t testing.TB) {
			prove.ForAll(t, func(balance, interest int) bool { return rule(bugs.PayInterestFixed, balance, interest) })
		})
}

func TestLargestIsOneOfTheItems(t *testing.T) {
	rule := func(f func([]int) int, items []int) bool {
		prove.Given(len(items) > 0)
		return slices.Contains(items, f(items))
	}
	proves(t, "counterexample: items = [-",
		func(t testing.TB) {
			prove.ForAll(t, func(items []int) bool { return rule(bugs.Largest, items) }, prove.MaxLength(5))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(items []int) bool { return rule(bugs.LargestFixed, items) }, prove.MaxLength(5))
		})
}

func TestPairsHoldEveryItem(t *testing.T) {
	rule := func(f func([]int) [][]int, items []int) bool {
		return slices.Equal(slices.Concat(f(items)...), items)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(items []int) bool { return rule(bugs.Pairs, items) }, prove.MaxLength(5))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(items []int) bool { return rule(bugs.PairsFixed, items) }, prove.MaxLength(5))
		})
}

func TestDoublingKeepsTheLength(t *testing.T) {
	rule := func(f func([]int) []int, items []int) bool {
		return len(f(items)) == len(items)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(items []int) bool { return rule(bugs.Doubled, items) }, prove.MaxLength(5))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(items []int) bool { return rule(bugs.DoubledFixed, items) }, prove.MaxLength(5))
		})
}

func TestOnlyTheTeamChangesItsMembers(t *testing.T) {
	rule := func(f func(*bugs.Team) []string, name, other string) bool {
		team := bugs.NewTeam(name)
		f(team)[0] = other
		return team.Members()[0] == name
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(name, other string) bool { return rule((*bugs.Team).Members, name, other) }, prove.MaxLength(3))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(name, other string) bool { return rule((*bugs.Team).MembersFixed, name, other) }, prove.MaxLength(3))
		})
}

func TestSortedItemsAreInOrder(t *testing.T) {
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(items []int8) bool { bugs.Ascending(items); return slices.IsSorted(items) }, prove.MaxLength(3))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(items []int8) bool { bugs.AscendingFixed(items); return slices.IsSorted(items) }, prove.MaxLength(3))
		})
}

func TestIDsAreSortedByTheirOwnScores(t *testing.T) {
	rule := func(f func(ids, scores []int8), ids, scores []int8) bool {
		prove.Given(len(ids) == len(scores))
		before := map[int8]int8{}
		for k, id := range ids {
			before[id] = scores[k]
		}
		prove.Given(len(before) == len(ids))
		f(ids, scores)
		for k, id := range ids {
			if scores[k] != before[id] || k > 0 && scores[k-1] > scores[k] {
				return false
			}
		}
		return true
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			prove.ForAll(t, func(ids, scores []int8) bool { return rule(bugs.ByScore, ids, scores) }, prove.MaxLength(3))
		},
		func(t testing.TB) {
			prove.ForAll(t, func(ids, scores []int8) bool { return rule(bugs.ByScoreFixed, ids, scores) }, prove.MaxLength(3))
		})
}
