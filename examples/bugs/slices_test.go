package bugs_test

import (
	"slices"
	"testing"

	"github.com/lordtatty/provably"
	"github.com/lordtatty/provably/examples/bugs"
)

func TestLastFewAreAtTheEnd(t *testing.T) {
	rule := func(f func([]int, uint) []int, items []int, n uint) bool {
		return slices.Equal(f(items, n), items[len(items)-min(len(items), int(min(n, 100))):])
	}
	proves(t, "panics with ",
		func(t testing.TB) {
			provably.ForAll(t, func(items []int, n uint) bool { return rule(bugs.LastFew, items, n) }, provably.MaxLength(5))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(items []int, n uint) bool { return rule(bugs.LastFewFixed, items, n) }, provably.MaxLength(5))
		})
}

func TestSumOfOneMoreItem(t *testing.T) {
	rule := func(f func([]int8) int, items []int8, more int8) bool {
		provably.Given(len(items) < 5)
		return f(append(items, more)) == f(items)+int(more)
	}
	proves(t, "panics with ",
		func(t testing.TB) {
			provably.ForAll(t, func(items []int8, more int8) bool { return rule(bugs.Sum, items, more) })
		},
		func(t testing.TB) {
			provably.ForAll(t, func(items []int8, more int8) bool { return rule(bugs.SumFixed, items, more) })
		})
}

func TestFindsWhateverIsThere(t *testing.T) {
	rule := func(f func([]int, int) int, sorted []int, want int) bool {
		provably.Given(slices.IsSorted(sorted))
		return (f(sorted, want) >= 0) == slices.Contains(sorted, want)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(sorted []int, want int) bool { return rule(bugs.Find, sorted, want) }, provably.MaxLength(4))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(sorted []int, want int) bool { return rule(bugs.FindFixed, sorted, want) }, provably.MaxLength(4))
		})
}

func TestEachResultKeepsItsOwnItem(t *testing.T) {
	rule := func(f func([]int, int, int) ([]int, []int), base []int, a, b int) bool {
		withA, withB := f(base, a, b)
		return withA[len(base)] == a && withB[len(base)] == b
	}
	proves(t, "spare capacity",
		func(t testing.TB) {
			provably.ForAll(t, func(base []int, a, b int) bool { return rule(bugs.WithEach, base, a, b) }, provably.MaxLength(4))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(base []int, a, b int) bool { return rule(bugs.WithEachFixed, base, a, b) }, provably.MaxLength(4))
		})
}

func TestNothingUnwantedIsLeft(t *testing.T) {
	rule := func(f func([]int, int) []int, items []int, unwanted int) bool {
		return !slices.Contains(f(items, unwanted), unwanted)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(items []int, unwanted int) bool { return rule(bugs.Without, items, unwanted) }, provably.MaxLength(5))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(items []int, unwanted int) bool { return rule(bugs.WithoutFixed, items, unwanted) }, provably.MaxLength(5))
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
			provably.ForAll(t, func(balance, interest int) bool { return rule(bugs.PayInterest, balance, interest) })
		},
		func(t testing.TB) {
			provably.ForAll(t, func(balance, interest int) bool { return rule(bugs.PayInterestFixed, balance, interest) })
		})
}

func TestLargestIsOneOfTheItems(t *testing.T) {
	rule := func(f func([]int) int, items []int) bool {
		provably.Given(len(items) > 0)
		return slices.Contains(items, f(items))
	}
	proves(t, "counterexample: items = [-",
		func(t testing.TB) {
			provably.ForAll(t, func(items []int) bool { return rule(bugs.Largest, items) }, provably.MaxLength(5))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(items []int) bool { return rule(bugs.LargestFixed, items) }, provably.MaxLength(5))
		})
}

func TestPairsHoldEveryItem(t *testing.T) {
	rule := func(f func([]int) [][]int, items []int) bool {
		return slices.Equal(slices.Concat(f(items)...), items)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(items []int) bool { return rule(bugs.Pairs, items) }, provably.MaxLength(5))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(items []int) bool { return rule(bugs.PairsFixed, items) }, provably.MaxLength(5))
		})
}

func TestDoublingKeepsTheLength(t *testing.T) {
	rule := func(f func([]int) []int, items []int) bool {
		return len(f(items)) == len(items)
	}
	proves(t, "counterexample: ",
		func(t testing.TB) {
			provably.ForAll(t, func(items []int) bool { return rule(bugs.Doubled, items) }, provably.MaxLength(5))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(items []int) bool { return rule(bugs.DoubledFixed, items) }, provably.MaxLength(5))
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
			provably.ForAll(t, func(name, other string) bool { return rule((*bugs.Team).Members, name, other) }, provably.MaxLength(3))
		},
		func(t testing.TB) {
			provably.ForAll(t, func(name, other string) bool { return rule((*bugs.Team).MembersFixed, name, other) }, provably.MaxLength(3))
		})
}
