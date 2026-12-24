package prove_test

import (
	"sort"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/prooftest"
	"github.com/lordtatty/proofs/prove"
)

type coinPurse struct{ Coins, Limit int8 }

// move loses a coin when it moves more than ten.
func move(from, to *coinPurse, amount int8) bool {
	if amount <= 0 || amount > from.Coins {
		return false
	}
	from.Coins -= amount
	if amount > 10 {
		amount--
	}
	to.Coins += amount
	return true
}

func TestFailedCheckShowsTheCheckAndBothSides(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(from, to coinPurse, amount int8) {
			before := from.Coins + to.Coins

			move(&from, &to, amount)

			prove.Check(from.Coins+to.Coins == before)
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Regexp(t, `^fails when from = .*, to = .*, amount = \d+\n    check_test\.go:\d+: prove\.Check\(from\.Coins\+to\.Coins == before\)\n        from\.Coins\+to\.Coins is -?\d+\n        before is -?\d+$`, failures[0])
	}
}

func TestPropertyThatUsesTheTestIsToldAboutCheck(t *testing.T) {
	is := assert.New(t)
	failures := prooftest.FailuresOf(t, func(r testing.TB) {
		prove.ForAll(r, func(x uint8) { assert.Less(t, x, uint8(200)) })
		prove.ForAll(r, func(x uint8) {
			if x > 200 {
				t.Errorf("%d is over 200", x)
			}
		})
		prove.ForAll(r, func(x uint8) { is.Less(x, uint8(200)) })
		prove.ForAll(r, func(x uint8) { assert.Less(r, x, uint8(200)) })
	})
	if assert.Len(t, failures, 4) {
		for i, name := range []string{"t", "t", "is", "r"} {
			assert.Contains(t, failures[i], "unsupported: a property that uses "+name+", as a proof works out what the code does without running the test; say what must be true with prove.Check, not t or an assert package")
		}
	}
}

func TestSecondCheckIsNamedWhenItIsTheOneThatFails(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x int8) {
			half := x / 2
			prove.Check(half <= 63)
			prove.Check(half >= 0)
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "prove.Check(half >= 0)")
	}
}

func TestCheckThatNoInputGetsToIsNotProved(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x uint8) {
			if x > 200 && x < 100 {
				prove.Check(x == 7)
			}
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "no input gets to this check")
	}
}

func TestCheckInAHelperCounts(t *testing.T) {
	inRange := func(x int8) { prove.Check(x >= 0) }
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x int8) { inRange(x) })
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "fails when x = -")
	}
}

func TestCheckThatARecoverCouldHideIsNotProved(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x int8) {
			defer func() { _ = recover() }()
			prove.Check(x == 0)
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "cannot prove")
	}
}

func TestPanicAfterAPassingCheckIsStillAPanic(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x int8) {
			prove.Check(int(x) < 128)
			_ = 10 / x
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "panics with x = 0")
	}
}

func TestGivenAfterAFailedCheckDoesNotHideIt(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x int8) {
			prove.Check(x != 5)
			prove.Given(x != 5)
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "fails when x = 5")
	}
}

func TestPropertyWithoutAnyCheckSaysSo(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int8) { _ = 10 / (int(x)*2 + 1) })
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs; it calls no prove.Check, so this only says that it never panics"}, r.logs)
}

func TestCheckInALoopIsMadeForEveryElement(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(all []int8) {
			for _, x := range all {
				prove.Check(x != 3)
			}
		}, prove.MaxLength(2))
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "fails when all = [")
		assert.Contains(t, failures[0], "x is 3")
	}
}

const neverOn = false

func checksInABranch(x int8) {
	if x > 1 {
		prove.Check(x > 0)
	}
}

// The translation skips code that it can tell never runs. A check there must
// still count as one that no input gets to.
func TestCheckInCodeThatIsSkippedIsNotProved(t *testing.T) {
	tests := map[string]func(t testing.TB){
		"constant condition": func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				if neverOn {
					prove.Check(x > 100)
				}
			})
		},
		"length below zero": func(t testing.TB) {
			prove.ForAll(t, func(all []int8) {
				prove.Check(len(all) <= 2)
				if size := len(all); size < 0 {
					prove.Check(false)
				}
			}, prove.MaxLength(2))
		},
		"loop over nothing": func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				var none []int8
				for range none {
					prove.Check(x > 100)
				}
			})
		},
		"closure that isn't called": func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				check := func() { prove.Check(x > 100) }
				_ = check
			})
		},
		"helper that isn't called": func(t testing.TB) {
			prove.ForAll(t, func(x int8) {
				if neverOn {
					checksInABranch(x)
				}
			})
		},
		"branch of a helper": func(t testing.TB) {
			prove.ForAll(t, func(int8) { checksInABranch(0) })
		},
	}
	for name, proof := range tests {
		t.Run(name, func(t *testing.T) {
			failures := prooftest.FailuresOf(t, proof)
			if assert.Len(t, failures, 1) {
				assert.Contains(t, failures[0], "no input gets to this check")
			}
		})
	}
}

func TestCheckGivenAsAFunctionCounts(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(x int8) {
			check := prove.Check
			check(x >= 0)
		})
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "fails when x = -")
	}
}

// Go doesn't say which pairs sort.Slice compares, so nor does it say which
// inputs get to a check there.
func TestCheckInALessFunctionIsNotProved(t *testing.T) {
	failures := prooftest.FailuresOf(t, func(t testing.TB) {
		prove.ForAll(t, func(all []int8) {
			sort.Slice(all, func(i, j int) bool {
				prove.Check(i >= 0)
				return all[i] < all[j]
			})
		}, prove.MaxLength(2))
	})
	if assert.Len(t, failures, 1) {
		assert.Contains(t, failures[0], "a less function that calls prove.Check")
	}
}
