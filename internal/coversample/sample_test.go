package coversample_test

import (
	"testing"

	"github.com/lordtatty/proofs/internal/coversample"
	"github.com/lordtatty/proofs/prove"
)

// Most have few enough inputs to run every one, and the others are simple, so what
// go test -cover should say is known: see prove's TestCoverageCountsWhatAProofReaches. Rechecks are off, as they
// would run everything anyway.

func TestBranches(t *testing.T) {
	prove.ForAll(t, func(a, b int8) bool { return coversample.Branches(a, b) < 100 }, prove.Recheck(false))
}

func TestLoops(t *testing.T) {
	prove.ForAll(t, func(a, b int8) bool { return coversample.Loops(a, b) < 100 }, prove.Recheck(false))
}

func TestRecovers(t *testing.T) {
	prove.ForAll(t, func(a, b int8) bool { return coversample.Recovers(a, b) <= 129 }, prove.Recheck(false))
}

func TestChecked(t *testing.T) {
	prove.ForAll(t, func(a int8) bool {
		prove.Given(a >= 0)
		return coversample.Checked(a) > 0
	}, prove.Recheck(false))
}

// Each row's Given leaves out the inputs of the others.
func TestSizes(t *testing.T) {
	rows := []struct{ only int }{{40}, {42}}
	for _, row := range rows {
		prove.ForAll(t, func(n int) bool {
			prove.Given(n == row.only)
			return coversample.Sizes(n) < 4
		})
	}
}

func TestRarely(t *testing.T) {
	prove.ForAll(t, func(a, b int) { prove.Check(coversample.Rarely(a, b) < 3) })
}

func TestClosures(t *testing.T) {
	prove.ForAll(t, func(a, b int8) bool { return coversample.Closures(a, b) <= 100 }, prove.Recheck(false))
}
