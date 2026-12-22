package prove_test

import (
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/prove"
)

// slowToRecheck is quick to prove, but slow to run on every input, as Given
// leaves out most of them.
func slowToRecheck(x uint16) bool {
	prove.Given(x < 400)
	return x+1 > x
}

func TestProofWhoseRecheckRunsOutOfTimeSaysHowFarItGot(t *testing.T) {
	t.Setenv("PROOFS_RECHECK", "")
	r := newRecorder(t)

	// when the recheck may take only as long as the proof did
	prove.ForAll(r, slowToRecheck, prove.RecheckAtLeast(time.Nanosecond))

	require.Len(t, r.logs, 1)
	message, counts, _ := strings.Cut(r.logs[0], "rechecked ")
	counts, rest, _ := strings.Cut(counts, " inputs")
	tried, of, _ := strings.Cut(counts, " of ")
	assert.Equal(t, "proved for all inputs; ", message)
	assert.Equal(t, " before its time ran out; PROOFS_RECHECK=all gives it longer, and prove.Recheck(false) turns it off", rest)
	assert.Equal(t, "65536", of)
	n, err := strconv.Atoi(tried)
	require.NoError(t, err)
	assert.Less(t, n, 65536)
}

func TestProofWithRecheckTurnedOffIsNotRunOnEveryInput(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)

	// when a recheck would run out of time
	prove.ForAll(r, slowToRecheck, prove.RecheckAtLeast(time.Nanosecond), prove.Recheck(false))

	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}

func TestRecheckOfASlowProofStillStopsAtItsLimit(t *testing.T) {
	t.Setenv("PROOFS_RECHECK", "")
	r := newRecorder(t)

	// when the recheck may take a second, but no more than a nanosecond
	prove.ForAll(r, slowToRecheck, prove.RecheckAtMost(time.Nanosecond))

	require.Len(t, r.logs, 1)
	assert.Contains(t, r.logs[0], "before its time ran out")
}

func TestRecheckCoversEveryInputHoweverLongItTakesWhenTheEnvironmentAsks(t *testing.T) {
	t.Setenv("PROOFS_RECHECK", "all")
	r := newRecorder(t)

	// when the recheck would otherwise stop at once
	prove.ForAll(r, slowToRecheck, prove.RecheckAtMost(time.Nanosecond))

	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}
