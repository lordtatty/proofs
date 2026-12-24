package heap_test

import (
	"math"
	"os"
	"runtime"
	"runtime/debug"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/internal/heap"
)

const mb = 1 << 20

// These tests change Go's memory limit, so they can't be parallel.

func limitTo(t *testing.T, bytes int64) {
	was := debug.SetMemoryLimit(bytes)
	t.Cleanup(func() { debug.SetMemoryLimit(was) })
}

var sink []byte

// use makes the program use n more bytes until the test ends.
func use(t *testing.T, n int) {
	kept := make([]byte, n)
	t.Cleanup(func() { runtime.KeepAlive(kept) })
}

// isFullWithin asks IsFull until it says yes or d has passed.
func isFullWithin(d time.Duration) bool {
	for start := time.Now(); time.Since(start) < d; time.Sleep(time.Millisecond) {
		if heap.IsFull() {
			return true
		}
	}
	return false
}

func TestLimitIsWhatGoIsToldOrElse4GB(t *testing.T) {
	limitTo(t, 123*mb)
	assert.EqualValues(t, 123*mb, heap.Limit())
	limitTo(t, math.MaxInt64) // as when nothing sets it
	assert.EqualValues(t, 4096*mb, heap.Limit())
}

func TestGarbageDoesNotCount(t *testing.T) {
	defer debug.SetGCPercent(debug.SetGCPercent(-1)) // so that nothing else collects it
	defer heap.SetDefaultLimit(heap.SetDefaultLimit(100 * mb))
	for range 3 {
		sink = make([]byte, 150*mb)
		sink = nil
		assert.False(t, isFullWithin(50*time.Millisecond))
	}
}

func TestOnlyOneProofIsToldToGiveUpAtATime(t *testing.T) {
	limitTo(t, 100*mb)
	assert.False(t, isFullWithin(50*time.Millisecond))

	use(t, 150*mb)
	assert.True(t, isFullWithin(10*time.Second))
	assert.False(t, isFullWithin(500*time.Millisecond), "the first is still letting go of its memory")
	assert.True(t, isFullWithin(10*time.Second), "the first gave up, but it wasn't enough")
}

func TestMain(m *testing.M) {
	debug.SetMemoryLimit(math.MaxInt64) // whatever GOMEMLIMIT says
	os.Exit(m.Run())
}
