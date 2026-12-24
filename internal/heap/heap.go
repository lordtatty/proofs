// Package heap says when proofs are using too much memory, so that a hard one
// ends with "cannot prove" rather than taking the computer down with it.
package heap

import (
	"math"
	"runtime"
	"runtime/debug"
	"runtime/metrics"
	"sync"
	"time"
)

// defaultLimit is the most memory that a test run may use unless GOMEMLIMIT says
// otherwise, in bytes. Hard proofs that work use up to about 3 GB. Go itself
// needs up to a quarter more on top.
var defaultLimit uint64 = 4 << 30

// Limit returns the most memory that the whole test run may use, in bytes: Go's
// own limit if one is set, with GOMEMLIMIT or debug.SetMemoryLimit.
func Limit() uint64 {
	if set := debug.SetMemoryLimit(-1); set != math.MaxInt64 { // -1 only asks what it is
		return uint64(max(set, 0))
	}
	return defaultLimit
}

const (
	// between is how long to go between measurements, which take a while.
	between = 10 * time.Millisecond
	// grace is how long a proof that gives up has to let go of its memory,
	// before another is told to give up too.
	grace = 2 * time.Second
)

var (
	mu   sync.Mutex
	next time.Time // when to measure again
)

// IsFull reports whether the proof that asks should give up, as the test run
// uses about as much memory as Limit allows. Only one proof is told so at a time:
// if several run at once, the others may well fit once that one has gone. So the
// answer isn't the same if asked again, and a caller must act on the first yes.
func IsFull() bool {
	now := time.Now()
	mu.Lock()
	defer mu.Unlock()
	if now.Before(next) {
		return false
	}
	next = now.Add(between)
	limit := Limit()
	if inUse() < limit {
		return false
	}
	// Some of it may be garbage. Leaving a quarter free means that this doesn't
	// have to collect it again and again.
	runtime.GC()
	full := inUse() >= limit/4*3
	next = time.Now().Add(between)
	if full {
		next = next.Add(grace)
	}
	return full
}

// inUse returns how much memory the values in the program take up, in bytes,
// with those that are garbage but not yet collected.
func inUse() uint64 {
	sample := []metrics.Sample{{Name: "/memory/classes/heap/objects:bytes"}}
	metrics.Read(sample)
	return sample[0].Value.Uint64()
}
