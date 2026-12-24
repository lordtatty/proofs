package prove_test

import (
	"fmt"
	"runtime"
	"runtime/debug"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

// Not parallel, as it changes Go's memory limit, which is for the whole program.
func TestProofThatUsesTooMuchMemoryGivesUp(t *testing.T) {
	runtime.GC()
	var before runtime.MemStats // with the source of every package proved so far
	runtime.ReadMemStats(&before)
	limit := int64(before.HeapAlloc) + 100<<20
	defer debug.SetMemoryLimit(debug.SetMemoryLimit(limit + limit/3)) // proofs give up at three quarters

	gaveUp := fmt.Sprintf("gave up as the tests were using %.3g GB of memory", float64(limit+limit/3)/(1<<30))
	const remedy = "; limit the inputs with prove.Given, or allow more memory by setting GOMEMLIMIT"
	// Not with findsAll, as the limit must not go back before they are done.
	for message, proof := range map[string]func(testing.TB){
		gaveUp + ", and the hardest part was the call to ": func(t testing.TB) { // to work through its code
			prove.ForAll(t, func(names []string) {
				prove.Given(areDistinct(names))
				prove.Check(areDistinct(names[:len(names)/2]))
			}, prove.MaxLength(16), prove.ShorterFor(time.Nanosecond))
		},
		gaveUp + remedy: func(t testing.TB) { // to turn into circuits
			prove.ForAll(t, func(a, b int) bool {
				for range 100 {
					a, b = b/(a|1), a*b+1
				}
				return a != 7
			}, prove.MaxIterations(101))
		},
	} {
		t.Run(message, func(t *testing.T) { finds(t, message, proof) })
	}
}

func areDistinct(names []string) bool {
	for i := range names {
		for j := range i {
			if strings.EqualFold(strings.TrimSpace(names[i]), strings.TrimSpace(names[j])) {
				return false
			}
		}
	}
	return true
}

type task struct{ ID, Status string }

type stage struct{ TaskIDs []string }

// allDone is whether the stages have tasks, and every one is done.
func allDone(stages []stage, tasks []task) bool {
	found := 0
	for _, s := range stages {
		for _, id := range s.TaskIDs {
			for _, t := range tasks {
				if t.ID == id {
					if t.Status != "done" && t.Status != "skipped" {
						return false
					}
					found++
				}
			}
		}
	}
	return found > 0
}

// The code can leave the loops in hundreds of places, each with a pointer to any
// of many strings. That once took more time and memory than most computers have.
func TestLoopsInLoopsOverListsInLists(t *testing.T) {
	t.Parallel()
	r := newRecorder(t)
	prove.ForAll(r, func(stages []stage, tasks []task) {
		prove.Given(len(stages) <= 2 && len(tasks) <= 2)
		for _, s := range stages {
			prove.Given(len(s.TaskIDs) <= 2)
		}
		if allDone(stages, tasks) {
			prove.Check(len(tasks) > 0)
		}
	}, prove.MaxLength(8))
	assert.Equal(t, []string{"proved for all inputs up to length 8"}, r.logs)
	assert.Empty(t, r.errors)
}
