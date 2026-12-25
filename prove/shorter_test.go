package prove_test

import (
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

// outOfTime makes ForAll give up at once, then try every shorter length however
// slow the computer is.
func outOfTime(maxLength int) prove.Option {
	return func(c *prove.Config) {
		prove.Timeout(time.Nanosecond)(c)
		prove.ShorterFor(time.Minute)(c)
		prove.MaxLength(maxLength)(c)
	}
}

func sumOf(xs []int) int {
	sum := 0
	for _, x := range xs {
		sum += x
	}
	return sum
}

func TestGivingUpSaysHowLongAnInputIsProved(t *testing.T) {
	const gaveUp = "cannot prove: gave up after 1e-09 s"
	const remedy = "limit the inputs with prove.Given, or allow more time with prove.Timeout"
	for name, test := range map[string]struct {
		prove func(testing.TB)
		want  string
	}{
		"slice": {func(t testing.TB) {
			prove.ForAll(t, func(xs []int) bool { return sumOf(xs) == sumOf(xs[:len(xs)/2])+sumOf(xs[len(xs)/2:]) }, outOfTime(3))
		}, gaveUp + ", but it is proved up to length 2 of 3; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxLength(2)"},
		"eight is the longest by default": {func(t testing.TB) {
			prove.ForAll(t, func(s string) bool { return len(s) >= 0 }, outOfTime(0))
		}, gaveUp + ", but it is proved up to length 7 of 8; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxLength(7)"},
		"two functions": {func(t testing.TB) {
			prove.Same(t, func(m map[int8]bool) int { return len(m) }, func(m map[int8]bool) int { return len(m) + 0 }, outOfTime(3))
		}, gaveUp + ", but it is proved up to length 2 of 3; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxLength(2)"},
		"list": {func(t testing.TB) {
			prove.ForAll(t, func(b *branch) bool { return b == nil || b.Left != b.Right || b.Left == b.Right }, outOfTime(2))
		}, gaveUp + ", but it is proved up to length 1 of 2; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxLength(1)"},
		"tree": {func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool { return countTrees(root) > 0 }, outOfTime(3))
		}, gaveUp + ", but it is proved up to length 2 of 3; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxLength(2)"},
		"three is the longest for a tree by default": {func(t testing.TB) {
			prove.ForAll(t, func(root tree) bool { return countTrees(root) > 0 }, outOfTime(0))
		}, gaveUp + ", but it is proved up to length 3; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxLength(3)"},
		"no check is reached until length 2": {func(t testing.TB) {
			prove.ForAll(t, func(xs []int) {
				if len(xs) > 1 {
					prove.Check(xs[1]*2 == xs[1]+xs[1])
				}
			}, outOfTime(4))
		}, gaveUp + ", but it is proved up to length 3 of 4; longer inputs may still break it: " + remedy + ", or leave them unproved with prove.MaxLength(3)"},
		"no length is proved": {func(t testing.TB) {
			prove.ForAll(t, func(xs []int, n int) bool {
				for i := 0; i < n; i++ {
					n--
				}
				return true
			}, outOfTime(3))
		}, gaveUp + "; " + remedy},
		"nothing has a length": {func(t testing.TB) {
			prove.ForAll(t, func(x int, at time.Time) bool { return x*2 == x+x }, outOfTime(3))
		}, gaveUp + "; " + remedy},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			test.prove(r)
			assert.Empty(t, r.logs)
			assert.Equal(t, []string{test.want}, r.errors)
		})
	}
}

func TestShortInputThatBreaksThePropertyIsShownAfterGivingUp(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		"counterexample: xs = [0 0]": func(t testing.TB) {
			prove.ForAll(t, func(xs []int) bool { return len(xs) != 2 }, outOfTime(4))
		},
		"counterexample: m = &{Team:[m]}": func(t testing.TB) { // not proved at length 1
			prove.ForAll(t, func(m *member) bool { return m == nil || len(m.Team) == 0 || m.Team[0] != m }, outOfTime(2))
		},
		"counterexample: root = {Below:[{Below:[{}]}]}": func(t testing.TB) { // nor this
			prove.ForAll(t, func(root tree) bool { return fits(root, 1, 8) }, outOfTime(3))
		},
		"fails when s = \"\"": func(t testing.TB) {
			prove.ForAll(t, func(s string) { prove.Check(len(s) > 0) }, outOfTime(4))
		},
		"panics with xs = []: index out of range": func(t testing.TB) {
			prove.ForAll(t, func(xs []int) bool { return xs[0]*2 == xs[0]+xs[0] }, outOfTime(4))
		},
		"unsupported: ": func(t testing.TB) {
			prove.ForAll(t, func(xs []int) bool { c := make(chan int, 1); return cap(c) == 1 }, outOfTime(4))
		},
	})
}

func TestShortProofThatCoversEveryInputPassesAfterGivingUp(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(xs []int) bool {
		prove.Given(len(xs) <= 2)
		return sumOf(xs) == sumOf(xs[:len(xs)/2])+sumOf(xs[len(xs)/2:])
	}, outOfTime(8))
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
}

func TestTryingShorterLengthsStopsInTime(t *testing.T) {
	r := newRecorder(t)
	start := time.Now()
	prove.ForAll(r, func(s string, a, b, c int) bool { return a*(b+c) == a*b+a*c }, prove.Timeout(time.Second/2))
	assert.Equal(t, []string{gaveUp}, r.errors)
	assert.Less(t, time.Since(start), 3*time.Second)
}
