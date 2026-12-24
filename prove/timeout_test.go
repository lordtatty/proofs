package prove_test

import (
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

// gaveUp is what ForAll says after half a second.
const gaveUp = "cannot prove: gave up after 0.5 s; limit the inputs with prove.Given, or allow more time with prove.Timeout"

func greatestCommonDivisor(a, b int) int {
	if b == 0 {
		return a
	}
	return greatestCommonDivisor(b, a%b)
}

func TestProofThatTakesTooLongGivesUp(t *testing.T) {
	for name, prove := range map[string]func(*recorder){
		"to solve": func(r *recorder) {
			prove.ForAll(r, func(a, b, c int) bool { return a*(b+c) == a*b+a*c }, prove.Timeout(time.Second/2))
		},
		"to tell whether a loop ends": func(r *recorder) {
			prove.ForAll(r, func(a, b, c int) bool {
				for a*(b+c) != a*b+a*c {
					a++
				}
				return true
			}, prove.Timeout(time.Second/2))
		},
		"to tell whether any input is covered": func(r *recorder) {
			prove.ForAll(r, func(a, b, c int) bool {
				prove.Given(a*(b+c) != a*b+a*c)
				return true
			}, prove.Timeout(time.Second/2))
		},
		"to compare two functions": func(r *recorder) {
			prove.Same(r,
				func(a, b, c int) int { return a * (b + c) },
				func(a, b, c int) int { return a*b + a*c },
				prove.Timeout(time.Second/2))
		},
		"to unroll its loops": func(r *recorder) {
			prove.ForAll(r, func(n int) bool {
				total := 0
				for i := range n {
					for j := range n {
						for k := range n {
							total += i * j * k
						}
					}
				}
				return total >= 0
			}, prove.MaxIterations(150), prove.Timeout(time.Second/2))
		},
		"to work through its code": func(r *recorder) {
			prove.ForAll(r, func(n int) bool {
				var list [1024]int
				for i := range n {
					for j := range n {
						list[(i*j+list[j&1023])&1023]++
					}
				}
				return list[n&1023] != 7
			}, prove.MaxIterations(60), prove.Timeout(time.Second/2))
		},
		"to turn into circuits": func(r *recorder) {
			prove.ForAll(r, func(a, b int) bool {
				for range 100 {
					a, b = b/(a|1), a*b+1
				}
				return a != 7
			}, prove.MaxIterations(101), prove.Timeout(time.Second/2))
		},
	} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			start := time.Now()
			prove(r)
			assert.Empty(t, r.logs)
			assert.Equal(t, []string{gaveUp}, r.errors)
			assert.Less(t, time.Since(start), 3*time.Second)
		})
	}
}

func lowered(s string) string { return strings.ToLower(s) }

func double(x int) int { return x + x }

func distributes(a, b, c int) bool { return a*(b+c) == a*b+a*c }

// One function has nearly all the work at every stage of each of these, so that
// it doesn't matter how far a slow computer gets.
func TestGivingUpNamesTheHardestCall(t *testing.T) {
	const half = time.Second / 2
	const hardest = ": gave up after 0.5 s, and the hardest part was the call to "
	for message, proof := range map[string]func(testing.TB){
		"timeout_test.go:92:55" + hardest + "strings.ToLower": func(t testing.TB) {
			prove.ForAll(t, func(a, b string) {
				if lowered(a) != lowered(b) {
					prove.Check(a != b)
				}
			}, prove.Timeout(half))
		},
		hardest + "distributes; ": func(t testing.TB) {
			prove.ForAll(t, func(a, b, c int) bool {
				return double(a) == 2*a && distributes(a, b, c)
			}, prove.Timeout(half))
		},
		hardest + "greatestCommonDivisor; ": func(t testing.TB) { // before there is anything to solve
			prove.ForAll(t, func(a, b int) bool {
				prove.Given(a > 0 && b > 0)
				return greatestCommonDivisor(a, b) > 0
			}, prove.Timeout(half))
		},
	} {
		t.Run(message, func(t *testing.T) { finds(t, message, proof) })
	}
}

func TestSourceThatIsSlowToLoadDoesNotUseUpTheTimeout(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool { return max(x, 0) >= 0 }, prove.Timeout(100*time.Millisecond))
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}
