package prove_test

import (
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
		"to follow recursion": func(r *recorder) {
			prove.ForAll(r, func(a, b int) bool {
				prove.Given(a > 0 && b > 0)
				return greatestCommonDivisor(a, b) > 0
			}, prove.Timeout(time.Second/2))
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

func TestSourceThatIsSlowToLoadDoesNotUseUpTheTimeout(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, func(x int) bool { return max(x, 0) >= 0 }, prove.Timeout(100*time.Millisecond))
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Empty(t, r.errors)
}
