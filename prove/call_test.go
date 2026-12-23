package prove_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

func lowBit(x int) bool    { return x&1 < 2 }
func isntSeven(x int) bool { return x != 7 }

// limit has a property that is a method.
type limit struct{ most int }

func (l limit) isBelow(x int) bool { return x < l.most }

// Each test proves something true first, which a call that can't be found by
// its line must not be taken for.

func TestDeferredProofIsNotTakenForAnEarlierOne(t *testing.T) {
	r := newRecorder(t)
	func() {
		prove.ForAll(r, lowBit)
		defer prove.ForAll(r, isntSeven)
	}()
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Regexp(t, `^cannot prove: unsupported: can't find where this proof is given the function at call_test\.go:12; call package prove directly, by name and without defer$`, r.errors[0])
	}
}

func TestProofThroughAVariableIsNotTakenForAnEarlierOne(t *testing.T) {
	r := newRecorder(t)
	ways := []func(testing.TB, any, ...prove.Option){prove.ForAll}
	prove.ForAll(r, lowBit)
	ways[0](r, isntSeven)
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Len(t, r.errors, 1)
}

func TestSameThroughAVariableIsNotTakenForAnEarlierOne(t *testing.T) {
	for name, second := range map[string]func(int) bool{"first differs": lowBit, "second differs": isntSeven} {
		t.Run(name, func(t *testing.T) {
			r := newRecorder(t)
			ways := []func(testing.TB, any, any, ...prove.Option){prove.Same}
			prove.Same(r, lowBit, second)
			ways[0](r, isntSeven, lowBit)
			assert.NotContains(t, r.logs[min(1, len(r.logs)):], "proved for all inputs")
			assert.NotEmpty(t, r.errors)
		})
	}
}

func TestMethodOfAValueAsAPropertyIsNotProved(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, limit{most: 7}.isBelow)
	assert.Empty(t, r.logs)
	if assert.Len(t, r.errors, 1) {
		assert.Contains(t, r.errors[0], "property must not be a method of a value; call the method in a function literal")
	}
}

func TestMethodExpressionAsAPropertyIsFound(t *testing.T) {
	r := newRecorder(t)
	prove.ForAll(r, limit.isBelow)
	assert.Equal(t, []string{"counterexample: l = {most:0}, x = 0"}, r.errors)
}

func TestDeferredProofWithChecksIsNotTakenForAnEarlierOne(t *testing.T) {
	r := newRecorder(t)
	func() {
		prove.ForAll(r, func(x int) { prove.Check(lowBit(x)) })
		defer prove.ForAll(r, func(x int) { prove.Check(isntSeven(x)) })
	}()
	assert.Equal(t, []string{"proved for all inputs"}, r.logs)
	assert.Len(t, r.errors, 1)
}
