package symex_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/go-proof/internal/symex"
)

const liveSrc = `package p

func here() {}

func Straight(before, after int) int {
	before++
	here()
	return after
}

func Branch(ifTrue, never int, c bool) int {
	here()
	if c {
		return ifTrue
	}
	return 0
}

func Loop(n, everyRound, once int) (s int) {
	s = once
	for i := 0; i < n; i++ {
		s += everyRound
		if s > 100 {
			s = 0
		}
		here()
	}
	return s
}

func Choice(taken, other int, c bool) int {
	x := other
	if c {
		here()
		x = taken
	}
	return x
}
`

func TestOnlyWhatIsReadLaterIsStillInUse(t *testing.T) {
	assert.Equal(t, []string{"after"}, symex.LiveAfterCall(build(t, liveSrc).Func("Straight"), "here"))
}

func TestWhatOnlyOneBranchReadsIsStillInUse(t *testing.T) {
	assert.Equal(t, []string{"ifTrue", "c"}, symex.LiveAfterCall(build(t, liveSrc).Func("Branch"), "here"))
}

func TestWhatTheNextRoundOfALoopReadsIsStillInUse(t *testing.T) {
	assert.Equal(t, []string{"n", "everyRound"}, symex.LiveAfterCall(build(t, liveSrc).Func("Loop"), "here"))
}

func TestWherePathsJoinOnlyTheValueFromThisPathIsStillInUse(t *testing.T) {
	assert.Equal(t, []string{"taken"}, symex.LiveAfterCall(build(t, liveSrc).Func("Choice"), "here"))
}
