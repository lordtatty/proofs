package symex_test

import (
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/go-proof/internal/symex"
	"github.com/lordtatty/go-proof/internal/term"
)

func num(n int64) *term.Term { return term.Int(8, n) }

// held returns the numbers vals come to when the unknowns c and i are as given.
func held(vals []*term.Term, c, i uint64) []uint64 {
	var nums []uint64
	for _, v := range vals {
		nums = append(nums, term.Eval(v, term.Env{"c": c, "i": i}))
	}
	return nums
}

var (
	c = term.Var("c", term.Bool)
	i = term.Var("i", term.BV(64))
)

func TestStoringThroughAPointerChangesOnlyTheElementItPointsAt(t *testing.T) {
	// given an array and an unknown index
	mem, a := symex.Memory{}, &symex.Object{}
	mem.Put(a, num(1), num(2), num(3))

	// when storing at that index
	mem.Store(symex.Element(a, i, 3), num(9))

	// then the other elements are left alone, and all are past the end
	assert.Equal(t, []uint64{9, 2, 3}, held(mem.Contents(a), 0, 0))
	assert.Equal(t, []uint64{1, 2, 9}, held(mem.Contents(a), 0, 2))
	assert.Equal(t, []uint64{1, 2, 3}, held(mem.Contents(a), 0, 3))
}

func TestStoringThroughAPointerToEitherOfTwoVariablesChangesTheRightOne(t *testing.T) {
	// given a pointer to a or b, depending on c
	mem, a, b := symex.Memory{}, &symex.Object{}, &symex.Object{}
	mem.Put(a, num(1))
	mem.Put(b, num(2))
	first := term.Int(64, 0)
	p := symex.Either(c, symex.Element(a, first, 1), symex.Element(b, first, 1))

	// when storing through it
	mem.Store(p, num(9))

	// then only that one changes
	both := append(mem.Contents(a), mem.Contents(b)...)
	assert.Equal(t, []uint64{9, 2}, held(both, 1, 0))
	assert.Equal(t, []uint64{1, 9}, held(both, 0, 0))
}

func TestLoadingThroughAPointerToEitherOfTwoVariablesReadsTheRightOne(t *testing.T) {
	mem, a, b := symex.Memory{}, &symex.Object{}, &symex.Object{}
	mem.Put(a, num(1))
	mem.Put(b, num(2))
	first := term.Int(64, 0)

	got := mem.Load(symex.Either(c, symex.Element(a, first, 1), symex.Element(b, first, 1)))

	assert.Equal(t, []uint64{1}, held([]*term.Term{got}, 1, 0))
	assert.Equal(t, []uint64{2}, held([]*term.Term{got}, 0, 0))
}

func TestElementOfASliceIsCountedFromWhereTheSliceStarts(t *testing.T) {
	mem, a := symex.Memory{}, &symex.Object{}
	mem.Put(a, num(1), num(2), num(3))

	got := mem.Load(mem.Slot(a, term.Int(64, 1), i))

	assert.Equal(t, []uint64{2}, held([]*term.Term{got}, 0, 0))
	assert.Equal(t, []uint64{3}, held([]*term.Term{got}, 0, 1))
}

func TestWhereTwoPathsJoinEachVariableHoldsWhatItsPathLeft(t *testing.T) {
	// given a variable changed on one path, and one made on only the other
	a, made := &symex.Object{}, &symex.Object{}
	left, right := symex.Memory{}, symex.Memory{}
	left.Put(a, num(1))
	right.Put(a, num(2))
	right.Put(made, num(5))

	// when the paths join
	mem := symex.Merged(c, left, right)

	// then the changed one depends on the path, and the other is kept
	assert.Equal(t, []uint64{1}, held(mem.Contents(a), 1, 0))
	assert.Equal(t, []uint64{2}, held(mem.Contents(a), 0, 0))
	assert.Equal(t, []uint64{5}, held(mem.Contents(made), 0, 0))
}

func TestOnlyAnArrayOfUnknownLengthIsGivenMoreRoom(t *testing.T) {
	mem, known, unknown := symex.Memory{}, &symex.Object{}, symex.Growing()
	mem.Put(known, num(1))
	mem.Put(unknown, num(1))

	mem.MakeRoom(known, num(7))
	mem.MakeRoom(unknown, num(7))

	assert.Equal(t, []uint64{1}, held(mem.Contents(known), 0, 0))
	assert.Equal(t, []uint64{1, 7}, held(mem.Contents(unknown), 0, 0))
}
