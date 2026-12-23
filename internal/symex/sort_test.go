package symex_test

import (
	"fmt"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// TestEveryConsistentOrderingHasASortedOrder proves, for any less on up to
// four elements, that keeping equal elements in their order sorts them
// whenever less is a consistent ordering. So sort.Slice always has an answer
// to choose, and a proof can't pass by having none.
func TestEveryConsistentOrderingHasASortedOrder(t *testing.T) {
	const most = 4
	less := make([][]*term.Term, most)
	for i := range less {
		less[i] = make([]*term.Term, most)
		for j := range less[i] {
			less[i][j] = term.Var(fmt.Sprintf("less%d_%d", i, j), term.Bool)
		}
	}
	length := term.Var("length", term.BV(64))
	sorted, consistent := symex.StableOrderIsSorted(less, length)
	_, found, err := solve.Simplest(time.Now().Add(60*time.Second), nil,
		term.Ule(length, term.Int(64, most)), consistent, term.Not(sorted))
	require.NoError(t, err)
	require.False(t, found, "some consistent ordering has no sorted order")
}
