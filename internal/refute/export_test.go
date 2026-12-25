package refute

import "github.com/lordtatty/proofs/internal/sat"

// Contradicts reports whether unit propagation alone contradicts clauses,
// which is what Flaw checks when there are no lemmas.
func Contradicts(clauses [][]sat.Lit) bool {
	k := newKnown(func() bool { return false }, clauses, nil)
	return k.stuck || k.follows(nil, len(k.clauses))
}

// NotFollowing returns which lemmas, by number, don't follow from what hints says that they
// do.
func NotFollowing(hints [][]int32, clauses, lemmas [][]sat.Lit) []int {
	k := newKnown(func() bool { return false }, clauses, lemmas)
	var wrong []int
	for i, lemma := range lemmas {
		if !k.stuck && !k.followsFrom(hints[i], lemma, len(clauses)+i) {
			wrong = append(wrong, i)
		}
	}
	return wrong
}
