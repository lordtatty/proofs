package refute

import "github.com/lordtatty/proofs/internal/sat"

// Contradicts reports whether unit propagation alone contradicts clauses,
// which is what Flaw checks when there are no lemmas.
func Contradicts(clauses [][]sat.Lit) bool {
	k := newKnown(func() bool { return false }, clauses, nil)
	return k.stuck || k.follows(nil, len(k.clauses))
}
