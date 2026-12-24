package verdict

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"time"

	"github.com/lordtatty/proofs/internal/solve"
	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// ShownToCoverage returns proved, the verdict on prop translated as tr, after
// running prop on a few of the inputs it covers: enough to run all the code in
// the module that any of them reaches. Go's coverage only counts code that
// runs, so this is how it gets to count what a proof reaches. It also says
// whether it finished by deadline.
//
// The proof says that prop holds for each of them. If it doesn't, the verdict is
// an internal error.
func ShownToCoverage(prop reflect.Value, tr *symex.Translation, deadline time.Time, proved Verdict) (v Verdict, finished bool, err error) {
	q := question{tr: tr, deadline: deadline}
	left := arrivalsInModule(tr)
	for {
		next := term.False()
		for _, when := range left {
			next = term.Or(next, when)
		}
		model, found, err := q.solution(nil, term.Not(anyOf(tr.LongInputs)), term.Not(anyOf(tr.Elsewhere)), next)
		if errors.Is(err, solve.ErrOutOfTime) {
			return proved, false, nil
		}
		if err != nil || !found {
			return proved, true, err
		}
		args, inside := goArgs(tr, prop, model)
		inputs := described(tr.Params, args, inside) // before prop can change them
		if why := disagreement(prop, args); why != "" {
			return Verdict{Outcome: InternalError, Inputs: inputs, Reason: why}, true, nil
		}
		var still []*term.Term
		for i, happens := range term.EvalAll(left, model) {
			if happens == 0 {
				still = append(still, left[i])
			}
		}
		left = still
	}
}

// disagreement runs prop, which is proved, and says what went wrong, or returns
// "" if it held. When prop uses a row of a table, args may be for
// another row than the test has got to, and Given may leave them out. The test
// runs the same args again when it gets to their row.
func disagreement(prop reflect.Value, args []reflect.Value) string {
	returned, panicked := recheckCall(prop, args)
	switch {
	case panicked == LeftOut:
		return ""
	case panicked != nil:
		return fmt.Sprint("panics: ", panicked)
	case !returned:
		return "returns false"
	}
	return ""
}

// arrivalsInModule returns when each piece of the module's own code is reached,
// other than its tests.
func arrivalsInModule(tr *symex.Translation) []*term.Term {
	root := moduleRoot()
	var whens []*term.Term
	for _, a := range tr.Arrivals {
		if isBeneath(root, a.File) && !strings.HasSuffix(a.File, "_test.go") {
			whens = append(whens, a.When)
		}
	}
	return whens
}

// isBeneath reports whether file is in dir or a directory in it.
func isBeneath(dir, file string) bool {
	rel, err := filepath.Rel(dir, file)
	return err == nil && filepath.IsLocal(rel)
}

// moduleRoot returns the directory of the module being tested. Go runs the
// tests of a package in its own directory.
func moduleRoot() string {
	start, err := os.Getwd()
	if err != nil {
		return ""
	}
	for dir := start; ; dir = filepath.Dir(dir) {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir
		}
		if filepath.Dir(dir) == dir {
			return start
		}
	}
}
