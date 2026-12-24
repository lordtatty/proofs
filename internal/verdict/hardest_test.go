package verdict_test

import (
	"go/token"
	"path/filepath"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/verdict"
)

func TestHardestCallTookMoreThanHalfTheTime(t *testing.T) {
	here, err := filepath.Abs("rules.go")
	require.NoError(t, err)
	at := func(file string, line int, name string, took time.Duration, within *symex.Call) *symex.Call {
		return &symex.Call{Name: name, Pos: token.Position{Filename: file, Line: line}, Took: took, Within: within}
	}
	check := at(here, 1, "check", 90, nil)
	tidy := at(here, 2, "tidy", 80, check)
	lower := at(here, 3, "strings.ToLower", 70, tidy)
	inside := at("/go/src/strings/strings.go", 4, "strings.Map", 69, lower)
	first, second := at(here, 5, "add", 40, nil), at(here, 6, "add", 20, nil)
	outer := at(here, 7, "count", 40, nil)
	again := at(here, 8, "count", 35, outer)

	for name, c := range map[string]struct {
		calls []*symex.Call
		want  *symex.Call
	}{
		"no calls":                     {nil, nil},
		"the innermost in the module":  {[]*symex.Call{check, tidy, lower, inside}, lower},
		"none took half":               {[]*symex.Call{at(here, 1, "a", 50, nil), first}, nil},
		"two calls to one function":    {[]*symex.Call{first, second}, first},
		"a function that calls itself": {[]*symex.Call{outer, again}, nil},
	} {
		t.Run(name, func(t *testing.T) {
			assert.Same(t, c.want, verdict.Hardest(nil, &symex.TooSlowError{Calls: c.calls, Took: 100}, time.Time{}))
		})
	}
}
