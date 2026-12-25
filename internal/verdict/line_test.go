package verdict_test

import (
	"go/token"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/verdict"
)

func TestUnsupportedCodeIsShownAtTheLastLineInTheModule(t *testing.T) {
	shop := t.TempDir()
	library := t.TempDir()
	for _, file := range []string{
		filepath.Join(shop, "go.mod"),
		filepath.Join(shop, "tools", "go.mod"),
		filepath.Join(library, "src", "go.mod"),
		filepath.Join(library, "money@v1.2.0", "go.mod"),
	} {
		require.NoError(t, os.MkdirAll(filepath.Dir(file), 0o700))
		require.NoError(t, os.WriteFile(file, nil, 0o600))
	}
	t.Chdir(shop)
	at := func(file string, line int) token.Position { return token.Position{Filename: file, Line: line} }
	mine := filepath.Join(shop, "cart", "cart.go")
	index := filepath.Join(library, "src", "strings", "strings.go")
	money := filepath.Join(library, "money@v1.2.0", "format", "money.go")
	vendored := filepath.Join(shop, "vendor", "example.com", "money", "money.go")
	cached := filepath.Join(shop, ".cache", "money@v0.1.0", "money.go")
	tool := filepath.Join(shop, "tools", "tool.go")

	total := &symex.Call{Name: "cart.Total", Pos: at(mine, 3)}
	parse := &symex.Call{Name: "money.Parse", Pos: at(mine, 20), Within: total}
	inside := func(file string) *symex.Call {
		return &symex.Call{Name: "strings.Index", Pos: at(file, 40), Within: parse}
	}
	const moveItOut = "to prove the rest, move that call out of the code being proved"
	for name, c := range map[string]struct {
		pos  token.Position
		by   *symex.Call
		want verdict.Verdict
	}{
		"in the module":        {at(mine, 21), total, verdict.Verdict{Pos: at(mine, 21), Reason: "unsupported: channels"}},
		"in Go's library":      {at(index, 5), inside(mine), verdict.Verdict{Pos: at(mine, 40), Reason: "unsupported in the call to strings.Index (strings/strings.go:5): channels", Remedy: moveItOut}},
		"by way of a module":   {at(index, 5), inside(money), verdict.Verdict{Pos: at(mine, 20), Reason: "unsupported in the call to money.Parse (strings/strings.go:5): channels", Remedy: moveItOut}},
		"in another module":    {at(money, 5), parse, verdict.Verdict{Pos: at(mine, 20), Reason: "unsupported in the call to money.Parse (money@v1.2.0/format/money.go:5): channels", Remedy: moveItOut}},
		"in a vendored one":    {at(vendored, 5), parse, verdict.Verdict{Pos: at(mine, 20), Reason: "unsupported in the call to money.Parse (" + filepath.Base(shop) + "/vendor/example.com/money/money.go:5): channels", Remedy: moveItOut}},
		"in a cache inside":    {at(cached, 5), parse, verdict.Verdict{Pos: at(mine, 20), Reason: "unsupported in the call to money.Parse (" + filepath.Base(shop) + "/.cache/money@v0.1.0/money.go:5): channels", Remedy: moveItOut}},
		"in a module inside":   {at(tool, 5), parse, verdict.Verdict{Pos: at(mine, 20), Reason: "unsupported in the call to money.Parse (tools/tool.go:5): channels", Remedy: moveItOut}},
		"in code with no line": {token.Position{}, parse, verdict.Verdict{Pos: at(mine, 20), Reason: "unsupported in the call to money.Parse: channels", Remedy: moveItOut}},
		"not by a call":        {at(index, 5), nil, verdict.Verdict{Pos: at(index, 5), Reason: "unsupported: channels"}},
	} {
		t.Run(name, func(t *testing.T) {
			c.want.Outcome = verdict.CannotProve
			assert.Equal(t, c.want, verdict.Unsupported(&symex.UnsupportedError{Pos: c.pos, What: "channels", By: c.by}))
		})
	}
}
