package verdict

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// CheckError is what prove.Check panics with.
type CheckError struct{}

func (CheckError) Error() string { return "prove.Check failed" }

// reachingChecks returns ok unless some prove.Check is one that no input gets
// to. Such a check says nothing.
func (q question) reachingChecks(tooLong *term.Term) (v Verdict, ok bool, err error) {
	reached := map[token.Position]*term.Term{} // a loop or helper can get to one in several ways
	var order []token.Position
	for _, c := range q.tr.Checks {
		if reached[c.Pos] == nil {
			reached[c.Pos] = term.False()
			order = append(order, c.Pos)
		}
		reached[c.Pos] = term.Or(reached[c.Pos], c.When)
	}
	for _, pos := range order {
		_, found, err := q.solution(nil, term.Not(tooLong), reached[pos])
		if err != nil {
			return Verdict{}, false, err
		}
		if !found {
			return Verdict{Outcome: CannotProve, Pos: pos, Reason: "no input gets to this check, so it says nothing", Remedy: longerText(q.tr.PastText)}, false, nil
		}
	}
	return Verdict{}, true, nil
}

// longestQuoted is how much text is worth quoting in a message.
const longestQuoted = 40

// longerText says how to cover text, which the code compares with inputs that
// are only covered for fewer bytes. It says nothing if text is empty.
func longerText(text string) string {
	switch {
	case text == "":
		return ""
	case len(text) > longestQuoted:
		return fmt.Sprintf("the code compares text with some of length %d, so try prove.MaxTextLength(%d)", len(text), len(text))
	}
	return fmt.Sprintf("the code compares text with %q, so try prove.MaxTextLength(%d)", text, len(text))
}

// explained shows the check at site as it is written, and what each side of
// its comparison was.
func explained(site *symex.Site, model term.Env) string {
	src := checkSource(site.Pos)
	text := fmt.Sprintf("    %s:%d: %s", filepath.Base(site.Pos.Filename), site.Pos.Line, src.call)
	if site.Compared == nil || !src.isComparison {
		return text
	}
	for i, operand := range site.Compared {
		value, ok := operand.Shown(model)
		if ok && src.sides[i] != value { // no need to say that 0 is 0
			text += fmt.Sprintf("\n        %s is %s", src.sides[i], value)
		}
	}
	return text
}

type source struct {
	call         string
	sides        [2]string
	isComparison bool
}

// checkSource reads the call to prove.Check at pos from its file.
func checkSource(pos token.Position) source {
	found := source{call: "prove.Check"}
	text, err := os.ReadFile(pos.Filename)
	if err != nil {
		return found
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, pos.Filename, text, 0)
	if err != nil {
		return found
	}
	written := func(n ast.Node) string {
		return string(text[fset.Position(n.Pos()).Offset:fset.Position(n.End()).Offset])
	}
	ast.Inspect(file, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok || fset.Position(call.Lparen).Offset != pos.Offset || len(call.Args) != 1 {
			return true
		}
		found.call = written(call)
		if cmp, ok := ast.Unparen(call.Args[0]).(*ast.BinaryExpr); ok && cmp.Op != token.LAND && cmp.Op != token.LOR {
			found.sides, found.isComparison = [2]string{written(cmp.X), written(cmp.Y)}, true
		}
		return false
	})
	return found
}
