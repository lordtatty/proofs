package verdict

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"

	"github.com/lordtatty/proofs/internal/symex"
	"github.com/lordtatty/proofs/internal/term"
)

// CheckError is what prove.Check panics with.
type CheckError struct{}

func (CheckError) Error() string { return "prove.Check failed" }

// reachingChecks returns an input that gets to each prove.Check. If none gets to
// one of them, v is CannotProve, as such a check says nothing.
func (q question) reachingChecks(tooLong *term.Term) (v Verdict, reached []term.Env, err error) {
	whens := map[token.Position]*term.Term{} // a loop or helper can get to one in several ways
	var order []token.Position
	for _, c := range q.tr.Checks {
		if whens[c.Pos] == nil {
			whens[c.Pos] = term.False()
			order = append(order, c.Pos)
		}
		whens[c.Pos] = term.Or(whens[c.Pos], c.When)
	}
	for _, pos := range order {
		model, found, err := q.solution(nil, term.Not(tooLong), whens[pos])
		if err != nil {
			return Verdict{}, nil, err
		}
		if !found {
			return Verdict{Outcome: CannotProve, Pos: pos, Reason: "no input gets to this check, so it says nothing", Remedy: longerText(q.tr.PastText)}, nil, nil
		}
		reached = append(reached, model)
	}
	return Verdict{Outcome: Proved}, reached, nil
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

// explained shows the check at site as it is written, and what it compared, or
// called a function with.
func explained(site *symex.Site, model term.Env) string {
	src := checkSource(site.Pos)
	text := fmt.Sprintf("    %s:%d: %s", filepath.Base(site.Pos.Filename), site.Pos.Line, src.call)
	if site.Compared == nil || src.offset != site.Compared.Pos.Offset || src.file != site.Compared.Pos.Filename {
		return text // it is worked out somewhere else
	}
	var names, values []string
	for _, o := range site.Compared.Operands {
		names, values = append(names, src.nameOf(o.Index)), append(values, o.Shown(model).Text)
	}
	if ops := site.Compared.Operands; site.Compared.Deeply {
		path, a, b := ops[0].Shown(model).FirstDifference(ops[1].Shown(model))
		names, values = []string{partOf(names[0], path), partOf(names[1], path)}, []string{a.Text, b.Text}
	}
	var last string
	for i, name := range names {
		value := values[i]
		line := fmt.Sprintf("\n        %s is %s", name, value)
		if name != "" && name != value && line != last { // no need to say that 0 is 0
			text, last = text+line, line
		}
	}
	return text
}

// partOf returns how to write the part that path leads to, from the value
// written as whole.
func partOf(whole string, path []string) string {
	for i, name := range path {
		switch {
		case name == "*" && i == len(path)-1:
			whole = "*" + whole
		case name == "*":
			whole = "(*" + whole + ")"
		default:
			whole += name
		}
	}
	return whole
}

// source is how a call to prove.Check is written.
type source struct {
	call string

	// The comparison or call that it is given: where its operator or opening
	// parenthesis is, and its two sides or arguments.
	file     string
	offset   int
	args     []string
	receiver string // what a method is called on, or the function's package
}

// nameOf returns how operand i is written, or "" for code that isn't worth
// showing a value for.
func (s source) nameOf(i int) string {
	switch {
	case i == symex.Receiver:
		return shortened(s.receiver)
	case i < len(s.args):
		return shortened(s.args[i])
	}
	return ""
}

// shortened returns just the start of code that takes more than one line.
func shortened(code string) string {
	first, _, more := strings.Cut(code, "\n")
	if more {
		return strings.TrimSpace(first) + "...}"
	}
	return first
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
		found.call, found.file = written(call), pos.Filename
		cond := ast.Unparen(call.Args[0])
		for not, ok := cond.(*ast.UnaryExpr); ok; not, ok = cond.(*ast.UnaryExpr) {
			cond = ast.Unparen(not.X)
		}
		switch cond := cond.(type) {
		case *ast.BinaryExpr:
			found.offset, found.args = fset.Position(cond.OpPos).Offset, []string{written(cond.X), written(cond.Y)}
		case *ast.CallExpr:
			found.offset = fset.Position(cond.Lparen).Offset
			for _, arg := range cond.Args {
				if _, isFunc := arg.(*ast.FuncLit); isFunc {
					found.args = append(found.args, "")
					continue
				}
				found.args = append(found.args, written(arg))
			}
			if method, ok := ast.Unparen(cond.Fun).(*ast.SelectorExpr); ok {
				found.receiver = written(method.X)
			}
		}
		return false
	})
	return found
}
