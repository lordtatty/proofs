package verdict

import (
	"fmt"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/lordtatty/proofs/internal/symex"
)

// Unsupported is the verdict when a property needs code that symex can't
// translate, or when it may have a data race before that.
func Unsupported(e *symex.UnsupportedError) Verdict {
	if e.Race != nil {
		return cannotProve(e.Race)
	}
	pos, through := inModule(e.Pos, e.By)
	if through == "" {
		return Verdict{Outcome: CannotProve, Pos: pos, Reason: "unsupported: " + e.What}
	}
	return Verdict{
		Outcome: CannotProve,
		Pos:     pos,
		Reason:  "unsupported " + through + ": " + e.What,
		Remedy:  "to prove the rest, move that call out of the code being proved",
	}
}

// placed returns where to show site, and its reason, which says so if it is in a
// call to code outside the module.
func placed(site *symex.Site) (pos token.Position, reason string) {
	pos, through := inModule(site.Pos, site.By)
	if through == "" {
		return pos, site.Reason
	}
	return pos, site.Reason + ", " + through
}

// inModule returns the line of the module being tested to show for something at
// pos, found while following the call by. If pos is in another module or in Go's
// own source, that is the last line of this module on the way there, and through
// says which call it makes and where that leads. Nobody can change the code at
// pos, or knows from there how the property got to it.
func inModule(pos token.Position, by *symex.Call) (line token.Position, through string) {
	root := moduleRoot()
	if isIn(root, pos.Filename) {
		return pos, ""
	}
	for c := by; c != nil; c = c.Within {
		if !isIn(root, c.Pos.Filename) {
			continue
		}
		through = "in the call to " + c.Name
		if pos.IsValid() {
			through += fmt.Sprintf(" (%s:%d)", shortName(pos.Filename), pos.Line)
		}
		return c.Pos, through
	}
	return pos, ""
}

// isIn reports whether file is part of the module in root, rather than of
// another that is kept in a directory of it, as with go mod vendor.
func isIn(root, file string) bool {
	if !isBeneath(root, file) || moduleOf(filepath.Dir(file)) != root {
		return false
	}
	rel, _ := filepath.Rel(root, file)
	return !slices.ContainsFunc(strings.Split(filepath.ToSlash(rel), "/"), func(dir string) bool {
		return dir == "vendor" || strings.Contains(dir, "@v") // as in a module cache, where old modules have no go.mod
	})
}

// shortName returns how to name a file of another module: from its root, as in
// "strings/strings.go", and with the root's own name unless it is Go's library.
func shortName(file string) string {
	root := moduleOf(filepath.Dir(file))
	if filepath.Base(root) != "src" {
		root = filepath.Dir(root)
	}
	rel, err := filepath.Rel(root, file)
	if err != nil {
		return file
	}
	return filepath.ToSlash(rel)
}

// moduleOf returns the directory of the module that dir is in, or dir if it isn't
// in one.
func moduleOf(dir string) string {
	for d := dir; ; d = filepath.Dir(d) {
		if _, err := os.Stat(filepath.Join(d, "go.mod")); err == nil {
			return d
		}
		if filepath.Dir(d) == d {
			return dir
		}
	}
}
