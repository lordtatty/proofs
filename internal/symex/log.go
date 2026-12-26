package symex

import (
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// logCall models the functions of package log that write to its standard logger. What they
// write goes to a file, such as os.Stderr, where no Go code sees it. So all that matters is
// what printing the arguments does, and whether the function returns.
func (ex *exec) logCall(c modelledCall) (value, bool) {
	name, _ := strings.CutPrefix(c.name, "log.")
	kind := strings.TrimSuffix(strings.TrimSuffix(name, "ln"), "f")
	if name == c.name || !slices.Contains([]string{"Print", "Fatal", "Panic"}, kind) {
		return nil, false
	}
	if !hasSource(c.callee) { // redirectsLog needs that of every package
		panic(noSource(c.callee, ex.fn, c.pos()))
	}
	if by := redirectsLog(c.callee.Pkg); by != "" {
		unsupported(ex.fn, c.pos(), c.name+", as "+by+" may send what it writes to code that does something with it")
	}
	ex.t.logs = true
	for _, arg := range ex.interfacesIn(c.n, c.args[len(c.args)-1].(*sliceVal), c.pos()) {
		ex.printsQuietly(c.n, c.name, arg, c.pos())
		for obj := range reachableFrom(c.n.mem, func(value) {}, arg) {
			c.n.mem.used(target{when: term.True(), obj: obj}, reads)
		}
	}
	switch kind {
	case "Fatal":
		ex.limitAt(c.n, term.True(), Site{
			Pos:    position(ex.fn, c.pos()),
			Reason: c.name + " stops the whole program",
			Remedy: "return an error instead, or rule this out with prove.Given",
		})
		c.n.reach = term.False()
	case "Panic":
		var with *interfaceVal
		if ex.t.defers > 0 {
			with = holding(types.Typ[types.String], ex.logged(c))
		}
		ex.panicWith(c.n, term.True(), c.pos(), c.name+" is called", with)
		c.n.reach = term.False()
	}
	return nil, true
}

// logged is the text that c, a call to log.Panic or the like, panics with.
func (ex *exec) logged(c modelledCall) *sliceVal {
	if c.name == "log.Panicf" {
		return ex.sprintf(c)
	}
	return ex.sprint(c, c.name == "log.Panicln")
}

// verdictPkg is a package that sends the log elsewhere for a while, and does nothing with it.
const verdictPkg = "github.com/lordtatty/proofs/internal/verdict"

// redirectsLog returns the name of a function that the program uses and that may make the
// standard logger of log, which is package log, write to anything but a file or io.Discard.
// It returns "" if there is none.
func redirectsLog(log *ssa.Package) string {
	isUnused := func(pkg *ssa.Package, name string, but func(ssa.Instruction) bool) bool {
		fn := pkg.Func(name)
		return fn == nil || everyUse(fn, fn.Object(), func(instr ssa.Instruction) bool {
			_, isNote := instr.(*ssa.DebugRef)
			return isNote || but(instr)
		})
	}
	never := func(ssa.Instruction) bool { return false }
	switch slog := log.Prog.ImportedPackage("log/slog"); {
	case !isUnused(log, "SetOutput", setsLogToFile):
		return "log.SetOutput"
	case !isUnused(log, "Default", never): // which has a SetOutput method
		return "log.Default"
	case slog != nil && !isUnused(slog, "SetDefault", never):
		return "slog.SetDefault"
	}
	return ""
}

// setsLogToFile reports whether instr, which uses log.SetOutput, is sure to make the log go
// to a file or io.Discard.
func setsLogToFile(instr ssa.Instruction) bool {
	switch by := instr.Parent(); by.String() {
	case "log/slog.SetDefault": // redirectsLog looks for uses of it
		return true
	default:
		if by.Pkg != nil && by.Pkg.Pkg.Path() == verdictPkg {
			return true
		}
	}
	call, ok := instr.(ssa.CallInstruction)
	if !ok || call.Common().StaticCallee() == nil || call.Common().StaticCallee().String() != "log.SetOutput" {
		return false
	}
	switch to := call.Common().Args[0].(type) {
	case *ssa.MakeInterface:
		return to.X.Type().String() == "*os.File"
	case *ssa.UnOp:
		g, ok := to.X.(*ssa.Global)
		return ok && g.String() == "io.Discard" && isNeverSet(g)
	}
	return false
}

// isNeverSet reports whether g always holds its first value.
func isNeverSet(g *ssa.Global) bool {
	start := g.Pkg.Func("init")
	u := &uses{seen: map[ssa.Value]bool{}, copies: map[ssa.Value]bool{}}
	return hasSource(start) && u.onlyRead(g, settingUp(start, g))
}
