// Package locate finds the Go function behind a proof.ForAll call.
//
// When a test calls proof.ForAll(t, func(x int) bool { ... }), the running
// program only holds the compiled function, not its source. locate goes
// back to the source: it loads the package containing the call, type-checks
// it, converts it to SSA, and finds the function passed to ForAll at that
// file and line. symex then reads that function.
package locate

import (
	"fmt"
	"go/token"
	"path/filepath"
	"runtime/debug"
	"sync"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// ForAllPkg and ForAllName identify the function whose calls are searched for.
const (
	ForAllPkg  = "github.com/lordtatty/go-proof/proof"
	ForAllName = "ForAll"
)

// program is one loaded directory: its packages, with tests, in SSA form.
type program struct {
	fset  *token.FileSet
	funcs []*ssa.Function // every function in the directory's packages
	err   error
}

var (
	mu    sync.Mutex
	cache = map[string]*program{} // by directory; loading is slow, so do it once
)

// Property returns the function passed as the property argument to the
// proof.ForAll call at file:line. file must be an absolute path, as
// runtime.Caller reports it.
func Property(file string, line int) (*ssa.Function, error) {
	p := load(filepath.Dir(file))
	if p.err != nil {
		return nil, p.err
	}

	// A call spanning several lines may be reported at any of them, so
	// take the last ForAll call that starts at or before line.
	var best *ssa.Call
	bestLine := 0
	for _, fn := range p.funcs {
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				call, ok := instr.(*ssa.Call)
				if !ok || !isForAll(call.Call.StaticCallee()) {
					continue
				}
				pos := p.fset.Position(call.Pos())
				if !sameFile(pos.Filename, file) || pos.Line > line || pos.Line <= bestLine {
					continue
				}
				best, bestLine = call, pos.Line
			}
		}
	}
	if best == nil {
		return nil, fmt.Errorf("locate: no call to proof.ForAll found at %s:%d", file, line)
	}
	if len(best.Call.Args) != 2 {
		return nil, fmt.Errorf("locate: unexpected proof.ForAll call at %v", p.fset.Position(best.Pos()))
	}

	// The property arrives as an `any`, so it is wrapped in a conversion.
	arg := best.Call.Args[1]
	if mi, ok := arg.(*ssa.MakeInterface); ok {
		arg = mi.X
	}
	switch fn := arg.(type) {
	case *ssa.Function:
		return fn, nil
	case *ssa.MakeClosure:
		return nil, fmt.Errorf("%v: unsupported: property captures variables from the surrounding function", p.fset.Position(fn.Pos()))
	}
	return nil, fmt.Errorf("%v: unsupported: property must be a function literal or a named function", p.fset.Position(best.Pos()))
}

func isForAll(fn *ssa.Function) bool {
	return fn != nil && fn.Pkg != nil && fn.Pkg.Pkg.Path() == ForAllPkg && fn.Name() == ForAllName
}

func sameFile(a, b string) bool {
	a, _ = filepath.Abs(a)
	b, _ = filepath.Abs(b)
	return filepath.Clean(a) == filepath.Clean(b)
}

func load(dir string) *program {
	mu.Lock()
	defer mu.Unlock()
	if p, ok := cache[dir]; ok {
		return p
	}
	p := loadUncached(dir)
	cache[dir] = p
	return p
}

func loadUncached(dir string) *program {
	cfg := &packages.Config{
		Mode: packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles |
			packages.NeedImports | packages.NeedTypes | packages.NeedSyntax |
			packages.NeedTypesInfo | packages.NeedTypesSizes,
		Dir:        dir,
		Tests:      true,
		BuildFlags: buildFlags(),
	}
	pkgs, err := packages.Load(cfg, ".")
	if err != nil {
		return &program{err: fmt.Errorf("locate: loading %s: %w", dir, err)}
	}
	for _, pkg := range pkgs {
		if len(pkg.Errors) > 0 {
			return &program{err: fmt.Errorf("locate: loading %s: %v", dir, pkg.Errors[0])}
		}
	}

	prog, ssaPkgs := ssautil.Packages(pkgs, ssa.InstantiateGenerics)
	prog.Build()

	inDir := map[*ssa.Package]bool{}
	for _, p := range ssaPkgs {
		if p != nil {
			inDir[p] = true
		}
	}
	p := &program{fset: prog.Fset}
	for fn := range ssautil.AllFunctions(prog) {
		if inDir[fn.Pkg] {
			p.funcs = append(p.funcs, fn)
		}
	}
	return p
}

// buildFlags returns the build tags the running test binary was built
// with, such as -tags demo, so the source is loaded with the same files.
func buildFlags() []string {
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return nil
	}
	for _, s := range info.Settings {
		if s.Key == "-tags" && s.Value != "" {
			return []string{"-tags=" + s.Value}
		}
	}
	return nil
}
