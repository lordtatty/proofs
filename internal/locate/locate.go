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
	"maps"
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

// Finder finds properties, and remembers the source it has loaded, as
// loading is slow. The zero value is ready to use, by several goroutines.
type Finder struct {
	// AllSource loads the source of packages outside the module too, such
	// as the standard library. It takes about a second.
	AllSource bool

	mu     sync.Mutex
	loaded map[string]*program // by directory
}

// Property returns the function passed as the property argument to the
// proof.ForAll call at file:line. file must be an absolute path, as
// runtime.Caller reports it.
func (f *Finder) Property(file string, line int) (*ssa.Function, error) {
	p := f.program(filepath.Dir(file))
	if p.err != nil {
		return nil, p.err
	}

	// A call spanning several lines may be reported at any of them, so
	// take the last ForAll call that starts at or before line.
	var best *ssa.Call
	var bestPos token.Position
	shared := false // whether another call starts on the same line as best
	for _, fn := range p.funcs {
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				call, ok := instr.(*ssa.Call)
				if !ok || !isForAll(call.Call.StaticCallee()) {
					continue
				}
				pos := p.fset.Position(call.Pos())
				if !sameFile(pos.Filename, file) || pos.Line > line || pos.Line < bestPos.Line {
					continue
				}
				if pos.Line == bestPos.Line {
					// The same call turns up twice if its package is also
					// loaded with its tests.
					shared = shared || pos.Column != bestPos.Column
					continue
				}
				best, bestPos, shared = call, pos, false
			}
		}
	}
	if best == nil {
		return nil, fmt.Errorf("locate: no call to proof.ForAll found at %s:%d", file, line)
	}
	if shared {
		return nil, fmt.Errorf("%s:%d: more than one call to proof.ForAll on this line; put each on its own line", file, bestPos.Line)
	}
	if len(best.Call.Args) < 2 {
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

// program returns the source in dir, loading it the first time.
func (f *Finder) program(dir string) *program {
	f.mu.Lock()
	defer f.mu.Unlock()
	if p, ok := f.loaded[dir]; ok {
		return p
	}
	if f.loaded == nil {
		f.loaded = map[string]*program{}
	}
	f.loaded[dir] = load(dir, f.AllSource)
	return f.loaded[dir]
}

func load(dir string, allSource bool) *program {
	cfg := &packages.Config{
		Mode:       packages.NeedName | packages.NeedImports | packages.NeedDeps | packages.NeedModule,
		Dir:        dir,
		Tests:      true,
		BuildFlags: buildFlags(),
	}
	listed, err := packages.Load(cfg, ".")
	if err != nil {
		return &program{err: fmt.Errorf("locate: loading %s: %w", dir, err)}
	}
	isInDir := map[string]bool{} // by package ID
	for _, pkg := range listed {
		isInDir[pkg.ID] = true
	}

	// Name the module's packages, so as to load only their source.
	cfg.Mode = packages.NeedName | packages.NeedFiles | packages.NeedCompiledGoFiles |
		packages.NeedImports | packages.NeedTypes | packages.NeedSyntax |
		packages.NeedTypesInfo | packages.NeedTypesSizes
	paths := []string{"."}
	isWanted := maps.Clone(isInDir)
	packages.Visit(listed, nil, func(pkg *packages.Package) {
		if isInDir[pkg.ID] || pkg.Module == nil || !pkg.Module.Main {
			return
		}
		isWanted[pkg.ID] = true
		paths = append(paths, pkg.PkgPath)
		if pkg.ID != pkg.PkgPath {
			// Go compiles it again for this test, as it imports the package
			// under test. That copy can't be named, only loaded with all else.
			cfg.Mode |= packages.NeedDeps
		}
	})
	if allSource {
		cfg.Mode |= packages.NeedDeps
	}
	loaded, err := packages.Load(cfg, paths...)
	if err != nil {
		return &program{err: fmt.Errorf("locate: loading %s: %w", dir, err)}
	}
	var pkgs []*packages.Package
	packages.Visit(loaded, nil, func(pkg *packages.Package) {
		if isWanted[pkg.ID] || allSource {
			pkgs = append(pkgs, pkg)
		}
	})
	for _, pkg := range pkgs {
		if isWanted[pkg.ID] && len(pkg.Errors) > 0 {
			return &program{err: fmt.Errorf("locate: loading %s: %v", dir, pkg.Errors[0])}
		}
	}

	// Packages outside the module are left for symex to build when something
	// calls them, as there are many.
	prog, ssaPkgs := ssautil.Packages(pkgs, ssa.InstantiateGenerics)
	inDir := map[*ssa.Package]bool{}
	for i, p := range ssaPkgs {
		if p != nil && isWanted[pkgs[i].ID] {
			p.Build()
			inDir[p] = isInDir[pkgs[i].ID]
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
