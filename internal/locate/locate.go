// Package locate finds the Go functions behind a prove.ForAll or prove.Same call.
//
// When a test calls prove.ForAll(t, func(x int) bool { ... }), the running
// program only holds the compiled function, not its source. locate goes
// back to the source: it loads the package containing the call, type-checks
// it, converts it to SSA, and finds the function passed to ForAll at that
// file and line. symex then reads that function.
package locate

import (
	"encoding/json"
	"errors"
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"sync"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// proofPkg is the package whose calls are searched for.
const proofPkg = "github.com/lordtatty/proofs/prove"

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
// prove.ForAll call at file:line. file must be an absolute path, as
// runtime.Caller reports it.
func (f *Finder) Property(file string, line int) (*ssa.Function, error) {
	funcs, err := f.funcsGivenTo("ForAll", 1, file, line)
	if err != nil {
		return nil, err
	}
	return funcs[0], nil
}

// Pair returns the two functions passed to the prove.Same call at file:line,
// as Property does for prove.ForAll.
func (f *Finder) Pair(file string, line int) (first, second *ssa.Function, err error) {
	funcs, err := f.funcsGivenTo("Same", 2, file, line)
	if err != nil {
		return nil, nil, err
	}
	return funcs[0], funcs[1], nil
}

// funcsGivenTo returns the count functions that follow the testing.TB in the
// call at file:line of the function called name in package prove.
func (f *Finder) funcsGivenTo(name string, count int, file string, line int) ([]*ssa.Function, error) {
	p := f.program(filepath.Dir(file))
	if p.err != nil {
		return nil, p.err
	}
	call, pos, err := p.callAt(name, file, line)
	if err != nil {
		return nil, err
	}
	if len(call.Call.Args) <= count {
		return nil, fmt.Errorf("locate: unexpected prove.%s call at %v", name, pos)
	}

	var funcs []*ssa.Function
	for _, arg := range call.Call.Args[1 : 1+count] {
		// It arrives as an `any`, so it is wrapped in a conversion.
		if mi, ok := arg.(*ssa.MakeInterface); ok {
			arg = mi.X
		}
		switch fn := arg.(type) {
		case *ssa.Function:
			funcs = append(funcs, fn)
		case *ssa.MakeClosure:
			made := fn.Fn.(*ssa.Function)
			if made.Parent() == nil {
				return nil, fmt.Errorf("%v: unsupported: property must not be a method of a value; call the method in a function literal", pos)
			}
			funcs = append(funcs, made)
		default:
			return nil, fmt.Errorf("%v: unsupported: property must be a function literal or a named function", pos)
		}
	}
	return funcs, nil
}

// Confirm returns why fn, found for a call to package prove, isn't the source of
// running, the function that the call was really given, or nil if it is. The two
// differ if the call isn't written as one, as with defer prove.ForAll(t, f) or
// through a variable: an earlier call is then found in its place.
func Confirm(fn *ssa.Function, running reflect.Value) error {
	if method, ok := fn.Object().(*types.Func); ok && fn.Syntax() == nil && fn.Synthetic != "" {
		if called := fn.Prog.FuncValue(method); called != nil {
			fn = called // fn only calls it, as T.Method does
		}
	}
	src := fn.Syntax()
	if src == nil && len(fn.Blocks) == 0 {
		return nil // its source isn't loaded, so nothing can be proved from it
	}
	at := firstLine(running)
	if src != nil {
		start, end := fn.Prog.Fset.Position(src.Pos()), fn.Prog.Fset.Position(src.End())
		if isFile(start.Filename, at.File) && start.Line <= at.Line && at.Line <= end.Line {
			return nil
		}
	}
	return fmt.Errorf("unsupported: can't find where this proof is given the function at %s:%d; call package prove directly, by name and without defer", filepath.Base(at.File), at.Line)
}

// firstLine returns where the code of the function fn starts, which may be
// past the line that declares it.
func firstLine(fn reflect.Value) runtime.Frame {
	frames := runtime.CallersFrames([]uintptr{runtime.FuncForPC(fn.Pointer()).Entry() + 1})
	for {
		// It may start with a call that was inlined, and fn comes after that.
		if f, more := frames.Next(); !more {
			return f
		}
	}
}

// callAt returns the call to the proof function name at file:line. A call
// spanning several lines may be reported at any of them, so it is the last
// such call that starts at or before line.
func (p *program) callAt(name, file string, line int) (*ssa.Call, token.Position, error) {
	var best *ssa.Call
	var bestPos token.Position
	shared := false // whether another call starts on the same line as best
	for _, call := range p.callsTo(name) {
		pos := p.fset.Position(call.Pos())
		if !sameFile(pos.Filename, file) || pos.Line > line || pos.Line < bestPos.Line {
			continue
		}
		if pos.Line == bestPos.Line {
			// The same call turns up twice if its package is also loaded
			// with its tests.
			shared = shared || pos.Column != bestPos.Column
			continue
		}
		best, bestPos, shared = call, pos, false
	}
	if best == nil {
		return nil, bestPos, fmt.Errorf("locate: no call to prove.%s found at %s:%d", name, file, line)
	}
	if shared {
		return nil, bestPos, fmt.Errorf("%s:%d: more than one call to prove.%s on this line; put each on its own line", file, bestPos.Line, name)
	}
	return best, bestPos, nil
}

// callsTo returns every call to the proof function name.
func (p *program) callsTo(name string) []*ssa.Call {
	var calls []*ssa.Call
	for _, fn := range p.funcs {
		for _, b := range fn.Blocks {
			for _, instr := range b.Instrs {
				if call, ok := instr.(*ssa.Call); ok && isProofFunc(call.Call.StaticCallee(), name) {
					calls = append(calls, call)
				}
			}
		}
	}
	return calls
}

func isProofFunc(fn *ssa.Function, name string) bool {
	return fn != nil && fn.Pkg != nil && fn.Pkg.Pkg.Path() == proofPkg && fn.Name() == name
}

func sameFile(a, b string) bool {
	a, _ = filepath.Abs(a)
	b, _ = filepath.Abs(b)
	return filepath.Clean(a) == filepath.Clean(b)
}

// isFile is sameFile, but follows links, as Go's own source is often behind one.
func isFile(a, b string) bool {
	infoA, errA := os.Stat(a)
	infoB, errB := os.Stat(b)
	return sameFile(a, b) || errA == nil && errB == nil && os.SameFile(infoA, infoB)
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
	if !filepath.IsAbs(dir) {
		return &program{err: errors.New("locate: the test doesn't say where its source is, as when built with -trimpath")}
	}
	test, err := runningTest()
	if err != nil {
		return &program{err: err}
	}
	env, err := goEnvIn(dir, test.environ())
	if err != nil {
		return &program{err: err}
	}
	if err := test.settingsDiffer(env); err != nil {
		return &program{err: err}
	}
	cfg := &packages.Config{
		Mode:       packages.NeedName | packages.NeedFiles | packages.NeedImports | packages.NeedDeps | packages.NeedModule,
		Dir:        dir,
		Env:        test.environ(),
		Tests:      true,
		BuildFlags: test.flags(),
	}
	listed, err := packages.Load(cfg, ".")
	if err != nil {
		return &program{err: fmt.Errorf("locate: loading %s: %w", dir, err)}
	}
	if err := test.sourceDiffers(listed); err != nil {
		return &program{err: err}
	}
	isInDir := map[string]bool{} // by package ID
	for _, pkg := range listed {
		isInDir[pkg.ID] = true
	}
	paths, isWanted := wanted(cfg, listed, isInDir)
	if allSource {
		cfg.Mode |= packages.NeedDeps
	}
	loaded, err := loadWithoutTests(cfg, paths, testsOutside(listed, isWanted, isInDir))
	if err != nil {
		return &program{err: fmt.Errorf("locate: loading %s: %w", dir, err)}
	}
	pkgs := source(loaded, isWanted, allSource)
	for _, pkg := range pkgs {
		if isWanted[pkg.ID] && len(pkg.Errors) > 0 {
			return &program{err: fmt.Errorf("locate: loading %s: %w", dir, pkg.Errors[0])}
		}
	}
	return built(pkgs, isWanted, isInDir)
}

// wanted returns the paths of the module's packages that the listed ones
// import, so as to load only their source, and which packages those are.
// It sets cfg up to load them.
func wanted(cfg *packages.Config, listed []*packages.Package, isInDir map[string]bool) ([]string, map[string]bool) {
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
	return paths, isWanted
}

// testsOutside returns the test files of the wanted packages in other directories.
func testsOutside(listed []*packages.Package, isWanted, isInDir map[string]bool) []string {
	var files []string
	packages.Visit(listed, nil, func(pkg *packages.Package) {
		if !isWanted[pkg.ID] || isInDir[pkg.ID] {
			return
		}
		entries, _ := os.ReadDir(pkg.Dir) // without them, loading only takes longer
		for _, e := range entries {
			if strings.HasSuffix(e.Name(), "_test.go") {
				files = append(files, filepath.Join(pkg.Dir, e.Name()))
			}
		}
	})
	return files
}

// loadWithoutTests loads the packages at paths as if the given test files weren't
// there. The go command would otherwise compile those too, after every change to
// what they import, though no proof needs them.
func loadWithoutTests(cfg *packages.Config, paths, tests []string) ([]*packages.Package, error) {
	missing := map[string]string{}
	for _, file := range tests {
		missing[file] = ""
	}
	overlay, err := json.Marshal(map[string]any{"Replace": missing})
	if err != nil {
		return nil, fmt.Errorf("leaving out tests: %w", err)
	}
	file, err := os.CreateTemp("", "proofs-*.json")
	if err != nil {
		return nil, fmt.Errorf("leaving out tests: %w", err)
	}
	defer os.Remove(file.Name()) //nolint:errcheck // it is in the directory for temporary files
	_, err = file.Write(overlay)
	if err := errors.Join(err, file.Close()); err != nil {
		return nil, fmt.Errorf("leaving out tests: %w", err)
	}
	without := *cfg
	without.BuildFlags = append(slices.Clone(cfg.BuildFlags), "-overlay="+file.Name())
	return packages.Load(&without, paths...) //nolint:wrapcheck // the caller says what was being loaded
}

// source returns the wanted packages of those loaded and their imports, or
// all of them if allSource is set.
func source(loaded []*packages.Package, isWanted map[string]bool, allSource bool) []*packages.Package {
	var pkgs []*packages.Package
	packages.Visit(loaded, nil, func(pkg *packages.Package) {
		if isWanted[pkg.ID] || allSource {
			pkgs = append(pkgs, pkg)
		}
	})
	return pkgs
}

// built builds the wanted packages, and returns the functions of those in
// the directory. Packages outside the module are left for symex to build
// when something calls them, as there are many.
func built(pkgs []*packages.Package, isWanted, isInDir map[string]bool) *program {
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
