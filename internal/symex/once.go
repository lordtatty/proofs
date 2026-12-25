package symex

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// setOnce is code that gives package-level variables their only values the first time that
// they are needed, such as
//
//	once.Do(func() { digits = regexp.MustCompile(`\d+`) })
type setOnce struct {
	once *ssa.Global
	do   *ssa.Call
	fn   *ssa.Function // what do calls the first time
	vars []*ssa.Global // what fn sets
}

// doOf returns the one call to once.Do that there is, if once is only used for that and
// what it calls is a function literal that can be followed on its own, which sets variables
// that nothing else does.
func doOf(once *ssa.Global) *setOnce {
	s := &setOnce{once: once}
	isOnlyUse := everyUse(once, once.Object(), func(instr ssa.Instruction) bool {
		if _, ok := instr.(*ssa.DebugRef); ok {
			return true
		}
		call, ok := instr.(*ssa.Call)
		isFirst := s.do == nil
		s.do = call
		return ok && isFirst && isDo(call) && call.Call.Args[0] == once
	})
	if !isOnlyUse || s.do == nil {
		return nil
	}
	fn, ok := s.do.Call.Args[1].(*ssa.Function)
	if !ok || fn.Parent() != s.do.Parent() {
		return nil
	}
	s.fn = fn
	for _, instr := range instrsOf(fn) {
		if g, ok := writesTo(instr).(*ssa.Global); ok && !slices.Contains(s.vars, g) {
			s.vars = append(s.vars, g)
		}
	}
	if len(s.vars) == 0 || slices.ContainsFunc(s.vars, func(g *ssa.Global) bool { return !s.isOnlySetter(g) }) {
		return nil
	}
	return s
}

func isDo(call *ssa.Call) bool {
	fn := call.Call.StaticCallee()
	return fn != nil && fn.String() == "(*sync.Once).Do"
}

// isOnlySetter reports whether g changes only in s, and is only used where that is over.
func (s *setOnce) isOnlySetter(g *ssa.Global) bool {
	if g.Pkg != s.once.Pkg || !isSettableByInit(g) || len(settingUp(g.Pkg.Func("init"), g)) > 0 {
		return false
	}
	u := &uses{throughLoads: true, seen: map[ssa.Value]bool{}, copies: map[ssa.Value]bool{}}
	return everyUse(g, g.Object(), func(instr ssa.Instruction) bool {
		if instr.Parent() == s.fn && onlySets(instr, g) {
			return true
		}
		return (instr.Parent() == s.fn || s.isDoneBy(instr)) && u.reads(instr, g)
	})
}

// isDoneBy reports whether do has returned wherever instr is reached.
func (s *setOnce) isDoneBy(instr ssa.Instruction) bool {
	at, do := instr.Block(), s.do.Block()
	if instr.Parent() != s.do.Parent() {
		return false
	}
	if at == do {
		return slices.Index(at.Instrs, instr) > slices.Index(at.Instrs, ssa.Instruction(s.do))
	}
	return do.Dominates(at)
}

// setOnce returns the variable to use for g, if that is a sync.Once that only sets variables
// or one of those, or nil if it isn't. Such variables hold what they are set to from the
// start here, as nothing uses them before. It doesn't matter who needs them first, as what
// sets them always does the same.
func (ex *exec) setOnce(g *ssa.Global, pos token.Pos) *object {
	if len(ex.t.setting) > 0 || !hasSource(g.Pkg.Func("init")) {
		return nil
	}
	if isOnce(g) {
		if doOf(g) == nil {
			return nil
		}
		ex.t.shared[g] = &object{name: g.Name(), fixed: zeroValue(ex.fn, g.Type().(*types.Pointer).Elem(), pos)}
		return ex.t.shared[g]
	}
	if !isSettableByInit(g) {
		return nil
	}
	for _, member := range g.Pkg.Members {
		if once, ok := member.(*ssa.Global); ok && isOnce(once) {
			if s := doOf(once); s != nil && slices.Contains(s.vars, g) {
				return ex.valueFrom(s, g, pos)
			}
		}
	}
	return nil
}

func isOnce(g *ssa.Global) bool { return g.Type().String() == "*sync.Once" }

// valueFrom returns the variable that holds what s sets g to. It gives up if anything can go
// wrong.
func (ex *exec) valueFrom(s *setOnce, g *ssa.Global, pos token.Pos) *object {
	vars := []*ssa.Global{g}
	for _, v := range s.vars {
		if v != g {
			vars = append(vars, v)
		}
		ex.refuseSetElsewhere(g.Pkg.Func("init"), v, pos)
	}
	ex.sharedVar(s.once, pos) // which do is given
	obj, _, _ := ex.t.firstValue(s.do.Parent(), vars, []ssa.Instruction{s.do}, "package-level variable "+g.Name())
	ex.t.shared[g] = obj
	return obj
}

// doneOnce handles a call to the Do method of a sync.Once that only sets variables, if c is
// one. There is nothing left to do then, unless valueFrom is what makes the call.
func (ex *exec) doneOnce(c modelledCall) bool {
	once, ok := c.in.Common().Args[0].(*ssa.Global)
	if !ok {
		return false
	}
	s := doOf(once)
	if s == nil {
		return false
	}
	if setting := ex.t.setting; len(setting) > 0 {
		if !slices.Contains(s.vars, setting[0]) || ex.t.depth(s.fn) > 0 {
			return false
		}
		ex.result(c.n, c.in, closure{fn: s.fn}, nil)
		return true
	}
	ex.sharedVar(s.vars[0], c.pos()) // which gives up if anything can go wrong
	return true
}
