package symex

import (
	"go/token"
	"slices"
	"strings"
	"time"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/sat"
	"github.com/lordtatty/proofs/internal/term"
)

// Call is a call that the code makes, and what following it took. Each round
// of a loop makes calls of its own.
type Call struct {
	Name   string // of the function called, such as "strings.ToLower", as the property would write it
	Pos    token.Position
	Within *Call // the call that made this one, if any
	Took   time.Duration
}

// TooSlowError is for code that takes too long, or too much memory, to follow.
type TooSlowError struct {
	Calls []*Call // as in Translation
	Took  time.Duration
	Why   error // solve.ErrOutOfTime or solve.ErrOutOfMemory
}

func (e *TooSlowError) Error() string { return e.Why.Error() }

func (e *TooSlowError) Unwrap() error { return e.Why }

// follows records that caller's call to callee at pos starts now, and returns
// what to defer until it ends. A function literal has no name to record. If
// following the call gives up, the error then says that it was in this call.
func (t *translator) follows(callee, caller *ssa.Function, pos token.Pos) (ends func()) {
	if callee.Parent() != nil {
		return func() {}
	}
	start, prop := time.Now(), caller
	if len(t.stack) > 0 { // none for the first value of a package-level variable
		prop = t.stack[0]
	}
	c := &Call{Name: shortNameIn(prop, callee), Pos: position(caller, pos), Within: t.calling}
	t.calls, t.calling = append(t.calls, c), c
	return func() {
		c.Took, t.calling = time.Since(start), c.Within
		if r := recover(); r != nil {
			if e, ok := r.(*UnsupportedError); ok && e.By == nil {
				e.By = c
			}
			panic(r)
		}
	}
}

// shortNameIn is nameIn with just the last part of a package's import path, as
// code writes it.
func shortNameIn(caller, fn *ssa.Function) string {
	name := nameIn(caller, fn)
	if obj := fn.Object(); obj != nil && obj.Pkg() != nil {
		return strings.Replace(name, obj.Pkg().Path()+".", obj.Pkg().Name()+".", 1)
	}
	return name
}

// made is some values worked out while following a call, or none if by is nil.
type made struct {
	vals []value
	by   *Call
}

// makes records that the code followed now has worked out vals.
func (t *translator) makes(vals ...value) {
	t.made = append(t.made, made{vals: vals, by: t.calling})
}

// makesByCall is makes for a call with args that gave result: that, what it may
// have changed, what it lets a proof assume, and when it reaches any of sites.
func (ex *exec) makesByCall(n *node, args []value, result value, sites ...[]Site) {
	vals := []value{result, ex.out.assume}
	for _, s := range slices.Concat(sites...) {
		vals = append(vals, s.When)
	}
	for _, arg := range args {
		if s, ok := arg.(*sliceVal); ok {
			arg = s.array
		}
		if p, ok := arg.(*pointerVal); ok && p != nil {
			for _, tg := range p.targets {
				vals = append(vals, n.mem[tg.obj])
			}
		}
	}
	ex.t.makes(vals...)
}

// MadeBy returns which call each term of the formulas was made for, and nil or
// nothing for one that is part of the property itself. It returns nil if there
// are too many terms to work that out before the deadline.
func (tr *Translation) MadeBy(deadline time.Time) map[*term.Term]*Call {
	cl := claims{by: map[*term.Term]*Call{}, deadline: deadline}
	for _, m := range tr.made { // a term is part of the first value to have it
		for _, v := range m.vals {
			eachTerm(v, func(t *term.Term) { cl.add(t, m.by) })
		}
		if cl.late {
			return nil
		}
	}
	return cl.by
}

// claims says which call each term was made for, unless it is late.
type claims struct {
	by       map[*term.Term]*Call
	deadline time.Time
	late     bool
}

// add says that t and its parts were made for c, but for those claimed before.
func (cl *claims) add(t *term.Term, c *Call) {
	if _, claimed := cl.by[t]; claimed || t == nil || cl.late {
		return
	}
	cl.by[t] = c
	cl.late = len(cl.by)%1024 == 0 && sat.Passed(cl.deadline)
	for _, part := range t.Args() {
		cl.add(part, c)
	}
}

// eachTerm calls f with the terms that v is made of, but not those of variables
// that it points at.
func eachTerm(v value, f func(*term.Term)) {
	switch v := v.(type) {
	case *term.Term:
		f(v)
	case *compositeVal:
		for _, part := range v.parts {
			eachTerm(part, f)
		}
	case *sliceVal:
		eachTerm(v.array, f)
		for _, t := range []*term.Term{v.off, v.len, v.cap, v.capIsMin} {
			f(t)
		}
	case *pointerVal:
		if v != nil {
			f(v.isNil)
			for _, tg := range v.targets {
				f(tg.when)
			}
		}
	case *unseenVal:
		f(v.when)
		eachTerm(v.since, f)
	case *interfaceVal:
		f(v.isNil)
		for _, h := range v.held {
			f(h.when)
			eachTerm(h.val, f)
		}
	case *mapVal:
		f(v.size)
		for _, s := range v.slots {
			f(s.used)
			eachTerm(s.key, f)
			eachTerm(s.val, f)
		}
	}
}
