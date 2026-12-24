package symex

import (
	"go/token"
	"go/types"
	"strings"

	"github.com/lordtatty/proofs/internal/term"
)

// mutexCall models sync.Mutex for code that only one goroutine runs. Where
// others may be running, whichever gets the lock first can matter, and symex
// only follows one order.
func (ex *exec) mutexCall(c modelledCall) (value, bool) {
	switch c.name {
	case "(*sync.Mutex).Lock", "(*sync.Mutex).Unlock":
		typ := c.callee.Signature.Recv().Type().(*types.Pointer).Elem()
		ex.lock(c.n, c.args[0].(*pointerVal), typ, strings.HasSuffix(c.name, ".Lock"), c.pos())
		return nil, true
	}
	for _, name := range []string{"sync.Mutex", "sync.RWMutex", "sync.Once", "sync.Map", "sync.Cond"} {
		if strings.HasPrefix(c.name, "(*"+name+").") {
			unsupported(ex.fn, c.pos(), name)
		}
	}
	if strings.HasPrefix(c.name, "sync/atomic.") || strings.HasPrefix(c.name, "(*sync/atomic.") {
		unsupported(ex.fn, c.pos(), "package sync/atomic")
	}
	return nil, false
}

// lock handles the Lock method of m, a sync.Mutex of type typ, or Unlock if locks
// is false.
func (ex *exec) lock(n *node, m *pointerVal, typ types.Type, locks bool, pos token.Pos) {
	ex.panicAt(n, m.isNil, pos, "nil pointer dereference")
	if v := n.mem.threads(); v != nil {
		others := term.False()
		if v.current() != nil {
			others = term.True()
		}
		for _, r := range v.running {
			others = term.Or(others, r.when)
		}
		ex.limitAt(n, others, Site{
			Pos:    position(ex.fn, pos),
			Reason: "a sync.Mutex may be used while goroutines are running",
			Remedy: "give each goroutine a variable of its own",
		})
	}
	for _, name := range []string{"mu", "state"} {
		i := fieldCalled(typ, name)
		if i < 0 {
			unsupported(ex.fn, pos, "this version of sync.Mutex")
		}
		m, typ = m.field(i), typ.Underlying().(*types.Struct).Field(i).Type()
	}
	isLocked := term.Not(term.Eq(ex.loaded(n, m, typ, pos).(*term.Term), term.Int(32, 0)))
	if locks {
		ex.limitAt(n, isLocked, Site{
			Pos:    position(ex.fn, pos),
			Reason: "Lock would never return, as the sync.Mutex is locked already",
			Remedy: "unlock it first",
		})
		n.mem.store(m, term.Int(32, 1))
		return
	}
	ex.limitAt(n, term.Not(isLocked), Site{ // it can't be recovered from
		Pos:    position(ex.fn, pos),
		Reason: "Unlock stops the whole program, as the sync.Mutex isn't locked",
		Remedy: "lock it first",
	})
	n.mem.store(m, term.Int(32, 0))
}
