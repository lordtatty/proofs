package symex

import (
	"fmt"
	"go/constant"
	"go/token"
	"maps"
	"sort"
	"strings"

	"golang.org/x/tools/go/ssa"

	"github.com/lordtatty/proofs/internal/term"
)

// unfolded is a function's control flow with every loop unrolled, so it
// has no cycles and can be stepped through in one pass.
type unfolded struct {
	order []*node // each node after every node with an edge to it
	exits []*edge // edges that would go round a loop once too often
}

// node is one copy of a block: the block, and how many times each loop
// around it has gone round.
type node struct {
	block *ssa.BasicBlock
	iters map[*ssa.BasicBlock]int // loop header -> iteration, for loops containing block
	in    []*edge

	reach *term.Term // when control reaches this node
	env   env        // values when it does; unset if it never does
	mem   memory     // what each variable holds when it does; likewise

	// stoppable is set while making a deferred call. It holds whether there
	// is a panic that the call can stop with recover, and its value.
	stoppable *object
}

// when returns the part of n where cond holds too, with memory of its own.
func (n *node) when(cond *term.Term) *node {
	path := *n
	path.reach = term.And(n.reach, cond)
	path.mem = maps.Clone(n.mem)
	return &path
}

// edge is control flowing from one node to the next block.
type edge struct {
	from *node
	to   *ssa.BasicBlock
}

// choice is when control takes this edge once it is at the source: if that ends
// in a branch, when the branch goes this way.
func (e *edge) choice() *term.Term {
	b := e.from.block
	ifInstr, isIf := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	if !isIf || b.Succs[0] == b.Succs[1] {
		return term.True()
	}
	c, _ := e.from.env[ifInstr.Cond].(*term.Term)
	if k, ok := ifInstr.Cond.(*ssa.Const); ok {
		c = term.Const(term.Bool, boolBit(constant.BoolVal(k.Value)))
	}
	if b.Succs[0] == e.to {
		return c
	}
	return term.Not(c)
}

// unfold unrolls fn's loops up to max iterations each. It calls giveUpIfLate
// at every step, as nested loops can take very many. It gives up on loops
// with more than one way in.
func unfold(fn *ssa.Function, limit int, giveUpIfLate func()) *unfolded {
	loops := findLoops(fn)
	nodes := map[string]*node{}
	var made []*node // the same nodes, in an order that doesn't change from run to run
	u := &unfolded{}

	entry := &node{block: fn.Blocks[0], iters: map[*ssa.BasicBlock]int{}}
	if _, isHeader := loops[entry.block]; isHeader {
		entry.iters[entry.block] = 0
	}
	nodes[nodeKey(entry.block, entry.iters)] = entry
	made = append(made, entry)
	for unvisited := []*node{entry}; len(unvisited) > 0; {
		giveUpIfLate()
		n := unvisited[len(unvisited)-1]
		unvisited = unvisited[:len(unvisited)-1]
		for _, succ := range n.block.Succs {
			iters := map[*ssa.BasicBlock]int{}
			for h, c := range n.iters {
				if loops[h][succ] {
					iters[h] = c
				}
			}
			e := &edge{from: n, to: succ}
			if _, isHeader := loops[succ]; isHeader {
				if _, inside := n.iters[succ]; inside {
					iters[succ] = n.iters[succ] + 1 // going round again
					if iters[succ] >= limit {
						u.exits = append(u.exits, e)
						continue
					}
				} else {
					iters[succ] = 0 // entering the loop
				}
			}
			key := nodeKey(succ, iters)
			next, seen := nodes[key]
			if !seen {
				next = &node{block: succ, iters: iters}
				nodes[key] = next
				made = append(made, next)
				unvisited = append(unvisited, next)
			}
			next.in = append(next.in, e)
		}
	}

	u.order = inOrder(made, giveUpIfLate)
	if len(u.order) < len(made) {
		// Some nodes wait on each other: they form a loop that findLoops
		// doesn't see, as it can be entered at more than one block.
		unsupported(fn, token.NoPos, "a loop that goto can enter in more than one place")
	}
	return u
}

// inOrder returns nodes, the first of which leads to the others, so that each
// comes after all its predecessors. It leaves out any in a cycle, and those
// that come after one.
func inOrder(nodes []*node, giveUpIfLate func()) []*node {
	var order []*node
	waiting := map[*node]int{}
	out := map[*node][]*node{}
	for _, n := range nodes {
		waiting[n] = len(n.in)
		for _, e := range n.in {
			out[e.from] = append(out[e.from], n)
		}
	}
	ready := nodes[:1:1]
	for len(ready) > 0 {
		giveUpIfLate()
		n := ready[0]
		ready = ready[1:]
		order = append(order, n)
		for _, m := range out[n] {
			waiting[m]--
			if waiting[m] == 0 {
				ready = append(ready, m)
			}
		}
	}
	return order
}

func nodeKey(b *ssa.BasicBlock, iters map[*ssa.BasicBlock]int) string {
	parts := []string{fmt.Sprint(b.Index)}
	for h, c := range iters {
		parts = append(parts, fmt.Sprintf("%d:%d", h.Index, c))
	}
	sort.Strings(parts[1:])
	return strings.Join(parts, ",")
}

// findLoops returns, for each loop header, the set of blocks in its loop.
// A loop is found from a back edge: a jump to a block that dominates the
// jumping block, so every path to the jump went through the header.
func findLoops(fn *ssa.Function) map[*ssa.BasicBlock]map[*ssa.BasicBlock]bool {
	loops := map[*ssa.BasicBlock]map[*ssa.BasicBlock]bool{}
	for _, b := range fn.Blocks {
		for _, s := range b.Succs {
			if !s.Dominates(b) {
				continue
			}
			body := loops[s]
			if body == nil {
				body = map[*ssa.BasicBlock]bool{s: true}
				loops[s] = body
			}
			// Everything that reaches b without passing the header is in the loop.
			stack := []*ssa.BasicBlock{b}
			for len(stack) > 0 {
				x := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				if body[x] {
					continue
				}
				body[x] = true
				stack = append(stack, x.Preds...)
			}
		}
	}
	return loops
}

func predIndex(b, pred *ssa.BasicBlock) int {
	for i, p := range b.Preds {
		if p == pred {
			return i
		}
	}
	panic("symex: not a predecessor")
}

// loopPos picks a source position for a loop whose header block is b: its
// first real instruction, such as the loop condition, rather than the phi
// nodes that carry values around the loop. The header of a range loop has
// no positions of its own, so its body's will do.
func loopPos(b *ssa.BasicBlock) token.Pos {
	for _, block := range append([]*ssa.BasicBlock{b}, b.Succs...) {
		for _, in := range block.Instrs {
			if _, isPhi := in.(*ssa.Phi); !isPhi && in.Pos().IsValid() {
				return in.Pos()
			}
		}
	}
	return token.NoPos
}
