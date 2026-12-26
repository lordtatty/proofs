package prove_test

import (
	"reflect"
	"testing"

	"github.com/stretchr/testify/assert"

	"github.com/lordtatty/proofs/prove"
)

type (
	countedHolder struct {
		N int
		P *int
	}
	pickGrid struct {
		Cells [2]int
		Pick  *int
	}
	fullWallet struct {
		Main  purse
		Spare [2]purse
	}
	question struct {
		Score    uint8
		Previous *question
	}
	rung  struct{ Min int }
	steps struct{ Rungs []rung }
)

func charge(balance, fee *int) {
	*balance -= *fee
	*fee = 1
}

func TestAnInputMayPointInsideAnother(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		"counterexample: h = &{P:&h.N}": func(t testing.TB) {
			prove.ForAll(t, func(h *countedHolder) bool {
				prove.Given(h != nil && h.P != nil)
				h.N = 1
				*h.P = 2
				return h.N == 1
			})
		},
		"counterexample: g = &{Pick:&g.Cells[1]}": func(t testing.TB) {
			prove.ForAll(t, func(g *pickGrid) bool {
				prove.Given(g != nil && g.Pick != nil && g.Pick != &g.Cells[0])
				g.Cells[1] = 1
				*g.Pick = 2
				return g.Cells[1] == 1
			})
		},
		"counterexample: h = &{N:-1}, fee = &h.N": func(t testing.TB) {
			prove.ForAll(t, func(h *countedHolder, fee *int) bool {
				prove.Given(h != nil && fee != nil && *fee < 0)
				want := h.N - *fee
				charge(&h.N, fee)
				return h.N == want
			})
		},
		"counterexample: xs = [0], x = &xs[0]": func(t testing.TB) {
			prove.ForAll(t, func(xs []int, x *int) bool {
				prove.Given(len(xs) > 0 && x != nil)
				xs[0] = 1
				*x = 2
				return xs[0] == 1
			}, prove.MaxLength(3))
		},
		"counterexample: x = &xs[1], xs = [0 0]": func(t testing.TB) { // the slice comes later
			prove.ForAll(t, func(x *int, xs []int) bool {
				prove.Given(len(xs) > 1 && x != nil)
				*x = 2
				xs[1] = 1
				return *x == 2
			}, prove.MaxLength(3))
		},
		"counterexample: p = &w.Spare[1], w = &{}": func(t testing.TB) { // it is only compared
			prove.ForAll(t, func(p *purse, w *fullWallet) bool {
				return p == nil || w == nil || p != &w.Spare[1]
			})
		},
		"counterexample: c = &w.Main.Coins, w = &{}": func(t testing.TB) { // two structs deep
			prove.ForAll(t, func(c *uint8, w *fullWallet) bool {
				prove.Given(c != nil && w != nil)
				w.Main = purse{Coins: 5}
				*c = 6
				return w.Main.Coins == 5
			})
		},
		"counterexample: a = &w.Main, b = &w.Main, w = &{}": func(t testing.TB) {
			prove.ForAll(t, func(a, b *purse, w *fullWallet) bool {
				return a == nil || w == nil || a != b || a != &w.Main
			})
		},
		"counterexample: p = &w.Main, c = &w.Main.Coins, w = &{}": func(t testing.TB) {
			prove.ForAll(t, func(p *purse, c *uint8, w *fullWallet) bool {
				prove.Given(p != nil && c != nil && w != nil && p == &w.Main && c != &w.Spare[0].Coins && c != &w.Spare[1].Coins)
				p.Coins, *c = 1, 2
				return p.Coins == 1
			})
		},
		"counterexample: p = &w.Main, w = &{}": func(t testing.TB) { // of another type
			prove.ForAll(t, func(p *sealedPurse, w *fullWallet) bool {
				prove.Given(p != nil && w != nil)
				w.Main.Coins = 1
				p.Coins = 2
				return w.Main.Coins == 1
			})
		},
		"counterexample: pp = &h.P, h = &{}": func(t testing.TB) {
			prove.ForAll(t, func(pp **int, h *countedHolder) bool {
				prove.Given(pp != nil && h != nil && h.P == nil)
				*pp = new(int)
				return h.P == nil
			})
		},
		"counterexample: qs = [{} {Previous:&qs[0]}]": func(t testing.TB) {
			prove.ForAll(t, func(qs []question) bool {
				prove.Given(len(qs) == 2 && qs[1].Previous != nil && qs[0].Previous == nil && qs[1].Previous != &qs[1])
				qs[0].Score = 1
				qs[1].Previous.Score = 2
				return qs[0].Score == 1
			}, prove.MaxLength(2))
		},
		"counterexample: m = map[1:&xs[0]], xs = [0]": func(t testing.TB) {
			prove.ForAll(t, func(m map[uint8]*uint8, xs []uint8) bool {
				prove.Given(len(xs) == 1 && m[1] != nil && len(m) == 1)
				xs[0] = 1
				*m[1] = 2
				return xs[0] == 1
			}, prove.MaxLength(2))
		},
		"counterexample: h = &{N:NaN}, x = &h.N": func(t testing.TB) {
			type measured struct{ N, M float64 }
			prove.ForAll(t, func(h *measured, x *float64) bool {
				prove.Given(h != nil && x != nil && h.M == 0 && *x != *x)
				return !reflect.DeepEqual(x, &h.N)
			})
		},
	})
}

func TestAppendMayWriteWhereAnInputPoints(t *testing.T) {
	// It depends on how much room append finds.
	finds(t, "the result depends on how much spare capacity append leaves", func(t testing.TB) {
		prove.ForAll(t, func(xs []int, x *int) bool {
			prove.Given(len(xs) == 1 && x != nil && *x == 1)
			xs = append(xs, 5)
			xs[0] = 2
			return *x == 1
		}, prove.MaxLength(2))
	})
}

func TestRulesThatHoldWhereverAnInputPoints(t *testing.T) {
	t.Parallel()
	provesAll(t, map[string]func(testing.TB){
		"what is changed through one shows in the other": func(t testing.TB) {
			prove.ForAll(t, func(h *countedHolder, x *int) bool {
				prove.Given(h != nil && x == &h.N)
				*x = 5
				was := h.N
				h.N++
				return was == 5 && *x == 6
			})
		},
		"a Given can leave them out": func(t testing.TB) {
			prove.ForAll(t, func(h *countedHolder) bool {
				prove.Given(h != nil && h.P != nil && h.P != &h.N)
				h.N = 1
				*h.P = 2
				return h.N == 1
			})
		},
		"the order that the changes are made in": func(t testing.TB) {
			prove.ForAll(t, func(w *fullWallet, p *purse) bool {
				prove.Given(w != nil && p != nil)
				p.Coins = 1
				w.Main.Coins = 2
				return p.Coins == 1 || p == &w.Main && p.Coins == 2
			})
		},
		"one place at a time": func(t testing.TB) {
			prove.ForAll(t, func(w *fullWallet, p *purse) bool {
				return w == nil || p != &w.Main || p != &w.Spare[0]
			})
		},
		"never at a variable of the code's own": func(t testing.TB) {
			prove.ForAll(t, func(p *purse) bool {
				own := new(purse)
				return p != own
			})
		},
		"never past the end of a slice": func(t testing.TB) {
			prove.ForAll(t, func(xs []uint8, x *uint8) bool {
				prove.Given(x != nil && len(xs) < 2)
				all := xs[:len(xs):len(xs)]
				*x = 1
				for i := range all {
					all[i] = 2
				}
				return *x == 1 || len(xs) == 1
			})
		},
		"never while it is nil": func(t testing.TB) {
			prove.ForAll(t, func(h *countedHolder, x *int) bool {
				return h == nil || x != nil || x != &h.N
			})
		},
		"only at what has its type": func(t testing.TB) {
			prove.ForAll(t, func(h *countedHolder, p *uint8) bool {
				prove.Given(h != nil && p != nil)
				h.N = 1
				*p = 2
				return h.N == 1
			})
		},
		"never into a struct given as a copy": func(t testing.TB) {
			prove.ForAll(t, func(h countedHolder) bool {
				prove.Given(h.P != nil)
				h.N = 1
				*h.P = 2
				return h.N == 1
			})
		},
	})
}

var (
	lowest    = rung{Min: 3}
	ladder    = []rung{{Min: 1}, {Min: 2}}
	mainRung  = &rung{Min: 7}
	mainSteps = steps{Rungs: []rung{{Min: 4}}}
	heights   = map[string]*rung{"top": {Min: 9}}
)

func theRung() *rung { return mainRung }

func atLeastLowest(r *rung) {
	if r.Min < lowest.Min {
		r.Min = lowest.Min
	}
}

func TestAnInputMayPointAtAPackageLevelVariable(t *testing.T) {
	t.Parallel()
	const remedy = "; if no caller does that, leave it out with prove.Given"
	findsAll(t, map[string]func(testing.TB){
		"r may be &lowest, for example with r = &lowest" + remedy: func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool { return r != &lowest })
		},
		"n may be &lowest.Min, for example with n = &lowest.Min" + remedy: func(t testing.TB) {
			prove.ForAll(t, func(n *int) bool { return n != &lowest.Min })
		},
		"r may be a pointer to something that the code uses besides its inputs, for example with r = &ladder[1]" + remedy: func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool { return r != &ladder[1] })
		},
		"r may be mainRung, for example with r = mainRung" + remedy: func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool { return r != theRung() })
		},
		"r may be &mainSteps.Rungs[0], for": func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool { return r != &mainSteps.Rungs[0] })
		},
		"r may be heights[...], for": func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool { return r == nil || r != heights["top"] })
		},
		"rs[0] may be &lowest, for example with rs = [&lowest]": func(t testing.TB) {
			prove.ForAll(t, func(rs []*rung) bool { return len(rs) == 0 || rs[0] != &lowest }, prove.MaxLength(2))
		},
		"r may be &lowest, for example with r = &lowest;": func(t testing.TB) { // changed, not compared
			prove.ForAll(t, func(r *rung) bool {
				prove.Given(r != nil)
				r.Min = 9
				return lowest.Min == 3
			})
		},
		"for example with i = 1, r = &ladder[1]": func(t testing.TB) { // read as a table
			prove.ForAll(t, func(i int, r *rung) bool {
				prove.Given(r != nil && i >= 0 && i < 2)
				r.Min = 9
				return ladder[i].Min == i+1 || i == 0
			})
		},
		"for example with r = &lowest, n = &lowest.Min": func(t testing.TB) {
			prove.ForAll(t, func(r *rung, n *int) bool {
				prove.Given(r == &lowest && n != nil && n != &r.Min || n == &lowest.Min)
				if r != &lowest {
					return true
				}
				r.Min = 9
				return *n != 9
			})
		},
	})
	provesAll(t, map[string]func(testing.TB){
		"which it holds the value of": func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool { return r != &lowest || r.Min == 3 })
		},
		"a Given can leave it out": func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool {
				prove.Given(r != nil && r != &lowest)
				r.Min = 9
				return lowest.Min == 3
			})
		},
		"code that reads one and changes what it is given": func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool {
				prove.Given(r != nil)
				atLeastLowest(r)
				return r.Min >= lowest.Min
			})
		},
		"a change on one path only": func(t testing.TB) {
			prove.ForAll(t, func(r *rung, change bool) bool {
				prove.Given(r != nil && *r == rung{Min: 3})
				if change {
					r.Min = 4
				}
				return lowest.Min == 3 || lowest.Min == 4 && change && r == &lowest
			})
		},
	})
	// An ordinary input that breaks the rule says more.
	finds(t, "counterexample: r = &{}", func(t testing.TB) {
		prove.ForAll(t, func(r *rung) bool { return r == nil || r != &lowest && r.Min != 0 })
	})
}

func TestAnInputMayPointAtAVariableOfTheTest(t *testing.T) {
	t.Parallel()
	own := &rung{Min: 5}
	limit := rung{Min: 6}
	findsAll(t, map[string]func(testing.TB){
		"r may be own, for": func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool { return r != own })
		},
		"r may be &limit, for": func(t testing.TB) {
			prove.ForAll(t, func(r *rung) bool {
				prove.Given(r != nil)
				r.Min = 9
				return limit.Min == 6
			})
		},
		"n may be &own.Min, for": func(t testing.TB) {
			prove.Same(t, func(n *int) int {
				if n != nil {
					*n = 9
				}
				return own.Min
			}, func(n *int) int { return own.Min })
		},
	})
}

func raised(h *countedHolder, x *int) int {
	if h == nil || x == nil {
		return 0
	}
	h.N = 3
	*x++
	return h.N
}

func TestSameKeepsPointersInsideWhatTheyPointInto(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		"counterexample: h = &{}, x = &h.N": func(t testing.TB) {
			prove.Same(t, func(h *countedHolder, x *int) int {
				if h == nil || x == nil {
					return 0
				}
				h.N, *x = 1, 2
				return h.N
			}, func(h *countedHolder, x *int) int {
				if h == nil || x == nil {
					return 0
				}
				return 1
			})
		},
		"counterexample: xs = [0], x = &xs[0]": func(t testing.TB) {
			first := func(xs []int, x *int) int {
				if len(xs) == 0 || x == nil {
					return 0
				}
				*x = 2
				xs[0] = 1
				return *x
			}
			prove.Same(t, first, func(xs []int, x *int) int {
				if len(xs) == 0 || x == nil {
					return 0
				}
				return 2
			}, prove.MaxLength(1))
		},
	})
	provesAll(t, map[string]func(testing.TB){
		"each changes its own": func(t testing.TB) {
			prove.Same(t, raised, func(h *countedHolder, x *int) int { return raised(h, x) })
		},
	})
}

func TestAPointerToAnArrayMayPointAtElementsInARow(t *testing.T) {
	t.Parallel()
	const refused = "which may point at 2 elements in a row of a slice or a longer array, as (*[2]int)(s) does"
	findsAll(t, map[string]func(testing.TB){
		"unsupported: p, " + refused: func(t testing.TB) {
			prove.ForAll(t, func(p *[2]int, s []int) bool { // p = (*[2]int)(s)
				prove.Given(p != nil && len(s) == 2)
				s[0] = 1
				p[0] = 2
				return s[0] == 1
			})
		},
		"unsupported: run, " + refused: func(t testing.TB) {
			prove.ForAll(t, func(run *[2]int, q *[3]int) bool { // run = (*[2]int)(q[1:])
				prove.Given(run != nil && q != nil)
				q[1] = 1
				run[0] = 2
				return q[1] == 1
			})
		},
		"unsupported: g.Pick, " + refused: func(t testing.TB) {
			prove.ForAll(t, func(g *runGrid) bool { // g.Pick = (*[2]int)(g.Cells[1:])
				prove.Given(g != nil && g.Pick != nil)
				g.Cells[2] = 1
				g.Pick[1] = 2
				return g.Cells[2] == 1
			})
		},
		"unsupported: p, which may point at 2 elements in a row of a slice or a longer array, as (*[2]byte)(s) does": func(t testing.TB) {
			prove.ForAll(t, func(p *[2]byte) bool { // p = (*[2]byte)(hexDigits[:])
				prove.Given(p != nil)
				p[0] = 'x'
				return hexDigits[0] == '0'
			})
		},
	})
	finds(t, "unsupported: pair, "+refused, func(t testing.TB) {
		prove.ForAll(t, func(pair *[2]int) bool { // pair = (*[2]int)(smallPrimes)
			prove.Given(pair != nil)
			pair[0] = 4
			return smallPrimes[0] == 2
		})
	})
	provesAll(t, map[string]func(testing.TB){
		"the code can't tell": func(t testing.TB) {
			prove.ForAll(t, func(p *[2]int, s []int) bool {
				prove.Given(p != nil && len(s) == 2)
				return p[0]+s[0] == s[0]+p[0]
			})
		},
		"an array of the same length is a spot": func(t testing.TB) {
			prove.ForAll(t, func(p, q *[2]int) bool {
				prove.Given(p != nil && q != nil && p != q)
				q[1] = 1
				p[1] = 2
				return q[1] == 1
			})
		},
	})
}

type runGrid struct {
	Cells [3]int
	Pick  *[2]int
}

var (
	hexDigits   = [4]byte{'0', '1', '2', '3'}
	smallPrimes = []int{2, 3, 5}
)

type (
	ownerTree struct {
		Root ownedNode
		Size int
	}
	ownedNode struct {
		Tree *ownerTree
		V    int
	}
	leftHalf struct{ Part leftPart }
	leftPart struct {
		Other *rightHalf
		V     int
	}
	rightHalf struct{ Part rightPart }
	rightPart struct {
		Other *leftHalf
		V     int
	}
)

func TestAPointerMayPointInsideWhatOnlyItLeadsTo(t *testing.T) {
	t.Parallel()
	findsAll(t, map[string]func(testing.TB){
		"unsupported: n, which may point inside n.Tree, which only it leads to": func(t testing.TB) {
			prove.ForAll(t, func(n *ownedNode) bool { // n = &tree.Root, and n.Tree = tree
				prove.Given(n != nil && n.Tree != nil)
				n.Tree.Root.V = 1
				n.V = 2
				return n.Tree.Root.V == 1
			}, prove.MaxLength(3))
		},
		"unsupported: node, which may point inside node.Tree, which only it leads to": func(t testing.TB) {
			prove.ForAll(t, func(node *ownedNode) bool {
				prove.Given(node != nil && node.Tree != nil)
				return node != &node.Tree.Root
			}, prove.MaxLength(3))
		},
		"unsupported: nodes[0], which may point inside nodes[0].Tree, which only it leads to": func(t testing.TB) {
			prove.ForAll(t, func(nodes []*ownedNode) bool {
				prove.Given(len(nodes) == 1 && nodes[0] != nil && nodes[0].Tree != nil)
				return nodes[0] != &nodes[0].Tree.Root
			}, prove.MaxLength(2))
		},
		// p = &left.Part and q = &right.Part, where each half's part points at the other half.
		"which only it leads to": func(t testing.TB) {
			prove.ForAll(t, func(p *leftPart, q *rightPart) bool {
				prove.Given(p != nil && q != nil && p.Other != nil && q.Other != nil)
				p.Other.Part.V = 1
				q.V = 2
				q.Other.Part.V = 3
				p.V = 4
				return p.Other.Part.V == 1 || q.Other.Part.V == 3
			}, prove.MaxLength(2))
		},
		"counterexample: tree = &{Root:{Tree:tree}}": func(t testing.TB) {
			prove.ForAll(t, func(tree *ownerTree) bool { // the parent is the input, which is covered
				prove.Given(tree != nil && tree.Root.Tree != nil)
				tree.Root.Tree.Size = 1
				tree.Size = 2
				return tree.Root.Tree.Size == 1
			}, prove.MaxLength(3))
		},
	})
	r := newRecorder(t)
	prove.ForAll(r, func(n *ownedNode) bool { // the code can't tell
		prove.Given(n != nil && n.Tree != nil)
		return n.V+n.Tree.Root.V == n.Tree.Root.V+n.V
	}, prove.MaxLength(3))
	prove.ForAll(r, func(q *question) bool { // a chain is still covered
		prove.Given(q != nil && q.Previous != nil && q.Previous != q)
		q.Previous.Score = 1
		q.Score = 2
		return q.Previous.Score == 1
	}, prove.MaxLength(3))
	assert.Empty(t, r.errors)
	assert.Equal(t, []string{"proved for all inputs up to length 3", "proved for all inputs up to length 3"}, r.logs)
}
