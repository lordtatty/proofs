package term

import "fmt"

// Env gives a value to each variable, by name: a bit-vector's bits, or 0/1
// for a boolean.
type Env map[string]uint64

// Eval computes t's value directly, the slow obvious way, given a value for
// every variable in it. The result is a bit-vector's bits, or 0/1 for a
// boolean.
//
// Eval is the reference meaning of every operation. The solver must agree
// with it, and its answers are checked against it.
func Eval(t *Term, env Env) uint64 {
	// Formulas share sub-terms heavily (an unrolled loop reuses each
	// iteration's values in the next), so remember each term's value
	// rather than re-evaluating shared parts again and again.
	return eval(t, env, map[*Term]uint64{})
}

// EvalAll is Eval for several terms at once, which is faster when they share parts.
func EvalAll(ts []*Term, env Env) []uint64 {
	memo := map[*Term]uint64{}
	values := make([]uint64, len(ts))
	for i, t := range ts {
		values[i] = eval(t, env, memo)
	}
	return values
}

func eval(t *Term, env Env, memo map[*Term]uint64) uint64 {
	if v, ok := memo[t]; ok {
		return v
	}
	v := evalUncached(t, env, memo)
	memo[t] = v
	return v
}

func evalUncached(t *Term, env Env, memo map[*Term]uint64) uint64 {
	switch t.kind {
	case KindVar:
		v, ok := env[t.name]
		if !ok {
			panic(fmt.Sprintf("term: no value for variable %s", t.name))
		}
		return v & t.sort.mask()
	case KindConst:
		return t.value
	}

	a := make([]uint64, len(t.args))
	for i, arg := range t.args {
		a[i] = eval(arg, env, memo)
	}
	if int(t.kind) >= len(operations) || operations[t.kind] == nil {
		panic(fmt.Sprintf("term: Eval: unknown kind %v", t.kind))
	}
	return operations[t.kind](t, a)
}

// operations gives the value of each kind of term but variables and
// constants, from those of its arguments.
var operations = [...]func(t *Term, a []uint64) uint64{
	KindNot: func(_ *Term, a []uint64) uint64 { return a[0] ^ 1 },
	KindAnd: func(_ *Term, a []uint64) uint64 { return a[0] & a[1] },
	KindOr:  func(_ *Term, a []uint64) uint64 { return a[0] | a[1] },
	KindEq:  func(_ *Term, a []uint64) uint64 { return boolBit(a[0] == a[1]) },
	KindIte: func(_ *Term, a []uint64) uint64 {
		if a[0] == 1 {
			return a[1]
		}
		return a[2]
	},
	KindAdd: func(t *Term, a []uint64) uint64 { return (a[0] + a[1]) & t.sort.mask() },
	KindSub: func(t *Term, a []uint64) uint64 { return (a[0] - a[1]) & t.sort.mask() },
	KindMul: func(t *Term, a []uint64) uint64 { return (a[0] * a[1]) & t.sort.mask() },
	KindNeg: func(t *Term, a []uint64) uint64 { return -a[0] & t.sort.mask() },
	KindUlt: func(_ *Term, a []uint64) uint64 { return boolBit(a[0] < a[1]) },
	KindSlt: func(t *Term, a []uint64) uint64 {
		w := t.args[0].sort.width
		return boolBit(Signed(a[0], w) < Signed(a[1], w))
	},
	KindUdiv: func(t *Term, a []uint64) uint64 {
		if a[1] == 0 {
			return t.sort.mask()
		}
		return a[0] / a[1]
	},
	KindUrem: func(_ *Term, a []uint64) uint64 {
		if a[1] == 0 {
			return a[0]
		}
		return a[0] % a[1]
	},
	KindSdiv:  func(t *Term, a []uint64) uint64 { return signedDivRem(t.kind, a[0], a[1], t.sort) },
	KindSrem:  func(t *Term, a []uint64) uint64 { return signedDivRem(t.kind, a[0], a[1], t.sort) },
	KindBvAnd: func(_ *Term, a []uint64) uint64 { return a[0] & a[1] },
	KindBvOr:  func(_ *Term, a []uint64) uint64 { return a[0] | a[1] },
	KindBvXor: func(_ *Term, a []uint64) uint64 { return a[0] ^ a[1] },
	KindBvNot: func(t *Term, a []uint64) uint64 { return ^a[0] & t.sort.mask() },
	KindShl: func(t *Term, a []uint64) uint64 {
		if a[1] >= uint64(t.sort.width) {
			return 0
		}
		return a[0] << a[1] & t.sort.mask()
	},
	KindLshr: func(t *Term, a []uint64) uint64 {
		if a[1] >= uint64(t.sort.width) {
			return 0
		}
		return a[0] >> a[1]
	},
	KindAshr: func(t *Term, a []uint64) uint64 {
		w := t.sort.width
		return uint64(Signed(a[0], w)>>min(a[1], uint64(w-1))) & t.sort.mask()
	},
	KindZeroExt: func(_ *Term, a []uint64) uint64 { return a[0] },
	KindSignExt: func(t *Term, a []uint64) uint64 {
		return uint64(Signed(a[0], t.args[0].sort.width)) & t.sort.mask()
	},
	KindTrunc: func(t *Term, a []uint64) uint64 { return a[0] & t.sort.mask() },
}

// signedDivRem works on magnitudes, then fixes the sign: the quotient is
// negative when exactly one operand is, and the remainder takes a's sign.
func signedDivRem(k Kind, a, b uint64, s Sort) uint64 {
	m := s.mask()
	top := uint64(1) << (s.width - 1)
	aNeg, bNeg := a&top != 0, b&top != 0
	absA, absB := a, b
	if aNeg {
		absA = -a & m
	}
	if bNeg {
		absB = -b & m
	}
	if k == KindSdiv {
		q := m
		if absB != 0 {
			q = absA / absB
		}
		if aNeg != bNeg {
			q = -q & m
		}
		return q
	}
	r := absA
	if absB != 0 {
		r = absA % absB
	}
	if aNeg {
		r = -r & m
	}
	return r
}

// Signed reads the low width bits of v as a two's complement signed integer.
func Signed(v uint64, width int) int64 {
	shift := 64 - width
	return int64(v<<shift) >> shift
}

func boolBit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

// Steps works out a few terms for many Envs, much faster than Eval does. It must
// not be used by two goroutines at once.
type Steps struct {
	order   []*Term // each after its operands
	args    [][]int // where in order the operands of each are
	results []int   // where in order the terms to work out are
	values  []uint64
	buffer  []uint64
}

// StepsOf returns the steps that work out each of ts.
func StepsOf(ts ...*Term) *Steps {
	s, places := &Steps{}, map[*Term]int{}
	for _, t := range ts {
		s.results = append(s.results, s.add(t, places))
	}
	s.values = make([]uint64, len(s.order))
	return s
}

func (s *Steps) add(t *Term, places map[*Term]int) int {
	if at, ok := places[t]; ok {
		return at
	}
	var args []int
	for _, a := range t.args {
		args = append(args, s.add(a, places))
	}
	places[t] = len(s.order)
	s.order, s.args = append(s.order, t), append(s.args, args)
	return places[t]
}

// EvalAll is Eval of each of the terms that s is for.
func (s *Steps) EvalAll(env Env) []uint64 {
	for i, t := range s.order {
		if len(s.args[i]) == 0 {
			s.values[i] = evalUncached(t, env, nil)
			continue
		}
		s.buffer = s.buffer[:0]
		for _, at := range s.args[i] {
			s.buffer = append(s.buffer, s.values[at])
		}
		s.values[i] = operations[t.kind](t, s.buffer)
	}
	results := make([]uint64, len(s.results))
	for i, at := range s.results {
		results[i] = s.values[at]
	}
	return results
}
