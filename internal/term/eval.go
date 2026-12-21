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
		a[i] = Eval(arg, env)
	}
	m := t.sort.mask()

	switch t.kind {
	case KindNot:
		return a[0] ^ 1
	case KindAnd:
		return a[0] & a[1]
	case KindOr:
		return a[0] | a[1]
	case KindEq:
		return boolBit(a[0] == a[1])
	case KindIte:
		if a[0] == 1 {
			return a[1]
		}
		return a[2]
	case KindAdd:
		return (a[0] + a[1]) & m
	case KindSub:
		return (a[0] - a[1]) & m
	case KindMul:
		return (a[0] * a[1]) & m
	case KindNeg:
		return -a[0] & m
	case KindUlt:
		return boolBit(a[0] < a[1])
	case KindSlt:
		w := t.args[0].sort.width
		return boolBit(Signed(a[0], w) < Signed(a[1], w))
	}
	panic(fmt.Sprintf("term: Eval: unknown kind %v", t.kind))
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
