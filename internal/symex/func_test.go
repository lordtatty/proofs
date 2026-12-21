package symex_test

import (
	"testing"
)

// As in results_test.go, each function is written as source and as Go.
const funcsSrc = `package p

type rule func(int8) int8

func twice(x int8) int8 { return x * 2 }

func less(x int8) int8 { return x - 1 }

func ruleFor(a int8) rule {
	switch {
	case a > 50:
		return twice
	case a > -100:
		return less
	}
	return nil
}

func applyAll(x int8, rules ...rule) int8 {
	for _, r := range rules {
		if r != nil {
			x = r(x)
		}
	}
	return x
}

func PassedAlong(a, b int8) int8 {
	r := ruleFor(a)
	if b > 100 {
		return r(b) // panics if nil
	}
	return applyAll(b, r, twice, nil, func(x int8) int8 { return x ^ 5 })
}

type tally struct{ n int8 }

func (t *tally) add(x int8) int8 { t.n += x; return t.n }

func (t tally) plus(x int8) int8 { return t.n + x }

type adder interface{ add(int8) int8 }

func counterFrom(start int8) func() int8 {
	return func() int8 { start++; return start }
}

func Captured(a, b int8) int8 {
	sum := int8(0)
	add := func(x int8) { sum += x }
	add(a)
	add(b)
	next, other := counterFrom(a), counterFrom(b)
	if a > b {
		next = other // both now share b's count
	}
	sum ^= next() + other() + next()*3

	t := &tally{a}
	later, now := t.add, t.plus // now has a copy of t
	later(b)
	var i adder = t
	viaInterface := i.add
	sum += viaInterface(1) + now(b) + (*tally).add(t, 2) + tally.plus(*t, 1)
	func() {
		func() { sum++ }()
	}()
	return sum ^ t.n
}

func ChosenInAnIf(a, b int8) int8 {
	op := func(x int8) int8 { return x + 1 }
	if a > b {
		op = func(x int8) int8 { return x - 1 }
	}
	return op(a)
}

type step func(int8) int8

func plusThen(n int8, next step) step {
	return func(x int8) int8 { return next(x + n) }
}

func onlyIf(seq func(func(int8) bool), keep func(int8) bool) func(func(int8) bool) {
	return func(yield func(int8) bool) {
		for x := range seq {
			if keep(x) && !yield(x) {
				return
			}
		}
	}
}

func upTo3(yield func(int8) bool) {
	_ = yield(1) && yield(2) && yield(3)
}

func Layered(a, b int8) int8 {
	n := plusThen(a, plusThen(b, plusThen(1, func(x int8) int8 { return x * 2 })))(b)
	for x := range onlyIf(onlyIf(upTo3, func(x int8) bool { return x != a }), func(x int8) bool { return x != 2 }) {
		n ^= x * 16
		if b == 0 {
			break
		}
	}
	return n
}

// end of source
`

func TestFunctionValuesMatchGo(t *testing.T) {
	assertMatchesGo(t, build(t, funcsSrc), map[string]func(a, b int8) int8{
		"PassedAlong":  passedAlong,
		"Captured":     captured,
		"ChosenInAnIf": chosenInAnIf,
		"Layered":      layered,
		// more cases
	})
}

type rule func(int8) int8

func twiceGo(x int8) int8 { return x * 2 }

func lessGo(x int8) int8 { return x - 1 }

func ruleForGo(a int8) rule {
	switch {
	case a > 50:
		return twiceGo
	case a > -100:
		return lessGo
	}
	return nil
}

func applyAllGo(x int8, rules ...rule) int8 {
	for _, r := range rules {
		if r != nil {
			x = r(x)
		}
	}
	return x
}

func passedAlong(a, b int8) int8 {
	r := ruleForGo(a)
	if b > 100 {
		return r(b) // panics if nil
	}
	return applyAllGo(b, r, twiceGo, nil, func(x int8) int8 { return x ^ 5 })
}

type tally struct{ n int8 }

func (t *tally) add(x int8) int8 { t.n += x; return t.n }

func (t tally) plus(x int8) int8 { return t.n + x }

type adder interface{ add(int8) int8 }

func counterFromGo(start int8) func() int8 {
	return func() int8 { start++; return start }
}

func captured(a, b int8) int8 {
	sum := int8(0)
	add := func(x int8) { sum += x }
	add(a)
	add(b)
	next, other := counterFromGo(a), counterFromGo(b)
	if a > b {
		next = other // both now share b's count
	}
	sum ^= next() + other() + next()*3

	t := &tally{a}
	later, now := t.add, t.plus // now has a copy of t
	later(b)
	var i adder = t
	viaInterface := i.add
	sum += viaInterface(1) + now(b) + (*tally).add(t, 2) + tally.plus(*t, 1)
	func() {
		func() { sum++ }()
	}()
	return sum ^ t.n
}

func chosenInAnIf(a, b int8) int8 {
	op := func(x int8) int8 { return x + 1 }
	if a > b {
		op = func(x int8) int8 { return x - 1 }
	}
	return op(a)
}

type step func(int8) int8

func plusThenGo(n int8, next step) step {
	return func(x int8) int8 { return next(x + n) }
}

func onlyIfGo(seq func(func(int8) bool), keep func(int8) bool) func(func(int8) bool) {
	return func(yield func(int8) bool) {
		for x := range seq {
			if keep(x) && !yield(x) {
				return
			}
		}
	}
}

func upTo3Go(yield func(int8) bool) {
	_ = yield(1) && yield(2) && yield(3)
}

func layered(a, b int8) int8 {
	n := plusThenGo(a, plusThenGo(b, plusThenGo(1, func(x int8) int8 { return x * 2 })))(b)
	for x := range onlyIfGo(onlyIfGo(upTo3Go, func(x int8) bool { return x != a }), func(x int8) bool { return x != 2 }) {
		n ^= x * 16
		if b == 0 {
			break
		}
	}
	return n
}
