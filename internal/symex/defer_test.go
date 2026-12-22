package symex_test

import (
	"testing"
)

// As in results_test.go, each function is written as source and as Go.
const defersSrc = `package p

type meter struct{ n int8 }

func (m *meter) add(x int8) { m.n += x }

type adds interface{ add(int8) }

func work(m *meter, a int8) (result int8) {
	defer func() { result += m.n }()
	defer m.add(a) // a as it is now
	a++
	if a > 50 {
		var i adds = m
		defer i.add(3)
		return a
	}
	for i := range int8(3) {
		defer func() { m.n = m.n*2 + i }()
	}
	seen := map[int8]int8{a: 1}
	defer func() { m.n += int8(len(seen)) }()
	defer delete(seen, a)
	defer clear(seen)
	return a * 2
}

func Deferred(a, b int8) int8 {
	m := &meter{b}
	return work(m, a) ^ m.n
}






func risky(m *meter, a, b int8) (result int8, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			result = m.n // what m held when it panicked
		}
	}()
	m.n = 1
	result = 100 / a
	m.n = 2
	list := [3]int8{4, 5, 6}
	result += list[b&7]
	m.n = 3
	return result, true
}

func Recovered(a, b int8) int8 {
	m := &meter{}
	result, ok := risky(m, a, b)
	if ok != (m.n == 3) {
		return -1
	}
	return result ^ m.n*32
}

type badInput struct{ n int8 }

func (e badInput) Error() string { return "bad input" }

func fails(a int8) {
	switch {
	case a > 60:
		panic(badInput{a})
	case a > 20:
		panic("too big")
	case a > 0:
		panic(a)
	case a > -20:
		panic(nil)
	case a > -60:
		var none []int8
		none[0]++
	}
}

func caught(a int8) (kind int8) {
	defer func() {
		switch r := recover().(type) {
		case nil:
			kind = 1
		case int8:
			kind = r
		case string:
			kind = int8(len(r))
		case badInput:
			kind = r.n
		case error:
			kind = 2
		}
	}()
	fails(a)
	return 77
}

func PanicValues(a, b int8) int8 { return caught(a) }

func (m *meter) rescue() {
	if recover() != nil {
		m.n += 10
	}
}

func rescueInside() any { return recover() } // too deep to stop a panic

type rescuer interface{ rescue() }

type holder struct{ *meter } // its rescue method is a wrapper

func unlucky(m *meter, a int8) int8 {
	defer func() { m.n ^= 7 }()
	switch a & 3 {
	case 0:
		defer m.rescue()
	case 1:
		defer rescuer(holder{m}).rescue()
	case 2:
		f := m.rescue
		defer f()
	case 3:
		defer func() {
			_ = recover()
			if recover() != nil { // already stopped
				m.n = 99
			}
		}()
	}
	defer func() {
		if rescueInside() != nil {
			m.n = 98
		}
	}()
	defer func() {
		if a > 100 {
			defer func() { m.n += 20; _ = recover() }()
		}
		if a > 50 {
			panic("again")
		}
	}()
	m.n++
	if a < 0 {
		panic("first")
	}
	return 5
}

func middle(m *meter, a int8) int8 {
	defer func() { m.n *= 2 }() // runs on the way up to outer
	if a == 7 {
		panic(a)
	}
	return unlucky(m, a)
}

func outer(m *meter, a, b int8) (result int8) {
	defer func() {
		if r := recover(); r != nil {
			result = 40
			if b > 100 {
				panic(r)
			}
		}
	}()
	return middle(m, a) + 1
}

func PanicsWhileDeferred(a, b int8) int8 {
	m := &meter{b}
	return outer(m, a, b)*3 ^ m.n
}

func byPath(m *meter, a, b int8) {
	if a&1 == 0 {
		defer func() { m.n = m.n*3 + 1 }()
	} else {
		defer func() { m.n = m.n*5 + 2 }()
		defer func() { m.n ^= 9 }()
	}
	if a > 0 {
		defer func() { m.n += 40 }()
		if b > 60 {
			goto done
		}
		m.n++
	}
	if a == 0 || b < -60 {
		goto done
	}
	defer func() { m.n = m.n*7 + 3 }()
done:
	m.n--
}

func secondPanic(m *meter, a int8) (result int8) {
	defer func() {
		if r := recover(); r != nil {
			result = r.(int8)
		}
	}()
	defer func() {
		m.n++
		if a > 0 {
			panic(a / 2)
		}
	}()
	if a&1 == 0 {
		panic(int8(-3))
	}
	return 9
}

func DefersByPath(a, b int8) int8 {
	m := &meter{b}
	byPath(m, a, b)
	return secondPanic(m, a) ^ m.n
}

// end of source
`

func TestDeferMatchesGo(t *testing.T) {
	t.Parallel()
	assertMatchesGo(t, build(t, defersSrc), map[string]func(a, b int8) int8{
		"Deferred":            deferred,
		"Recovered":           recovered,
		"PanicValues":         panicValues,
		"PanicsWhileDeferred": panicsWhileDeferred,
		"DefersByPath":        defersByPath,
		// more cases
	})
}

type meter struct{ n int8 }

func (m *meter) add(x int8) { m.n += x }

type adds interface{ add(int8) }

func workGo(m *meter, a int8) (result int8) {
	defer func() { result += m.n }()
	defer m.add(a) // a as it is now
	a++
	if a > 50 {
		var i adds = m
		defer i.add(3)
		return a
	}
	for i := range int8(3) {
		defer func() { m.n = m.n*2 + i }()
	}
	seen := map[int8]int8{a: 1}
	defer func() { m.n += int8(len(seen)) }()
	defer delete(seen, a)
	defer clear(seen)
	return a * 2
}

func deferred(a, b int8) int8 {
	m := &meter{b}
	return workGo(m, a) ^ m.n
}

func riskyGo(m *meter, a, b int8) (result int8, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			result = m.n // what m held when it panicked
		}
	}()
	m.n = 1
	result = 100 / a
	m.n = 2
	list := [3]int8{4, 5, 6}
	result += list[b&7]
	m.n = 3
	return result, true
}

func recovered(a, b int8) int8 {
	m := &meter{}
	result, ok := riskyGo(m, a, b)
	if ok != (m.n == 3) {
		return -1
	}
	return result ^ m.n*32
}

type badInput struct{ n int8 }

func (e badInput) Error() string { return "bad input" }

func failsGo(a int8) {
	switch {
	case a > 60:
		panic(badInput{a})
	case a > 20:
		panic("too big")
	case a > 0:
		panic(a)
	case a > -20:
		panic(nil)
	case a > -60:
		var none []int8
		none[0]++
	}
}

func caughtGo(a int8) (kind int8) {
	defer func() {
		switch r := recover().(type) {
		case nil:
			kind = 1
		case int8:
			kind = r
		case string:
			kind = int8(len(r))
		case badInput:
			kind = r.n
		case error:
			kind = 2
		}
	}()
	failsGo(a)
	return 77
}

func panicValues(a, b int8) int8 { return caughtGo(a) }

func (m *meter) rescue() {
	if recover() != nil {
		m.n += 10
	}
}

func rescueInsideGo() any { return recover() } // too deep to stop a panic

type rescuer interface{ rescue() }

type holder struct{ *meter } // its rescue method is a wrapper

func unluckyGo(m *meter, a int8) int8 {
	defer func() { m.n ^= 7 }()
	switch a & 3 {
	case 0:
		defer m.rescue()
	case 1:
		defer rescuer(holder{m}).rescue()
	case 2:
		f := m.rescue
		defer f()
	case 3:
		defer func() {
			_ = recover()
			if recover() != nil { // already stopped
				m.n = 99
			}
		}()
	}
	defer func() {
		if rescueInsideGo() != nil {
			m.n = 98
		}
	}()
	defer func() {
		if a > 100 {
			defer func() { m.n += 20; _ = recover() }()
		}
		if a > 50 {
			panic("again")
		}
	}()
	m.n++
	if a < 0 {
		panic("first")
	}
	return 5
}

func middleGo(m *meter, a int8) int8 {
	defer func() { m.n *= 2 }() // runs on the way up to outer
	if a == 7 {
		panic(a)
	}
	return unluckyGo(m, a)
}

func outerGo(m *meter, a, b int8) (result int8) {
	defer func() {
		if r := recover(); r != nil {
			result = 40
			if b > 100 {
				panic(r)
			}
		}
	}()
	return middleGo(m, a) + 1
}

func panicsWhileDeferred(a, b int8) int8 {
	m := &meter{b}
	return outerGo(m, a, b)*3 ^ m.n
}

func byPathGo(m *meter, a, b int8) {
	if a&1 == 0 {
		defer func() { m.n = m.n*3 + 1 }()
	} else {
		defer func() { m.n = m.n*5 + 2 }()
		defer func() { m.n ^= 9 }()
	}
	if a > 0 {
		defer func() { m.n += 40 }()
		if b > 60 {
			goto done
		}
		m.n++
	}
	if a == 0 || b < -60 {
		goto done
	}
	defer func() { m.n = m.n*7 + 3 }()
done:
	m.n--
}

func secondPanicGo(m *meter, a int8) (result int8) {
	defer func() {
		if r := recover(); r != nil {
			result = r.(int8)
		}
	}()
	defer func() {
		m.n++
		if a > 0 {
			panic(a / 2)
		}
	}()
	if a&1 == 0 {
		panic(int8(-3))
	}
	return 9
}

func defersByPath(a, b int8) int8 {
	m := &meter{b}
	byPathGo(m, a, b)
	return secondPanicGo(m, a) ^ m.n
}
