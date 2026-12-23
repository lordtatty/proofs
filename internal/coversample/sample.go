// Package coversample has code of many shapes, to test the coverage of proofs. No
// input of its proofs reaches the lines that say so.
package coversample

func Branches(a, b int8) int {
	total := 0
	if a > 100 {
		total = 5
	} else if a == 7 && b == 7 {
		total++
	}
	if a > 100 && a < 50 {
		total = 9 // not reached
	}
	switch {
	case a == b:
		total += 2
	case b > 126:
		return total
	default:
		total--
	}
	return total
}

func Loops(a, b int8) int {
	n := 0
	for i := 0; i < int(a&7); i++ {
		if i == 5 {
			break
		}
		if b == 3 {
			continue
		}
		n += helper(i, b)
	}
	for i := range 4 {
		if i > int(b&3) {
			n++
		}
	}
	return n
}

func helper(i int, b int8) int {
	if i > 6 {
		return 100 // not reached
	}
	if b < 0 {
		return -i
	}
	return i
}

func Recovers(a, b int8) (n int) {
	defer func() {
		if recover() != nil {
			n = -1
		}
	}()
	n = divide(a, b)
	if a == 0 {
		n++
	}
	return n
}

func divide(a, b int8) int {
	if a == 90 {
		panic("ninety")
	}
	q := a / b
	if b == 0 {
		return 1 // not reached
	}
	return int(q)
}

func Checked(a int8) int {
	if a < 0 {
		panic("negative") // not reached
	}
	return int(a) + Constant(3)
}

func Constant(n int) int {
	if n > 5 {
		return 1 // not reached
	}
	return 2
}

func Closures(a, b int8) int {
	add := func(x int8) int {
		if x > 50 {
			return 50
		}
		return int(x)
	}
	never := func() int { return 0 } // not reached
	if a > 10 && a < 5 {
		return never() // not reached
	}
	return apply(add, a) + apply(add, b)
}

func apply[T, U any](f func(T) U, x T) U { return f(x) }

func Sizes(n int) int {
	switch n {
	case 40:
		return 1
	case 41:
		return 2 // not reached
	case 42:
		return 3
	}
	return 4 // not reached
}

func Rarely(a, b int) int {
	if a == 7777 {
		return whenRare(b)
	}
	return 0
}

func whenRare(b int) int {
	if b == 8888 {
		return 1
	}
	return 2
}

func Unused() int { return 1 } // not reached
