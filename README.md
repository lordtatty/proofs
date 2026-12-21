# go-proof

Proofs for Go, written as ordinary Go tests.

A proof is a test that checks every input at once. You write a property as a
plain Go function inside a normal `_test.go` file:

```go
func TestAbsNeverNegative(t *testing.T) {
	proof.ForAll(t, func(x int) bool {
		return Abs(x) >= 0
	})
}
```

and `go test` either proves it holds for every possible `int`, or fails with
the exact input that breaks it:

```
--- FAIL: TestAbsNeverNegative (0.04s)
    abs_test.go:10: counterexample: x = -9223372036854775808
```

Integers follow real Go semantics, overflow included.

Status: early. The building blocks work: an in-house SAT solver (`internal/sat`) and formulas over Go-style integers (`internal/term`, `internal/solve`) and `internal/symex`, which reads Go functions and builds their formulas automatically. Given the real Go source of `Abs`, it finds the counterexample. Running proofs from inside `go test` comes next.
