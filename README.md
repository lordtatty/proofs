# go-proof

Proofs for Go, written as ordinary Go tests.

A proof is a test that checks every input at once. You write a property as a
plain Go function inside a normal `_test.go` file:

```go
func TestAbsNeverNegative(t *testing.T) {
	proof.ForAll(t, func(x int) bool {
		return abs.Abs(x) >= 0
	})
}
```

and `go test` either proves it holds for every possible `int`, or fails with
the exact input that breaks it:

```
--- FAIL: TestAbsNeverNegative (0.24s)
    abs_demo_test.go:16: counterexample: x = -9223372036854775808
```

To limit which inputs a property covers, use `proof.Assume`:

```go
proof.ForAll(t, func(qty, unitPrice int) bool {
	proof.Assume(qty > 0 && qty <= 1_000_000)
	proof.Assume(unitPrice > 0 && unitPrice <= 1_000_000_000)

	return pricing.Total(qty, unitPrice) > 0
})
```

Integers follow real Go semantics, overflow included. There is nothing to
install: the solver is built in, in pure Go.

See [examples](examples/) for more, including how to see failing proofs.

## Status

Early. Proving works for a small part of Go: integer and boolean parameters,
`+ - *`, comparisons, `if`/`else`, `&&`, `||` and calls between such
functions. Loops, division, slices, structs and the rest are reported as
"cannot prove", never passed silently.

## Layout

| Package | Job |
| --- | --- |
| `proof` | The public API: `ForAll` |
| `internal/locate` | Finds the property's source code behind a `ForAll` call |
| `internal/symex` | Steps through Go code (in SSA form) and builds a formula |
| `internal/term` | Formulas over booleans and fixed-width integers |
| `internal/solve` | Turns formulas into logic circuits for the SAT solver |
| `internal/sat` | An in-house SAT solver |
