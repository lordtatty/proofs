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

Describe which inputs a property covers with `proof.Given`, ideally using
your own validation functions:

```go
func TestTotalIsPositiveForValidOrders(t *testing.T) {
	proof.ForAll(t, func(qty, unitPrice int) bool {
		proof.Given(pricing.ValidQty(qty))
		proof.Given(pricing.ValidPrice(unitPrice))

		return pricing.Total(qty, unitPrice) > 0
	})
}
```

Integers follow real Go semantics, overflow included. There is nothing to
install: the solver is built in, in pure Go.

See [examples](examples/) for more, including how to see failing proofs.

## When to use a proof

Use one for a rule that should hold for every input of a function, such as
"the total is never negative" or "this never panics". Proofs work alongside
your unit, integration and browser tests, and don't replace them. A proof
only shows that the rule you wrote holds, not that it was the right rule.

[When to use a proof](docs/when-to-use.md) covers which test to write when,
and the limits.

## Status

Early. Proving works for integers, bools, strings, structs, pointers, arrays
and slices (strings and slices up to a maximum length, with out-of-range
detection): arithmetic including `/` and `%` (with divide-by-zero detection),
bitwise operators, shifts, integer conversions, `if`/`else`, `&&`, `||`, loops (unrolled up to a
limit), reading and writing through pointers (with nil detection), `panic`,
and calls between such functions. Anything else is reported as
"cannot prove", never passed silently.

## Layout

| Package | Job |
| --- | --- |
| `proof` | The public API: `ForAll` and `Same` |
| `internal/locate` | Finds the property's source code behind a `ForAll` or `Same` call |
| `internal/verdict` | Decides what the formula says: proved, a counterexample, or why not |
| `internal/symex` | Steps through Go code (in SSA form) and builds a formula |
| `internal/term` | Formulas over booleans and fixed-width integers |
| `internal/solve` | Turns formulas into logic circuits for the SAT solver |
| `internal/sat` | An in-house SAT solver |
| `internal/prooftest` | Lets tests expect a proof to fail |
