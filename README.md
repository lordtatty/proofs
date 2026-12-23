# proofs

Formal proofs for Go code, written as ordinary Go tests.

A proof is a test that checks every input at once. You write a property as a
plain Go function inside a normal `_test.go` file:

```go
import "github.com/lordtatty/proofs/prove"

func TestAbsNeverNegative(t *testing.T) {
	prove.ForAll(t, func(x int) {
		prove.Check(abs.Abs(x) >= 0)
	})
}
```

and `go test` either proves it holds for every possible `int`, or fails with
the exact input that breaks it:

```
--- FAIL: TestAbsNeverNegative (0.24s)
    abs_demo_test.go:16: fails when x = -9223372036854775808
            abs_demo_test.go:17: prove.Check(abs.Abs(x) >= 0)
                abs.Abs(x) is -9223372036854775808
```

Describe which inputs a property covers with `prove.Given`, ideally using
your own validation functions:

```go
func TestTotalIsPositiveForValidOrders(t *testing.T) {
	prove.ForAll(t, func(qty, unitPrice int) {
		prove.Given(pricing.ValidQty(qty))
		prove.Given(pricing.ValidPrice(unitPrice))

		prove.Check(pricing.Total(qty, unitPrice) > 0)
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

Early. Much everyday Go can be proved, but not all of it yet. See
[what it can't do yet](docs/when-to-use.md#what-it-cant-do-yet). Anything else
is reported as "cannot prove", never passed silently.

[How far you can trust "proved"](SOUNDNESS.md) lists how each answer is
checked, what is still trusted, and the known gaps.

## Not affiliated with Go

This is an independent project. It is not affiliated with or endorsed by the Go
project or Google.

## Layout

| Package | Job |
| --- | --- |
| `prove` | The public API: `ForAll`, `Check`, `Given` and `Same` |
| `internal/locate` | Finds the property's source code behind a `ForAll` or `Same` call |
| `internal/verdict` | Decides what the formula says: proved, a counterexample, or why not |
| `internal/symex` | Steps through Go code (in SSA form) and builds a formula |
| `internal/term` | Formulas over booleans and fixed-width integers |
| `internal/float` | Floating-point arithmetic, built from those formulas |
| `internal/solve` | Turns formulas into logic circuits for the SAT solver |
| `internal/sat` | An in-house SAT solver |
| `internal/prooftest` | Lets tests expect a proof to fail |
