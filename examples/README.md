# Examples

Each folder holds a small package and ordinary tests that use
`proof.ForAll`. Run them like any other tests:

```
go test -v ./examples/...
```

Every property here is proved, so `-v` shows `proved for all inputs` for each.

| Folder | What it shows |
| --- | --- |
| `abs` | The classic `Abs` bug, and leaving an input out openly |
| `clamp` | Several inputs, calls between functions, `proof.Given` and a guard clause |
| `pricing` | Overflow in business logic, made provably safe by the app's own validation |
| `split` | Division, and the divide-by-zero panic that validation prevents |
| `digits` | Loops |
| `bank` | Structs, methods that change them through pointers, and nil pointers |

## Writing a property

Name the property in the test name, and describe the inputs it covers with
`proof.Given`, using your own validation functions where you have them:

```go
func TestTotalIsPositiveForValidOrders(t *testing.T) {
	proof.ForAll(t, func(qty, unitPrice int) bool {
		proof.Given(pricing.ValidQty(qty))
		proof.Given(pricing.ValidPrice(unitPrice))

		return pricing.Total(qty, unitPrice) > 0
	})
}
```

`ForAll` reads through `ValidQty` and `ValidPrice` like any other code. If
someone loosens them later, the proof is checked again against the new
rules.

- The property is a function literal (or named function) returning `bool`.
- Its parameters can be any integer type, `bool`, or a struct of these whose
  fields are all exported. The proof covers every value of each, apart from
  those ruled out by `proof.Given`.
- It can't take a pointer. Take the struct, and pass its address on.
- It can't capture variables from the test. Pass everything as a parameter.
- A guard clause that returns `true` early means the same as `proof.Given`.
- Loops are unrolled 16 times by default. If some input needs more, the test
  fails with `cannot prove` and an example input. Narrow the inputs with
  `proof.Given`, or pass `proof.MaxIterations(n)` to `ForAll`.
- Supported so far: integers, bools, structs and pointers, arithmetic
  including `/` and `%`, bitwise operators and shifts, conversions between
  integer types, comparisons, `if`/`else`, `&&`, `||`, loops, `panic`, and
  calls to other such functions in this module that return at most one
  value. Anything else fails the test with `cannot prove` and the reason.

## Watching proofs fail

Properties that are false live in `*_demo_test.go` files behind the `demo`
build tag, so they don't break the normal test run. To see them fail:

```
$ go test -tags demo ./examples/...
--- FAIL: TestAbsIsNeverNegative
    abs_demo_test.go:16: counterexample: x = -9223372036854775808
--- FAIL: TestPayerCanAlwaysPay
    bank_demo_test.go:17: panics with main = {Balance:767114999 Overdraft:306758154}, savings = {Balance:688309610 Overdraft:939212288}, amount = 4611686018553217022: nil pointer dereference at bank_demo_test.go:20:52
--- FAIL: TestFourDigitNumbersWithTooFewIterations
    digits_demo_test.go:18: cannot prove: digits.go:7:8: loop runs more than 3 times, for example with n = 3309; limit the inputs with proof.Given, or raise the limit with proof.MaxIterations
--- FAIL: TestTotalIsPositiveForAnyPositiveOrder
    pricing_demo_test.go:17: counterexample: qty = 2763881315066121247, unitPrice = 7863817856009454045
--- FAIL: TestNobodyPaysMoreThanTheWholeBillWithoutValidation
    split_demo_test.go:17: panics with total = 0, people = 0: integer divide by zero at split.go:12:15
```

Each counterexample is a real input. Before reporting it, `ForAll` runs the
real property on it to confirm.
