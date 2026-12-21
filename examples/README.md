# Examples

Each folder holds a small package and ordinary tests that use
`provably.ForAll`. Run them like any other tests:

```
go test -v ./examples/...
```

Apart from the bugs in `bugs`, every property here is proved, so `-v` shows
`proved for all inputs` for each.

| Folder | What it shows |
| --- | --- |
| `abs` | The classic `Abs` bug, and leaving an input out openly |
| `clamp` | Several inputs, calls between functions, `provably.Given` and a guard clause |
| `pricing` | Overflow in business logic, made provably safe by the app's own validation |
| `split` | Division, and the divide-by-zero panic that validation prevents |
| `digits` | Loops |
| `bank` | Structs, methods that change them through pointers, and nil pointers |
| `scores` | Slices and arrays, the maximum length of a slice, and `append` sharing memory |
| `names` | Strings, and characters that take several bytes |
| `orders` | Events behind an interface, type switches, and errors |
| `discounts` | Functions that take and return functions |
| `rollback` | `defer`, and recovering from a panic |
| `stock` | Maps, and loops over them in every possible order |
| [`bugs`](bugs/README.md) | Classic Go bugs, each caught by a proof that its fixed version passes |

## Writing a property

Name the property in the test name, and describe the inputs it covers with
`provably.Given`, using your own validation functions where you have them:

```go
func TestTotalIsPositiveForValidOrders(t *testing.T) {
	provably.ForAll(t, func(qty, unitPrice int) bool {
		provably.Given(pricing.ValidQty(qty))
		provably.Given(pricing.ValidPrice(unitPrice))

		return pricing.Total(qty, unitPrice) > 0
	})
}
```

`ForAll` reads through `ValidQty` and `ValidPrice` like any other code. If
someone loosens them later, the proof is checked again against the new
rules.

- The property is a function literal (or named function) returning `bool`.
- Its parameters can be any integer type, `bool`, `string`, or structs,
  arrays and slices of these. Struct fields must all be exported. The proof
  covers every value of each, apart from those ruled out by `provably.Given`.
- It can't take a pointer. Take the struct, and pass its address on.
- It can use a variable of the test only if that is set once, before it, to a
  constant or a function literal, such as a helper. Pass anything else as a
  parameter.
- A guard clause that returns `true` early means the same as `provably.Given`.
- Loops are unrolled 16 times by default, and recursion is followed 16 deep. If some input needs more, the test
  fails with `cannot prove` and an example input. Narrow the inputs with
  `provably.Given`, or pass `provably.MaxIterations(n)` to `ForAll`.
- Slices, strings and maps can only be covered up to some length. Pass
  `provably.MaxLength(5)` to `ForAll` to choose it, and the result says "proved
  for all inputs up to length 5". Without it, an input that may be longer
  than 8 fails the test with `cannot prove`.
- `provably.Given(len(xs) <= 5)` limits the length too, but says that longer ones
  aren't valid input, so the result doesn't mention it. Use it for the code's
  own rules, or to limit one parameter and not the others.
- Two slice parameters never share memory.
- `provably.Same(t, f, g)` proves that two functions return the same results for
  every input. They must have the same type, and return integers, bools,
  strings, or structs or arrays of these.
- Go doesn't promise how much spare capacity `append` leaves, so a property
  that relies on it fails with `cannot prove`.
- Code that isn't supported yet fails the test with `cannot prove` and the
  reason. See [what it can't do yet](../docs/when-to-use.md#what-it-cant-do-yet).

## Watching proofs fail

Properties that are false live in `*_demo_test.go` files behind the `demo`
build tag, so they don't break the normal test run. To see them fail:

```
$ go test -tags demo ./examples/...
--- FAIL: TestAbsIsNeverNegative
    abs_demo_test.go:16: counterexample: x = -9223372036854775808
--- FAIL: TestPayerCanAlwaysPay
    bank_demo_test.go:17: panics with main = {Balance:0 Overdraft:0}, savings = {Balance:0 Overdraft:0}, amount = 1: nil pointer dereference at bank_demo_test.go:20:52
--- FAIL: TestFourDigitNumbersWithTooFewIterations
    digits_demo_test.go:18: cannot prove: digits.go:7:8: loop runs more than 3 times, for example with n = 100; limit the inputs with provably.Given, or raise the limit with provably.MaxIterations
--- FAIL: TestShorteningKeepsTextReadable
    names_demo_test.go:17: counterexample: s = "aaá"
--- FAIL: TestTotalIsPositiveForAnyPositiveOrder
    pricing_demo_test.go:17: counterexample: qty = 3458764513820540928, unitPrice = 3
--- FAIL: TestBestIsOneOfTheScoresEvenWithNone
    scores_demo_test.go:16: panics with all = []: index out of range at scores.go:6:16
--- FAIL: TestBestIsOneOfTheScoresHoweverMany
    scores_demo_test.go:24: cannot prove: scores_demo_test.go:24:26: slice all may have more than 8 elements; say how long to cover with provably.MaxLength, or limit the length with provably.Given
--- FAIL: TestEachResultKeepsItsOwnExtraScore
    scores_demo_test.go:34: cannot prove: scores.go:39:15: the result depends on how much spare capacity append leaves, which Go doesn't promise, for example with all = []; copy the slice before appending to it twice
--- FAIL: TestNobodyPaysMoreThanTheWholeBillWithoutValidation
    split_demo_test.go:17: panics with total = 0, people = 0: integer divide by zero at split.go:12:15
```

Each counterexample is a real input. Before reporting it, `ForAll` runs the
real property on it to confirm. It looks for a simple one: short slices and
strings, small numbers and plain letters. Where that would take too long, as
it can with multiplication, it settles for the first one it finds.
