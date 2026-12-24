# Examples

Each folder holds a small package and ordinary tests that use
`prove.ForAll`. Run them like any other tests:

```
go test -v ./examples/...
```

Apart from the bugs in `bugs`, every property here is proved, so `-v` shows
`proved for all inputs` for each.

| Folder | What it shows |
| --- | --- |
| `abs` | The classic `Abs` bug, and leaving an input out openly |
| `clamp` | Several inputs, calls between functions, `prove.Given` and a guard clause |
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
| `exams` | Times, code that reads the clock, a type that contains itself, and text compared without its case or spaces |
| `outline` | A tree: a type that contains itself by way of a slice |
| [`bugs`](bugs/README.md) | Classic Go bugs, each caught by a proof that its fixed version passes |

## Writing a property

Name the property in the test name, and describe the inputs it covers with
`prove.Given`, using your own validation functions where you have them:

```go
func TestTotalIsPositiveForValidOrders(t *testing.T) {
	prove.ForAll(t, func(qty, unitPrice int) {
		prove.Given(pricing.ValidQty(qty))
		prove.Given(pricing.ValidPrice(unitPrice))

		prove.Check(pricing.Total(qty, unitPrice) > 0)
	})
}
```

`ForAll` reads through `ValidQty` and `ValidPrice` like any other code. If
someone loosens them later, the proof is checked again against the new
rules.

- The property is a function literal (or named function) that calls
  `prove.Check` with what must be true, in an `if` or a loop if you like. It can
  return a `bool` instead.
- Its parameters can be numbers, `bool`, `string`, `error`, `time.Time`, or structs,
  pointers, arrays, slices and maps of these. The proof covers every value of
  each, apart from those ruled out by `prove.Given`.
- A struct can have unexported fields only if the test is in the struct's own
  package. Remember to rule out values that the package never makes.
- A pointer may be nil, or the same as another that could point at the same
  variable. It never points inside something else, such as at a field of a
  struct or an element of a slice.
- A type can contain itself, as linked lists and trees do. `prove.MaxLength`
  limits how many come in a row, and for a slice of children, such as
  `Sections []Section`, how many each has too. Start with 2 there. Pointers may
  go round in a circle, so rule that out with a `prove.Given` if your code relies
  on it.
- An `error` is nil, or has any text, which stays the same. A property can't be
  proved if it depends on more than that, such as `errors.Is(err, io.EOF)`.
- A `time.Time` is any that Go can make, in any time zone. Like Go's own, it may
  hold a monotonic clock reading as well as the time of day, which `Before` and
  `After` use when both times have one. Saved times don't, so use `t.Round(0)`
  to leave the reading out.
- It can use a variable of the test only if that is set once, before it, to a
  function literal, such as a helper, a row of a table, or a value worked out
  from constants, such as `[]string{"a", "b"}` or `context.Background()`.
  Nothing may change it afterwards, in the test or in the property. Pass anything
  else as a parameter.
- In a table-driven test, run each row with `t.Run(tt.name, ...)`, and a proof
  inside that uses the inner `t` covers just that row. Give every row a different
  name, straight from a field of the row. Otherwise each proof covers every row
  it might be, as it can't tell which one the test has got to. If any of them
  breaks the rule, the proof fails for all, and the message says which row it
  was.
- A `prove.Check` inside an `if` covers only the inputs that get to it.
- Loops are unrolled 16 times by default, and recursion is followed 16 deep. If some input needs more, the test
  fails with `cannot prove` and an example input. Narrow the inputs with
  `prove.Given`, or pass `prove.MaxIterations(n)` to `ForAll`.
- Slices, strings and maps can only be covered up to some length. Pass
  `prove.MaxLength(5)` to `ForAll` to choose it, and the result says "proved
  for all inputs up to length 5". Without it, an input that may be longer
  than 8 fails the test with `cannot prove`. `prove.MaxTextLength(8)` sets a
  limit of its own for strings, for code that compares them with longer words
  than you need lists.
- `prove.Given(len(xs) <= 5)` limits the length too, but says that longer ones
  aren't valid input, so the result doesn't mention it. Use it for the code's
  own rules, or to limit one parameter and not the others.
- No two slices or maps share memory, whether in one parameter or two.
- `prove.Same(t, f, g)` proves that two functions return the same results for
  every input. They must have the same type, and return numbers, bools,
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
    abs_demo_test.go:16: fails when x = -9223372036854775808
            abs_demo_test.go:17: prove.Check(abs.Abs(x) >= 0)
                abs.Abs(x) is -9223372036854775808
--- FAIL: TestPayerCanAlwaysPay
    bank_demo_test.go:17: panics with main = {Balance:0 Overdraft:0}, savings = {Balance:0 Overdraft:0}, amount = 1: nil pointer dereference at bank_demo_test.go:20:57
--- FAIL: TestFourDigitNumbersWithTooFewIterations
    digits_demo_test.go:18: cannot prove: digits.go:7:8: loop runs more than 3 times, for example with n = 100; limit the inputs with prove.Given, or raise the limit with prove.MaxIterations
--- FAIL: TestShorteningKeepsTextReadable
    names_demo_test.go:17: fails when s = "aaá"
            names_demo_test.go:20: prove.Check(names.Readable(names.Shorten(s, 3)))
--- FAIL: TestTotalIsPositiveForAnyPositiveOrder
    pricing_demo_test.go:17: fails when qty = 3458764513820540928, unitPrice = 3
            pricing_demo_test.go:21: prove.Check(pricing.Total(qty, unitPrice) > 0)
                pricing.Total(qty, unitPrice) is -8070450532247928832
--- FAIL: TestBestIsOneOfTheScoresEvenWithNone
    scores_demo_test.go:16: panics with all = []: index out of range at scores.go:6:16
--- FAIL: TestBestIsOneOfTheScoresHoweverMany
    scores_demo_test.go:24: cannot prove: scores_demo_test.go:24:23: slice all may have more than 8 elements; say how long to cover with prove.MaxLength, or limit the length with prove.Given
--- FAIL: TestEachResultKeepsItsOwnExtraScore
    scores_demo_test.go:34: cannot prove: scores.go:39:15: the result depends on how much spare capacity append leaves, which Go doesn't promise, for example with all = []; copy the slice before appending to it twice
--- FAIL: TestNobodyPaysMoreThanTheWholeBillWithoutValidation
    split_demo_test.go:17: panics with total = 0, people = 0: integer divide by zero at split.go:12:15
```

Each counterexample is a real input. Before reporting it, `ForAll` runs the
real property on it to confirm. It looks for a simple one: short slices and
strings, small numbers and plain letters. Where that would take too long, as
it can with multiplication, it settles for the first one it finds.
