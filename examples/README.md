# Examples

Each folder holds a small package and ordinary tests that use
`proof.ForAll`. Run them like any other tests:

```
go test -v ./examples/...
```

Every property here is proved, so `-v` shows `proved for all inputs` for each.

| Folder | What it shows |
| --- | --- |
| `abs` | The classic `Abs` bug, and how to state the exception openly |
| `clamp` | Several inputs, calls between functions, `proof.Assume` and a guard clause |
| `pricing` | Overflow in business logic, and proving safety within realistic limits using `proof.Assume` |

## Watching proofs fail

Properties that are false live in `*_demo_test.go` files behind the `demo`
build tag, so they don't break the normal test run. To see them fail:

```
$ go test -tags demo ./examples/...
--- FAIL: TestAbsNeverNegative (0.24s)
    abs_demo_test.go:16: counterexample: x = -9223372036854775808
FAIL
FAIL	github.com/lordtatty/go-proof/examples/abs	0.261s
ok  	github.com/lordtatty/go-proof/examples/clamp	0.368s
--- FAIL: TestTotalIsPositive (0.30s)
    pricing_demo_test.go:17: counterexample: qty = 2763881315066121247, unitPrice = 7863817856009454045
FAIL
FAIL	github.com/lordtatty/go-proof/examples/pricing	0.364s
```

Each counterexample is a real input that breaks the property. Before it is
reported, `ForAll` runs the real property on it to confirm.

## Writing your own

- The property is a function literal (or named function) returning `bool`.
- Its parameters can be any integer type or `bool`. The proof covers every
  value of each.
- It can't capture variables from the test. Pass everything as a parameter.
- To limit which inputs are covered, call `proof.Assume(condition)` at the
  top of the property. A guard clause that returns `true` early does the
  same thing.
- Supported so far: `+ - *`, comparisons, `if`/`else`, `&&`, `||`, `!`, and
  calls to other such functions in this module. Anything else, such as loops
  or division, fails the test with `cannot prove` and the reason.
