# Classic Go bugs

34 small bugs that Go programmers really make, each next to a fixed version.
The tests hold both to the same rule. The proof for the bug must fail for the
right reason, and the one for the fixed version must pass.

They also show whether a change to go-proof makes it slower:

```
go test -count=1 -v ./examples/bugs
```

The times below are seconds on one desktop computer, to compare with each
other rather than with yours. The first proof in a run also loads the source.

| Bug | File | Function | Bug found | Fix proved |
| --- | --- | --- | --- | --- |
| Adding two large numbers overflows | `numbers.go` | `Midpoint` | 0.13 | 0.06 |
| Comparing by subtraction overflows | `numbers.go` | `Compare` | 0.05 | 0.00 |
| `n%2 == 1` misses negative odd numbers | `numbers.go` | `IsOdd` | 0.01 | 0.01 |
| A conversion cuts off the number before it is checked | `numbers.go` | `Port` | 0.00 | 0.00 |
| Going back from 0 on a ring gives -1 | `numbers.go` | `Previous` | 0.06 | 0.07 |
| Subtracting unsigned numbers wraps round | `numbers.go` | `HasRoom` | 0.00 | 0.00 |
| Dividing before multiplying gives 0 | `numbers.go` | `Percent` | 0.01 | 0.27 |
| One page too many when the last is full | `numbers.go` | `Pages` | 0.01 | 2.44 |
| Doubling a delay overflows | `numbers.go` | `Backoff` | 0.00 | 0.00 |
| A `uint8` loop counter never gets past 255 | `numbers.go` | `SumTo` | 0.11 | 0.13 |
| The 400-year rule is forgotten | `numbers.go` | `IsLeap` | 0.00 | 0.01 |
| Slicing off more items than there are | `slices.go` | `LastFew` | 0.04 | 0.08 |
| A loop reads one past the end | `slices.go` | `Sum` | 0.03 | 0.83 |
| A binary search misses the last item left | `slices.go` | `Find` | 1.13 | 5.39 |
| Two `append`s share the same memory | `slices.go` | `WithEach` | 0.01 | 0.01 |
| Removing items in a loop skips the next one | `slices.go` | `Without` | 0.80 | 0.19 |
| `range` changes a copy of each item | `slices.go` | `PayInterest` | 0.00 | 0.00 |
| Starting from 0 is wrong if all are negative | `slices.go` | `Largest` | 0.02 | 0.02 |
| An odd item at the end is lost | `slices.go` | `Pairs` | 0.48 | 1.73 |
| `append` to a slice made with a length | `slices.go` | `Doubled` | 0.03 | 0.01 |
| A getter hands out its own slice | `slices.go` | `Members` | 0.00 | 0.00 |
| Text is cut halfway through a character | `text.go` | `Shorten` | 0.03 | 0.08 |
| `TrimLeft` used for `TrimPrefix` | `text.go` | `WithoutTag` | 0.01 | 0.00 |
| `case`s expected to fall through | `text.go` | `IsVowel` | 0.00 | 0.00 |
| Two texts joined into a key can clash | `text.go` | `Key` | 0.01 | 0.00 |
| Writing to a nil map | `maps.go` | `Add` | 0.00 | 0.00 |
| A missing map key looks like 0 | `maps.go` | `Price` | 0.01 | 0.01 |
| The result depends on map order | `maps.go` | `Winner` | 0.00 | 0.01 |
| An inner `err :=` hides the outer one | `errs.go` | `Read` | 0.42 | 0.00 |
| A nil pointer in an interface isn't nil | `errs.go` | `WithinLimit` | 0.00 | 0.00 |
| `==` misses a wrapped error | `errs.go` | `IsOverLimit` | 0.00 | 0.00 |
| A deferred call's arguments are fixed early | `errs.go` | `Audit` | 0.00 | 0.00 |
| `recover` called one level too deep | `errs.go` | `Safely` | 0.00 | 0.00 |
| A method changes a copy of its receiver | `errs.go` | `Add` | 0.00 | 0.00 |

`gaps_test.go` has 19 more bugs that go-proof can't see yet, and the reason it
gives for each.
