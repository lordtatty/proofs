# Classic Go bugs

54 small bugs that Go programmers really make, each next to a fixed version.
The tests hold both to the same rule. The proof for the bug must fail for the
right reason, and the one for the fixed version must pass.

They also show whether a change to `prove` makes it slower:

```
go test -count=1 -v ./examples/bugs
```

The times below are seconds on one desktop computer, to compare with each
other rather than with yours. The first proof in a run also loads the source.

| Bug | File | Function | Bug found | Fix proved |
| --- | --- | --- | --- | --- |
| Adding two large numbers overflows | `numbers.go` | `Midpoint` | 0.08 | 0.04 |
| Comparing by subtraction overflows | `numbers.go` | `Compare` | 0.03 | 0.00 |
| `n%2 == 1` misses negative odd numbers | `numbers.go` | `IsOdd` | 0.00 | 0.00 |
| A conversion cuts off the number before it is checked | `numbers.go` | `Port` | 0.00 | 0.00 |
| Going back from 0 on a ring gives -1 | `numbers.go` | `Previous` | 0.03 | 0.03 |
| Subtracting unsigned numbers wraps round | `numbers.go` | `HasRoom` | 0.00 | 0.00 |
| Dividing before multiplying gives 0 | `numbers.go` | `Percent` | 0.01 | 0.09 |
| One page too many when the last is full | `numbers.go` | `Pages` | 0.01 | 1.33 |
| Doubling a delay overflows | `numbers.go` | `Backoff` | 0.00 | 0.00 |
| A `uint8` loop counter never gets past 255 | `numbers.go` | `SumTo` | 0.07 | 0.08 |
| The 400-year rule is forgotten | `numbers.go` | `IsLeap` | 0.00 | 0.00 |
| A discount is more than the price | `numbers.go` | `Discounted` | 0.00 | 0.00 |
| Prices as floats lose a penny | `numbers.go` | `Pence` | 0.09 | 0.27 |
| NaN isn't equal to itself | `numbers.go` | `HasChanged` | 0.00 | 0.00 |
| Whole numbers divided too early | `numbers.go` | `Hours` | 0.00 | 0.02 |
| Slicing off more items than there are | `slices.go` | `LastFew` | 0.02 | 0.05 |
| A loop reads one past the end | `slices.go` | `Sum` | 0.02 | 1.08 |
| A binary search misses the last item left | `slices.go` | `Find` | 0.28 | 1.66 |
| Two `append`s share the same memory | `slices.go` | `WithEach` | 0.01 | 0.00 |
| Removing items in a loop skips the next one | `slices.go` | `Without` | 0.03 | 0.01 |
| `range` changes a copy of each item | `slices.go` | `PayInterest` | 0.00 | 0.00 |
| Starting from 0 is wrong if all are negative | `slices.go` | `Largest` | 0.03 | 0.01 |
| An odd item at the end is lost | `slices.go` | `Pairs` | 0.00 | 0.03 |
| `append` to a slice made with a length | `slices.go` | `Doubled` | 0.00 | 0.00 |
| A getter hands out its own slice | `slices.go` | `Members` | 0.00 | 0.00 |
| `sort.Slice` compares the wrong way round | `slices.go` | `Ascending` | 0.95 | 0.05 |
| `less` reads a slice that `sort.Slice` doesn't move | `slices.go` | `ByScore` | 0.01 | 0.07 |
| Text is cut halfway through a character | `text.go` | `Shorten` | 0.02 | 0.04 |
| `TrimLeft` used for `TrimPrefix` | `text.go` | `WithoutTag` | 0.01 | 0.00 |
| `case`s expected to fall through | `text.go` | `IsVowel` | 0.00 | 0.00 |
| Two texts joined into a key can clash | `text.go` | `Key` | 0.01 | 0.00 |
| Two texts formatted with a dash between can clash | `text.go` | `Label` | 0.98 | 1.40 |
| The first word of blank text | `text.go` | `FirstWord` | 0.32 | 0.22 |
| Text of only spaces is taken for text | `text.go` | `IsBlank` | 0.00 | 3.41 |
| Broken characters are let through | `text.go` | `Clean` | 0.04 | 0.10 |
| Negative numbers are numbers too | `text.go` | `Quantity` | 0.21 | 0.06 |
| `..` is only looked for at the start | `text.go` | `InFolder` | 0.04 | 0.05 |
| There may be nothing to split at | `text.go` | `Value` | 0.02 | 0.01 |
| `Y` isn't taken as `y` | `text.go` | `IsYes` | 0.00 | 0.98 |
| One comma too many | `text.go` | `List` | 0.01 | 0.01 |
| The first byte is only part of a letter | `text.go` | `Initial` | 0.00 | 0.02 |
| Writing to a nil map | `maps.go` | `Add` | 0.00 | 0.00 |
| A missing map key looks like 0 | `maps.go` | `Price` | 0.01 | 0.00 |
| The result depends on map order | `maps.go` | `Winner` | 0.00 | 0.00 |
| An inner `err :=` hides the outer one | `errs.go` | `Read` | 0.22 | 0.00 |
| A nil pointer in an interface isn't nil | `errs.go` | `WithinLimit` | 0.00 | 0.00 |
| `==` misses a wrapped error | `errs.go` | `IsOverLimit` | 0.00 | 0.00 |
| A deferred call's arguments are fixed early | `errs.go` | `Audit` | 0.00 | 0.00 |
| `recover` called one level too deep | `errs.go` | `Safely` | 0.00 | 0.00 |
| A method changes a copy of its receiver | `errs.go` | `Add` | 0.00 | 0.00 |
| A nil pointer is followed | `inputs.go` | `Coins` | 0.00 | 0.00 |
| Giving to yourself makes money | `inputs.go` | `Give` | 0.00 | 0.01 |
| The text of a nil error | `inputs.go` | `Report` | 0.00 | 0.00 |
| A size changes one too early | `inputs.go` | `Parcel` | 0.00 | 0.00 |

`gaps_test.go` is for bugs that `prove` can't see yet, with the reason it
gives. There are none just now.
