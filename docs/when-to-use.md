# When to use a proof

Each kind of test asks a different question. A proof asks: **does this rule
hold for every input of this function?**

| Test | Question it answers |
| --- | --- |
| Proof | Does this rule hold for every input? |
| Unit test | Is the answer right for the examples I picked? |
| Fuzz test | Can lots of generated inputs break it? |
| Integration test | Does it work with the real database, network, files or clock? |
| Browser test | Can a person actually do it? |
| Acceptance test | Did we build what the business meant? |

Proofs add to your other tests. They don't replace them.

## Which test should I write?

- A rule about every input of a pure function: **proof**.
- An example someone would want to read: **unit test**.
- Messy input, or code `prove` can't handle: **fuzz test**.
- Code that touches a database, network or files: **integration test**.
- A person clicks through it, and it matters if it breaks: **browser test**.
- Someone outside engineering decided how it behaves: **acceptance test**.

Often the answer is two of these. A price calculation might have a proof that
the total is never negative, and a unit test showing one worked example.

## Where proofs pay off

```go
func Abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}
```

`Abs` is never negative, except for one `int` in 2^64: negating the smallest
one overflows back to itself. Unit tests only find that if you think of it.
Fuzzing may not find it either: 3 million tries missed it when we ran it. A
proof finds it in under a second:

```
fails when x = -9223372036854775808
```

Look for rules like these:

- Nothing overflows: a total of positive prices is positive.
- Nothing panics: no index out of range, division by zero or nil pointer.
  Every proof checks this, whatever its rule.
- Results stay in bounds: a clamped value is between the limits.
- Two functions agree: the fast version matches the simple one.
- Round trips: decoding what you encoded gives back what you started with.

A proof saves you writing "what about this value?" tests. Keep the unit tests
that explain the code. When a proof finds a counterexample, add it as a unit
test too, so the next reader sees the case that went wrong.

## Saying what must be true

Write a proof as you would a unit test: set up, call the function, then check
the result. `prove.Check` takes any true-or-false Go expression, and can go in
an `if` or a loop:

```go
prove.ForAll(t, func(from, to bank.Account, amount int) {
	before := from

	moved := bank.Transfer(&from, &to, amount)

	if !moved {
		prove.Check(from == before)
	}
})
```

Make one claim in each check, so that a failure says which one is wrong.

To compare whole results, use `reflect.DeepEqual`. One check then covers every
field, including any you add later:

```go
prove.Check(reflect.DeepEqual(got, want))
```

A failure names the first part that differs:

```
got.IDs is ["a"]
want.IDs is ["" "a"]
```

As always in Go, `DeepEqual` takes a nil slice and an empty one to be
different. Where that doesn't matter, compare the slices with `slices.Equal`.
A failure shows both of those too, as it does what any other function in a
check is called with.

Failures leave out the fields of a struct that are zero, as Go code does, so
`{Ready:true}` has nothing else set and `{}` has nothing set at all.

A rule that is a single expression can return a `bool` instead of calling
`prove.Check`.

To prove that something panics when it should, catch the panic in a small
helper and check what it returns:

```go
func panics(f func()) (caught bool) {
	defer func() { caught = recover() != nil }()
	f()
	return false
}

prove.ForAll(t, func(percent int) {
	prove.Given(!ValidPercent(percent))

	prove.Check(panics(func() { MustPercent(percent) }))
})
```

`prove.Check` can't go inside code that uses `defer`, as a `recover` there
could hide that it failed. Save the result and check it afterwards.

To say that a branch never runs, call `panic` in it. A `prove.Check(false)`
there can't pass, as `prove` refuses any check that no input gets to.

## Limiting the inputs

Start without `prove.Given`. Add one only when a counterexample shows an
input the function was never meant to handle, and use the check your code
already has:

```go
prove.Given(pricing.ValidQty(qty))   // good: a real rule, kept in one place
prove.Given(qty > 0 && qty <= 10000) // avoid: a guess that can drift from the code
```

Every `Given` is a promise that callers never pass anything else. The proof
doesn't check that promise, so something must: usually a test that the
caller rejects invalid input.

To prove something only up to a length, use `prove.MaxLength(5)`. The result
then says "proved for all inputs up to length 5". Keep
`prove.Given(len(xs) <= 5)` for when the code really does reject anything
longer.

Short lists are often enough, but short text never equals `"approved"`. Give text
a limit of its own, at least as long as the words your code looks for:

```go
prove.ForAll(t, func(orders []Order) {
	// ...
}, prove.MaxLength(3), prove.MaxTextLength(8))
```

The result then says "proved for all inputs up to length 3, with text up to
length 8". That is much quicker than lists of 8.

Fields of a struct that the code never reads cost nothing, however much they lead
to, and don't count towards a length. So a function that takes an `*http.Request`
and only reads its `Method` is quick to prove.

## Rewriting a function

When you replace a function with a faster or simpler one, keep the old one in
your test file and prove that nothing changed:

```go
prove.Same(t, oldTotal, Total)
```

It covers every input, including ones the old function got wrong.

## Rechecking a proof

Once a property is proved, `ForAll` and `Same` also run it in real Go. If running
it disagrees with the proof, the test fails with `prove: internal error`. That's
a bug in `prove`, not in your code, so please report it.

- When every input is a bool or an 8- or 16-bit integer, with at most 16 bits in
  all, they run it on every input.
- Otherwise they run it on up to 1,000 small inputs, such as numbers close to
  zero, the largest and smallest ones, short text and lists, nil pointers and
  equal ones. They also use numbers that your code compares with. The inputs are
  the same each time.

Inputs that a `prove.Given` leaves out don't count.

A recheck usually takes milliseconds. It may take as long as the proof did,
but at least one second and at most two. If it runs out of time, the proof
still stands. If it was to run every input, `go test -v` says how many it got
through. A property that is slow to run, or whose `Given` leaves out most inputs,
can do that.

To give a recheck as long as it needs, as in CI, run
`PROOFS_RECHECK=all go test ./...`. To turn it off for one proof, use
`prove.Recheck(false)`.

## Coverage

`go test -cover` counts the code your proofs reach, along with the code your
other tests run. There is nothing to turn on, and `-coverprofile` and
`go tool cover -html` work as usual. To see what the proofs alone reach, pick
them by name with `-run`.

A proof doesn't run your code, so once it passes, `prove` asks the solver for a
few inputs that between them reach everything the proof does, and runs the
property on those. A line that stays red is one that:

- no proof or other test calls;
- only inputs that `prove.Given` leaves out can get to;
- or no input gets to, such as a panic that the proof shows can't happen.

As with any test, reaching a line doesn't mean the property says anything about
it. If the proof's time runs out first, `go test -v` says that some lines it
reaches may be missing.

## What it can't do yet

If code isn't supported, the test fails with `cannot prove` and the reason.
It never passes without a proof. If the reason is inside Go's library or another
module, the message names the line of your code that calls it:
`unsupported in the call to os.Getenv (os/env.go:101)`.

Code that no input reaches needn't be supported. So if just one branch uses a channel,
say, rule it out with a `prove.Given` before the code runs, and prove the rest.

- **Supported:** integers, floats, bools, strings, structs, pointers, arrays,
  slices, maps, methods, generic functions, closures, functions as values,
  `defer` and `recover`. Go loops over a map in any order, and a proof covers
  every order.
  Turning a slice into an array, as in `[4]byte(b)`, works, but not using it
  through a pointer, as in `(*[4]byte)(b)[0] = 1`.
- **Constant text**, such as a long message or a prompt, can be up to 65,536 bytes.
  Passing it on, joining it to other text and comparing it are quick. Searching text
  that long for an input can take too long.
- **Floats** round exactly as in Go. They include NaN and the infinities, so
  most rules need `prove.Given(x >= 0 && x <= 1e6)` or similar to leave those
  out. Floats can't be in the keys of a map. On processors that can work out
  `x*y + z` with a single rounding, such as arm64, proofs that do that sum
  can't pass, as Go may round either way.
- **Partly supported:** errors and other interfaces. You can compare them, call
  their methods, and use type assertions and type switches. `errors.New`,
  `fmt.Errorf`, `errors.Is`, `errors.As` and `errors.Join` work, but reading
  the text of an error made by `fmt.Errorf` doesn't yet. An interface can't be
  the key of a map.
- **Parameters** can be of a type that contains itself, such as a linked list, a
  tree with a left and a right, or a tree from JSON with a slice of children.
  `prove.MaxLength` says how many can come in a row. For a tree with a slice of
  children it limits both the levels below the top and the children of each, and
  2 or 3 is as much as most proofs have time for: 2 for a slice of pointers, as
  any of those may be equal. A proof covers pointers that go round in a circle
  too, so code that follows them, `[]*Node` included, needs a `prove.Given` that
  says they end. A slice or map never leads back to itself.
- **Parts of a parameter that a proof can't see into** are fine as long as the
  code only copies them, or compares them with nil: what an interface other than
  `error` holds, functions, channels, complex numbers, and fields that another
  package keeps to itself, such as those of a `sync.Mutex` or a `big.Int`. So a
  proof can take a `*Server` that has a logger and a mutex. If the code calls such
  a function, locks the mutex, or prints or compares what the interface holds, the
  proof fails with "cannot prove", and says which part it was and where. Set that
  part in the property to go on, as in `s.Log = io.Discard`.
- **Pointers in the inputs** may be nil, equal, or point inside something else,
  as `h.P = &h.N` or `x = &xs[0]` do, or at a package-level variable that the
  code uses. A proof covers all of these. If callers never do that, say so with
  a `prove.Given` such as `h.P != &h.N` or `cfg != &DefaultConfig`. A proof
  doesn't cover two slices that share memory, or a slice of an array that is
  also in the inputs.
- **Times:** `time.Now`, `time.Since` and `time.Until` work. The clock may read
  any time from 1885 on, and needn't move forwards, so a rule that depends on
  what it reads can't be proved. Take the time as a parameter for that.
  Comparing times and adding to them work too, and so do dates, such as
  `time.Date`, `AddDate`, `Weekday`, `Truncate` and `Format`. A time that is an
  input can be in any time zone, where clocks may change at any time. So a rule
  about its date often needs `t.UTC()` first. The name of a zone other than UTC
  isn't known, so nor is a time as text there. Rules about dates are quickest
  with a `prove.Given` that says which years they are for.
- **Up to a limit:** slices, strings and maps (say how long to cover with
  `prove.MaxLength`, and `prove.MaxTextLength` for strings alone), and loops and
  recursion (16 rounds, or 16 calls deep,
  unless you set `prove.MaxIterations`).
- **Package-level variables** work if nothing changes them once the program has
  started, like most tables, settings and errors. A table of numbers, bools or
  text, or a regular expression, may be set by a function called `init`, or the
  first time it is needed by the only call to a `sync.Once`. What variables lead
  to counts too, such as the elements of a slice. If any code might change one, a proof
  that reads it can't pass. Nor can it if the first value isn't certain, such
  as one that depends on map order.
- **Variables of the test** work if they are set once, before the property, to
  a function literal, a row of a table, or a value worked out from constants,
  and nothing changes them. `ctx := context.Background()` does, but not
  `t.Context()` or `context.WithCancel`, which use channels. A proof covers every
  row of a table, or just its own row inside `t.Run(tt.name, ...)`, if no other
  row has that name.
- **Goroutines** work if the code waits for them with a `sync.WaitGroup` or an
  `errgroup.Group`, `SetLimit` and `WithContext` included. A proof covers every
  order they could run in, not just the ones that a test run happens to see. No
  goroutine may use a variable that another may be changing, so give each a
  variable or an element of its own, as in `out[i] = v`, or have them take turns
  (see below). Two goroutines can't
  write to one map, as Go doesn't allow that either. If the
  proof can't rule out a data race, it fails with "cannot prove" and says which
  goroutine is in the way, even if code that isn't supported comes later. The same goes
  for one that panics, that may never end, or that is still running when the property
  ends. `errgroup`'s `Wait` returns the error of whichever goroutine fails first, so a
  rule may say that there is an error, but not which of several it is. Inside a
  goroutine, use `ctx.Err()`, as
  `ctx.Done()` is a channel, and check results with `prove.Check` after waiting.
  For a group with `SetLimit`, call `Go` only in the goroutine that set the
  limit, as others could wait for each other for ever.
  `TryGo` isn't supported.
- **Goroutines that share a variable** by way of a `sync.Mutex`, `RWMutex`,
  `Once` or `sync/atomic` take turns, and a proof covers every order that they
  could go in. So a total under a mutex is proved, and so is a list that they
  append to, as long as the rule doesn't depend on its order. This has limits,
  each of which is a "cannot prove" that says what is in the way: at most 5
  goroutines that take turns, one turn for each (reading a total, unlocking and
  then writing it is two), one mutex locked at a time, and waiting for all of
  them before the property uses the mutex itself. `TryLock`, `sync.Map`,
  `sync.Cond`, `sync.Pool`, `atomic.Pointer` and `atomic.Value` aren't
  supported.
- **Mocks made with testify** work, including those that mockery writes, for
  testify v1.10.0 to v1.12.1, but not from a `vendor` directory, as that doesn't
  say which version it has. Make one inside the property with `&MockStore{}`,
  not `NewMockStore(t)`, as a property can't use `t`. `On`, `Return`, `Once`,
  `Times`, `Run`, `mock.Anything`, `mock.AnythingOfType`, `mock.MatchedBy` and
  mockery's `EXPECT()` are supported. `mock.IsType`, `mock.FunctionalOptions`
  and `WaitUntil` aren't. Instead of `AssertExpectations(t)`, check what `Calls`
  holds, such as `len(store.Calls) == 1`. A call that no `On` allows is a panic,
  so it fails the proof. Mocks can be given times and durations. As in a test, a
  `time.Time` only matches one in the same zone, so give `On` a time worked out
  the way the code does it, or use `mock.MatchedBy(at.Equal)`. A function given to `mock.MatchedBy` can't change
  anything. Goroutines can't share a mock, as it unlocks its mutex halfway
  through a call; give each its own, or use a stand-in written by hand, such as a
  struct with a field for each function.
- **Not supported:** complex numbers, channels, and `defer` or `recover`
  inside a range over a function.
- **Calls to other packages** are followed, including into the standard
  library and other modules, but only work if everything they use is
  supported. `math/bits`, `cmp`, `maps`, `slices` (including sorting short
  lists), `strings` (including `strings.Builder`), `bytes`
  (including `bytes.Buffer`), `strconv`'s functions for
  integers, `unicode` and `unicode/utf8` mostly are. So are the simpler
  functions in `math`, such as `Abs`, `Floor`, `Round`, `Sqrt`, `Max` and
  `IsNaN`. `math.Exp`, `math.Log` and `math.Hypot` aren't
  yet. Rules that ignore case and the spaces around text usually take a few
  seconds with `MaxLength` at 4, if they use `strings.EqualFold` and
  `strings.TrimSpace`. `strings.ToLower` and `strings.ToUpper` are slower, so
  keep it at 2 or 3 there, or say with `prove.Given` that the text is plain
  ASCII. Leaving your module adds about a second to a
  package's tests. `slices.SortFunc` is followed through Go's own code, so a
  rule that depends on how it orders equal elements is proved only for the
  Go version you run; use `slices.SortStableFunc` if that order matters.
- **`fmt.Sprintf`, `fmt.Sprint` and `fmt.Sprintln`** work when the format
  is the same for every input, though it may come through functions of your
  own, and the arguments are bools, integers, floats and strings, or nil.
  The verbs `%v`, `%d`, `%s`, `%q`, `%t`, `%x`, `%X` and `%T` work, with a width and
  the `-`, `+`, ` ` and `0` flags, and so do Go's own messages for mistakes,
  such as `%!d(string=hi)`. Floats work with `%f`, or `%.2f` and the like, up to
  15 places and below 2^63, but not with `%v`, `%g` or `%e`. A rule that depends on
  whether `%q` or `strconv.Quote` escapes a character past U+036F, such as an
  emoji, isn't proved. Structs, pointers, `%c`, `%q` for a number, a precision such
  as `%.2s`, `#`, `*` and `[1]` don't work yet. Nor does any value with a `String`, `Error` or `Format` method that fmt would call, or `%T` for
  a generic type or an error from the standard library. A message
  made with any of these still works in `panic(fmt.Sprintf(...))` when
  nothing recovers the panic. Comparing what two numbers print takes a few
  seconds, and so does money, as in `fmt.Sprintf("%.2f", float64(pence)/100)`.
  `strconv.Itoa`, `FormatInt` and `FormatUint` are as quick in base 10 and 16, and
  `strconv.FormatFloat` works with `'f'` and a fixed number of places. Reading
  text back as a number, as in `strconv.Atoi(strconv.Itoa(x))`, takes about half a
  minute for an `int16` and too long for an `int32`.
- **`fmt.Fprintf`, `fmt.Fprint` and `fmt.Fprintln`** work the same way, to a
  `strings.Builder`, a `bytes.Buffer`, `io.Discard` or a type of your own whose
  `Write` method doesn't keep the slice that it is given. So do `fmt.Appendf`,
  `strconv.AppendInt` and the like. A rule about how much spare capacity a
  `bytes.Buffer` has, or what is in it, isn't proved, as Go doesn't promise
  either.
- **`log.Print`, `log.Printf` and `log.Println`** work with any arguments, but for one
  whose `String` or `Error` method might change something, which gives "cannot prove".
  What they write isn't part of the proof. They aren't supported if any code in the
  program, tests included, gives `log.SetOutput` something other than an `*os.File` or
  `io.Discard`, or calls `log.Default` or `slog.SetDefault`, as other code could then read
  the log. `log.Panic` counts as a panic. `log.Fatal` stops the whole program, so a proof
  can't pass if any input gets to it. While such a proof is rechecked, the log goes
  nowhere, so what tests that run in parallel log at that moment is lost too. A
  `*log.Logger` of your own and `log/slog` don't work yet.
- **Regular expressions** work when the expression is a constant, as in
  `regexp.MustCompile("^[a-z]+$")`. That covers `MatchString`, `Match`,
  `FindString`, `FindStringSubmatch`, the `Index` forms of those two, and
  `ReplaceAllString` with a constant that has no `$` in it. Finding all matches,
  splitting and `Longest` don't work yet.
- **Errors that record the call stack** with `runtime.Callers` work. A proof stands
  wherever the code is called from, so a rule about the stack itself gives "cannot
  prove".
- **`sort.Slice` and `sort.SliceStable`** are worked out from what Go
  promises of them: the result is in order by `less`, and `SliceStable`
  keeps equal elements as they were. `sort.Slice` may leave equal elements
  in any order, so a rule that depends on that order is reported as
  depending on an order Go doesn't promise, never proved. A `less` that
  reads anything but the two elements it compares, such as another slice or
  `i` and `j` themselves, isn't a consistent ordering (`<=`, say) or can
  panic gives "cannot prove", and one that changes anything or calls
  `prove.Given` or `prove.Check` is unsupported. Most proofs take a few
  seconds at the default length of 8. Those that compare the result with
  that of another sort, or sort by long strings, can still need a lower
  `prove.MaxLength`.
- **`reflect.DeepEqual`** works on any types that a proof supports, circles of
  pointers included. If it would have to look inside two errors or two time
  zones, it gives "cannot prove": compare those with `errors.Is` and `Equal`.
  The rest of `reflect` isn't supported.
- **Can be slow:** comparing two inputs that both have chains of pointers in
  them, rules that mix several multiplications or divisions, long
  slices, and some recursion. With floats, two multiplications of unknown
  numbers can be too many. Making them from small integers helps, as in
  `float64(pence) / 100` where `pence` is a `uint8` or `uint16`. A merge sort, or a greatest common divisor or
  Collatz function on any `int`, usually fails with "cannot prove: gave up
  after 60 s" (`prove.Timeout` changes how long it tries). If most of the work
  was on one function, the message names it and a call to it. If the inputs have a
  length, it then tries shorter ones for up to 15 seconds more. The message may
  then say "but it is proved up to length 5 of 8", or the test may fail with a
  short input that breaks the rule. A rule proved only up to a length may still be
  broken by a longer input: code that looks for two different IDs needs two of them
  to go wrong. Limit the inputs
  tightly with `prove.Given` (numbers below 32, say) or `prove.MaxLength`.
- **Can need a lot of memory:** the same rules. A proof gives up when the tests
  of its package use about 4 GB between them, rather than slow down your computer. If
  yours has more to spare, set Go's own limit, as in `GOMEMLIMIT=8GiB go test`,
  and if it has less, set a lower one. Go tests several packages at once, each
  with a limit of its own. Proofs that run at once with `t.Parallel()` share
  one, so one of them may give up for want of memory that another is using.

## What it will never do

- **Know what you meant.** It proves the rule you wrote. A discount that
  rounds the wrong way can still pass "the discount is never negative".
- **See outside your Go code.** Databases, networks, browsers and other
  services need other tests.
- **Vouch for the whole system.** It proves one function's rule, not that the
  right function is called at the right time.

## Writing code that can be proved

Put decisions in small functions that take values and return values. Keep
reading, writing and calling other services in a thin layer around them.
Prove the functions in the middle, and cover the layer around them with
integration tests.

See the [examples](../examples/) for how to write proofs, and for ones that
fail on purpose.
