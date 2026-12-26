# How far you can trust "proved"

A proof tool is only useful if "proved" is never wrong. This page says what
"proved" means here, how that is checked, what is still taken on trust, and
the gaps we know of.

## What "proved" means

When `prove.ForAll` passes, every `prove.Check` the property gets to is true
(or it returns true, if it returns a `bool`), and nothing it calls panics, for
every input that:

- `prove.Given` doesn't leave out. Each `Given` is a promise about the
  callers that the proof doesn't check;
- needs no slice, string or map longer than the limit, nor a chain of pointers
  from one value of a type to the next, as in a linked list. Without
  `prove.MaxLength`, an input that may be longer than 8 fails with "cannot
  prove". With it, the result says "proved for all inputs up to length N".
  Strings have a limit of their own with `prove.MaxTextLength`, and the result
  gives both;
- needs no loop to go round, or recursion to go deeper, more than 16 times
  (or `prove.MaxIterations`). If any input would, the test fails with
  "cannot prove" rather than passing.

It is about `int` being 64 bits, so where it has 32 the test fails with "cannot
prove". It assumes that package-level variables the property reads don't change
once the program has started, other than through a pointer the property is given.
A slice or map that the property is given never shares memory with one that a
package-level variable or a variable of the test holds, so changing it changes neither.
If the proof takes longer than its timeout (a minute, or `prove.Timeout`), or the tests use more than about 4 GB
of memory (or `GOMEMLIMIT`), the test fails with "cannot
prove", even if the message says that shorter inputs are proved. Code that isn't supported also fails with "cannot prove", never
passes.

A `prove.Check` that no input gets to fails with "cannot prove", as it would
say nothing, even if the prover skips the code it is in. So does one inside
code that uses `defer`, where a `recover` could hide that it failed.

## The checks

Each step from your Go code to an answer can go wrong in its own way. These
are the checks against each.

| Check | What it catches |
| --- | --- |
| **Every "no input breaks it" answer is checked.** The SAT solver writes down each step of its reasoning, and a separate, much smaller checker (`internal/refute`) confirms each step follows from the clauses. | A bug in the SAT solver claiming there is no answer when there is one. |
| **Every counterexample is checked twice.** The values the solver finds are put back into the formulas and worked out directly (`term.Eval`). Then the property is run with them in real Go, which must return false, or panic where the formulas say. If either disagrees, the test fails without reporting the counterexample. | A wrong circuit, or a wrong translation, reporting a bug that isn't there. |
| **Proofs over small inputs are rechecked.** When every input is a bool or an 8- or 16-bit integer, with at most 16 bits in all, the proved property is also run in real Go on every input, within a time budget (see `prove.Recheck`). This project's CI rechecks every input, with no time budget. | A wrong translation, circuit or solver claiming a false property is proved, for small inputs. |
| **Other proofs are rechecked on some inputs.** When there are too many inputs to try, the proved property is run in real Go on up to 1,000 small ones. If there are more small ones than that, half of the 1,000 start from inputs that `prove.Given` allows and that get to each `prove.Check`, and some use numbers from the formulas. Parts of an input that a proof can't see into, such as the fields of a `big.Int`, are filled with junk in some of them. | A wrong translation claiming a false property is proved, when a small input breaks it. |
| **Random tests with false claims must fail.** Whole tests are written at random, with tables, subtests, variables outside the property, trees, times, errors, `reflect.DeepEqual`, pointers into other inputs, and structs with functions, interfaces and hidden fields. Each property is first run in real Go to see which numbers it works out, and then `prove` is asked to prove that it never gives one of them. That shares no code with the prover. In the same runs, whether or not a property is proved, the formulas must allow whatever Go does on up to 1,000 small inputs. Every `go test` writes 60 tests, and GitHub writes 8,000 new ones each night. | A false property that is proved, wherever the mistake is, for the features that the random tests use. |
| **Proofs are run while measuring coverage.** Under `go test -cover`, each proved property is also run in real Go on a few inputs, of any type, that between them reach all the code the proof does. If one fails a check, returns false or panics, the test fails. | A wrong translation, for those few inputs only. |
| **The translation is tested against real Go.** Hand-written functions are compiled by Go and compared with their formulas, worked out by `term.Eval`, on pairs of 8-bit inputs. `term.Eval` itself is checked against Go's own operators on every pair of 8-bit values. Floats are checked against Go's rounding. | Mistakes in how Go's operators, conversions, slices, structs and other features are turned into formulas. |
| **The translation is fuzzed against real Go.** Random functions over integers of every width, with arithmetic, shifts, conversions and branches, are translated and compared with Go. So are random formats for `fmt.Sprintf`, with random flags, widths, verbs and arguments, where the formulas must allow exactly the text Go prints. Properties that use `prove.Check` are compared with the same ones returning a bool. Their seeds run in every `go test`, and GitHub fuzzes each for five or ten minutes each night. | Mistakes in integer code and formatted text that nobody thought to write a test for. |
| **Random programs are compared with compiled Go.** Programs that share memory through slices, `append`, maps, pointers, structs, arrays and closures, in loops, branches and `defer`, and that use strings, interfaces, generic code or floats, are compiled by Go with and without optimisation and run. The formulas must allow what each did. Every `go test` tries 150 programs, and GitHub tries 20,000 new ones each night. Random trees, and other types that contain themselves, are compared too, some of them just past the limits. So are programs given pointers that point at and inside each other. | Mistakes in how memory, loops, panics and the order of a statement are turned into formulas. |
| **Programs with goroutines are compared with every order.** Random programs that start goroutines, share variables by way of mutexes, `sync.Once` or `sync/atomic`, and wait for them, rightly or wrongly, are worked out step by step in every order that Go could run them in. The formulas must allow each result, and must say "cannot prove" if any order has a data race, panics or waits for ever. Every `go test` tries 150 programs, and GitHub tries 20,000 new ones each night. | A proof that only holds for some orders, which running the code would hardly ever show. |
| **The solver is tested against brute force.** Small random problems are solved and the answers compared with trying every value. Each logic gate is tried on every choice of inputs. | Mistakes in the SAT solver and the circuits. |
| **The function proved is the one being run.** The source found for a proof must be where the running program says the property's code is. If not, the test fails with "cannot prove". | A proof of some other property, when the call isn't written plainly, as with `defer prove.ForAll(...)`. |
| **The source read is what the test was built from.** The version of Go, the versions of modules and the build tags must be the same, and no file may have changed since. Flags that swap source or change what code means, such as `-overlay` and `-gcflags=-lang=go1.21`, fail with "cannot prove". | A proof about other code than the test runs. |
| **Planted bugs must be caught.** `go test -tags mutants ./internal/mutants` puts 292 known bugs into the translation, pointers inside other inputs, parts of inputs that a proof can't see, goroutines, mutexes, mocks, text, formatted text, the log, regular expressions, sorting, times, dates, types that contain themselves, variables from outside the property, `reflect.DeepEqual`, `prove.Check`, circuits, SAT solver, checker, recheck, giving up, the limit on memory, coverage and the check of how the test was built, one at a time, and fails if the tests miss any. CI runs it on every push. | Tests that have quietly stopped checking what they should. |
| **The prover proves parts of itself.** Some of its own functions (literals, signed values, bit masks and division in the formulas, adding, subtracting, shifting and resizing constants of every width, what `term.Eval` gives for 64-bit sums, shifts and comparisons, simplifying conditions, the span of numbers that sums, conversions and comparisons can be in, the restart sequence of the SAT solver, its queue of variables and the clauses it is given, and the checker, for small sets of unit clauses) are proved with `prove.ForAll`, each beside a broken twin that must fail. | Bugs in that code, checked a second way. |

## What is still trusted

These have tests but no independent check on every answer:

- **The Go toolchain.** The prover reads your code as Go's type checker and
  `golang.org/x/tools/go/ssa` see it. If they are wrong, the proof is about
  the wrong code.
- **The translation to formulas** (`internal/symex`), for anything a
  recheck doesn't try: most values of wide inputs such as `int`, strings,
  slices and maps. Random programs are compared with Go, but they call only a
  few functions of the standard library. Hand-written tests check the others.
- **The circuits** (`internal/solve`). The checker confirms the solver's
  reasoning from the clauses it was given. It can't tell whether those
  clauses mean what the formulas mean. Tests compare the circuits with
  `term.Eval` on random formulas.
- **`prove.Given` and the other functions of package `prove`**, which the
  prover recognises by name.

- **Functions that the compiler replaces with its own**, such as those in
  `math/bits`, do what their Go source says. Where that source only panics, as
  behind `crypto/subtle`, the prover describes what they do instead. A test
  looks for any others in the version of Go it runs with.
- **How `testing` names subtests.** In a table-driven test, a proof leaves out
  the rows that can't have given the running subtest its name. Tests compare the
  names it expects with those that Go gives.
- **The clock reads 1885 or later.** `time.Now` may give any time from then on,
  in any time zone, whether or not it is later than the last one. Tests check
  that times made by Go in many ways are all possible, as inputs and from
  `time.Now`.

## Known gaps

- On Windows, the flags given to `go test` can't be seen, so `-overlay`,
  `-toolexec`, `-modfile`, and the first of several `-gcflags` or `-ldflags`,
  go unnoticed there. In `GOFLAGS` they are noticed. The same goes anywhere
  for a test built with `go test -c` and run by itself.
- Two slices or maps in the inputs never share memory, and neither leads back to
  itself. Go can make a `Node` whose `Children []Node` holds that same slice, and
  a proof says nothing about one. A tree read from JSON is never like that.
  Nor does a slice share memory with an array in the inputs, or a pointer point
  into the spare room past the end of a slice, where `append` may write.
  No slice or map in the inputs is one that a package-level variable or a variable
  of the test holds either, so a proof says nothing about `Sort(defaults)` if
  `Sort` also reads `defaults`.
  Pointers are covered when they are equal, go round in a circle, or point at a
  field, an array element or a slice element of another input, or at a
  package-level variable that the property uses. A pointer to an array may also
  point at several elements in a row of a slice or of a longer array, as
  `(*[2]int)(s)` does. That isn't covered: where the code could tell, the test
  fails with "cannot prove".
  The same goes for a pointer that may point inside a value that only it leads to,
  such as a `Node` kept inside the `Tree` that its own `Tree` field points back at.
  Two pointers to arrays of the same length are covered when they are equal, but not
  when they overlap in part, as `(*[2]int)(s)` and `(*[2]int)(s[1:])` do. A proof says
  nothing about those, as it says nothing about slices that share memory.
- A file saved while `go test` is compiling may be proved as it is after the
  save, though the test was built from what it was before.
- Only inputs with at most 16 bits in all are rechecked in full. A property over
  an `int` is run on at most 1,000 small inputs. A recheck may miss a mistake
  that shows only for others. It never makes a pointer point at a package-level
  variable, or a slice share memory.
- A recheck that runs out of time stops part way. The test still passes. If it
  was to run every input, `go test -v` says how many it covered.
- The digits of a number printed with `%d` are unknowns that the formulas
  tie to the number, rather than worked out from it. A mistake there could
  rule some numbers out, and a proof would then say nothing about them. A
  test proves, for every width, that reading the digits back never wraps
  round, and from that each number has exactly one text. That last step is
  argued by hand, not checked, except for 8-bit numbers, where a test proves
  it outright. The formulas also say that two numbers are equal just if their
  digits are. That follows, and a test proves it for numbers of 8 and 10 bits.
- With `%.2f` and the like, an integer over a power of ten, such as
  `float64(pence) / 100`, is written from the integer's own digits, when it is small
  enough that rounding can't show. Why that is so is argued in a comment
  (`shareText`), and tests compare it with Go on either side of the largest one.
- How a `bytes.Buffer` makes room, and how `fmt.Fprintf` calls `Write`, are
  described by hand, as are the searches that Go writes in assembly, such as
  `strings.Index`. Random tests with false claims use all of them.
- `sort.Slice` and `sort.SliceStable` aren't followed through Go's own
  code but described by what Go promises, and a proof rests on that
  description. It holds only for a `less` that compares just the two
  elements and is a consistent ordering, which the prover checks for the
  inputs at hand. A `less` that calls `prove.Given` is unsupported, as Go may
  never make the comparison that would rule inputs out. A proof assumes that
  a sorted order exists, as one always does for a consistent ordering. Tests
  prove that for up to 8 elements, one more element at a time. The same step
  works for any number, but for more than 8 that is argued by hand, not
  checked.
- `strings.EqualFold`, `strings.ToLower`, `strings.ToUpper` and
  `strings.TrimSpace`, and `ToLower` and `ToUpper` in `unicode`, aren't followed
  through Go's own code either. They are described using the tables of the Go
  version you run. Tests compare them with Go for every character that has a
  case, and for random text full of odd spaces and invalid UTF-8.
- `reflect.DeepEqual` is described by the rules in its documentation, as it
  works from types while the program runs. Tests compare it with Go on
  thousands of pairs of values, with nil and empty slices, NaN, shared memory,
  circles of pointers and slices that hold themselves among them.
- Dates are worked out from seconds by hand-written rules, not by following
  package time, which would take too long. The year, day and weekday are unknowns
  that the formulas tie to the seconds. A mistake there could rule some times out.
  Tests compare the rules with Go for every day of 400 years, after which the
  calendar starts again, and random sums with dates for a few times each. If a
  later Go changes the code that these rules stand for, proofs follow that code
  instead. A time zone other than UTC may have any offset at any time, so a rule is
  proved only if it holds in all of them.
- Goroutines are followed one at a time, each in full, where it starts. That
  stands for every order as long as none uses a variable that another may be
  changing, which the prover checks for each use. Those that share a variable
  by way of a mutex or `sync/atomic` are followed again, in every order that they
  could take turns in. That this is enough is argued by hand, and tested on small
  programs, not proved. Mutexes, `sync/atomic`, `sync.WaitGroup`,
  `errgroup.Group` and the context from `errgroup.WithContext` are described by
  what their documentation says, not followed through their code.
- testify's mocks are followed through testify's own code, except for the parts
  that use `reflect` or the call stack. Those are described by hand, for the
  versions of testify that were tested. A test proves that mocks with two
  expectations and two calls do what a few plain lines say, and runs testify
  itself on every one of those cases.
- `slices.SortFunc` is followed through the installed Go version's own
  code, so a proof that depends on how it orders equal elements holds for
  that version only. Go doesn't promise that order. `slices.SortStableFunc`
  avoids this.
- Much of the prover can't yet prove itself. The SAT solver's search, and so
  everything that solves a formula, takes too long to prove, and the recheck
  is built on `reflect`.
- Go doesn't say whether `x + f()` or `x += f()` reads `x` before or after
  calling `f`. If the call changes `x`, the proof fails with "cannot prove",
  even where Go's own compiler always does it one way. The same goes for
  `s[i] + f()` where `i` is out of range and the code recovers from the panic,
  as the call may or may not have been made by then.
- On processors that can work out `x*y + z` with one rounding, such as
  arm64, Go may round either way, so proofs that do that sum with floats
  fail with "cannot prove".

## If you find a false "proved"

Please open an issue at <https://github.com/lordtatty/proofs/issues> with the
property, the code it calls, your Go version and the output of `go test -v`.
A wrong "proved" is the most serious bug this project can have.
