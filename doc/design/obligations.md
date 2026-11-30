# Obligations and contracts

This document describes how a Millipede function is proved safe and correct. It builds on the
obligations, the plain and `?` forms of partial operations and the `requires` and `ensures` clauses introduced in
[language.md](language.md).

## Obligations

An obligation is a statement that a partial operation is defined at the point where it runs. The
following operations carry one:

- `a[i]` on an array or slice, whose index must be in range;
- a slice `&a[lo...<hi]`, which must lie within the array;
- `put`, `take` and `[i]` on a `Slots` value, whose cell must be empty or full;
- `+`, `-` and `*`, whose mathematical result must fit in the type;
- `/` and `%`, whose divisor must not be zero;
- a borrow of two elements `&mut (a[i], a[j])`, whose indices must be in range and differ;
- a call of a function with a `requires` clause, whose precondition must hold.

The obligations of a function `f` are collected into one statement, `f.SafeGoal`, which says that
every obligation holds whenever the function's precondition holds. Its proof is `f.safe`, and it
is proved once for all the calls of `f`. A function that uses only the `?` forms and wrapping
arithmetic has no obligations, so its `f.safe` needs no proof.

In the Lean function that `mp def` defines, an operation whose obligation fails still returns a
value, a default one, so the Lean function is total. The proof of `f.safe` shows that this
never happens in a call that meets the precondition.

## Arithmetic that cannot overflow

Each of `+`, `-` and `*` comes in three forms. The plain form carries the obligation that the
result fits and compiles to the machine's instruction, the `%` form wraps around when the result
does not fit and compiles to the same instruction, and the `?` form returns `err` instead. The
forms exist for words and for bytes. The following functions show the three forms:

```lean
mp def nextW (n : UInt64) : UInt64 := n +% 1
mp def nextC (n : UInt64) : Result Unit UInt64 := n +? 1
mp def nextO (n : UInt64) : UInt64 := n + 1
```

`nextW` of the largest word is 0, and `nextC` of it is `err ()`. The obligation of `nextO`, that
`n + 1` is below `2^64`, is false for the largest word, so it cannot be proved until a
precondition bounds `n`.

Wrapping is well defined, but on a size or an index it is usually a mistake. For each function,
`#mp_report` counts the indices and slice bounds that are computed with a wrapping operator.

Division and remainder come in two forms. `a / b` and `a % b` carry the obligation that `b` is not
zero, and `a /? b` and `a %? b` return `err` when it is. A divisor that is a literal other than
zero discharges the obligation by itself.

## Contracts

A contract is the pair of a precondition, written after `requires`, and a postcondition, written
after `ensures`. In the postcondition, `result` stands for the result and `p'` for the final
value of an exclusive reference parameter `p`. In the following functions, the precondition of
the second call of `inc` follows from the postcondition of the first:

```lean
mp def inc (x : UInt64) requires x < 10 ensures result = x + 1 : UInt64 :=
  x +% 1

mp def twice (x : UInt64) requires x < 5 ensures result = x + 2 : UInt64 :=
  let y := inc x
  inc y
```

In a contract a machine word reads as the natural number it stands for. A comparison of words,
and an equation of words with arithmetic on a side, is a statement about naturals, so the
`ensures` of `inc` says that the result is the mathematical sum `x + 1`, and a goal shows it as
`↑result = ↑x + 1`, where `↑x` is the natural number of the word `x`. A word compared with a
natural, or passed where a natural is expected, is converted to a natural in the same way. An
equation of words without arithmetic, such as `p'.y = p.y`, means the same in both readings and
stays an equation of words. The plain operators of a body carry the obligation that their result
fits, so wherever the obligations of the body hold, the natural reading of its contract agrees
with what the code computes.

A contract that means arithmetic modulo the width of a word says so with `wrap`, or with the
wrapping operators, which stand for `wrap` of the plain ones. An equation whose arithmetic is all
wrapping is an equation of words, which the automation substitutes like any other, so a contract
may state an increment as `c' = c +% 1` when its callers' proofs rewrite with it. In the
following function the `ensures` is the wrapping sum, which a goal shows as `result = n + 1`
about words:

```lean
mp def nextW (n : UInt64) ensures result = n +% 1 : UInt64 := n +% 1
```

A subtraction of naturals is 0 when its second operand is the larger, so `mp def` warns of a
subtraction `a - b` in a contract when no comparison `b ≤ a` or `b < a` in the contract, or in the
`requires` of an `ensures`, bounds it. A numeral `b` is also bounded by a numeral lower bound of
`a`, as `0 < x` bounds `x - 1`. A predicate that a contract mentions reads words in the same way
when its body is written `contract% P`, as in `def Twice (k r : UInt64) : Prop := contract% r = k
+ k ∧ k ≤ 3`.

A contract is proved as `f.spec`, a Hoare triple about the Lean function `f`. The triple is
tagged for `vcgen`, so a proof of a caller's contract uses it. The same contract is also stated
as a plain fact, `f.post`, for proofs of a caller's obligations. Proofs about a caller use these
two and do not unfold the body of `f`, so a change to the body that keeps the contract leaves
them intact.

## How proofs are found

When a function is defined, `mp def` first tries to prove its obligations itself. It runs
the analyser, a verified interval analysis, then the tactic `mp_safe`, which splits the
obligations by branch and loop and closes them with `simp`, `omega` and `grind`, and last
the tactic `mp_auto`. When `mp_auto` fails on a function with eight or more calls, `mp def`
tries `mp_auto_calls`, which proves each call's `requires` from the contracts of the calls
before it, one call after another. It tries to prove the contract with `vcgen` and `grind`,
and then with `mp_auto`. When both fail on a function with six or more branches or eight or
more calls and no loop, it tries `vcgen` again, this time dropping the branches that the facts
of a path rule out, and proves each condition with only the facts that matter to it. After
that it tries `mp_auto_calls`. These attempts use the contracts of the callees and unfold
the predicates that the contract mentions when they are defined in the same file.

When an attempt fails, `mp def` reports it with a message that shows the goal left, and the
function is still defined. The programmer then proves the goal with `mp prove f.safe := …` or
`mp prove f.spec := …`, usually by `mp_auto` with extra lemmas. For `nextO` above, `mp def`
gives the following message:

```
info: the obligations of `nextO` were not discharged automatically; prove them with `mp prove nextO.safe := …` (the goal is `nextO.SafeGoal`); left:
n : UInt64
⊢ ↑n + 1 < 18446744073709551616
```

A program can be compiled only when `f.safe` exists for every function in it. The options
`mp.autoSafe` and `mp.autoSpec` turn the automatic attempts off for a definition, which then has
only `f.SafeGoal` and `f.SpecGoal` until they are proved.

## The analyser

The analyser works on the term that `mp def` builds. For each word and byte variable it computes
a range of values, and it uses the ranges to check indices and arithmetic.
Its soundness is proved once, for every term, so a function that it certifies has its
obligations proved with no further search. The ranges of the parameters come from bounds in the
`requires` clause. In the following function the analyser shows that `m + 48` fits in a word
from the precondition `m ≤ 8`:

```lean
mp def digit (m : UInt64) requires m ≤ 8 : UInt8 := (m + 48).toUInt8
```

When the analyser certifies only some of the overflow obligations, those are removed and the
remaining ones are left to `mp_safe` and `mp_auto`. The command `#mp_analyse f` reports what the
analyser certified for `f`. The analyser does not read bounds on fields of reference parameters
or on the results of callees, and it does not track the cells of a `Slots` value, so obligations
that depend on them go to the tactics.

## Loop invariants

A proof about a loop needs a loop invariant, a statement about the loop's state that holds before
every iteration. The state of a loop is a tuple of the variables that its body assigns. It begins
with the accumulator, a small variable that is not linear and that the last statement of the body
assigns, and when several qualify the accumulator is the one declared last. The other assigned
variables follow in the order they are declared, and then flags that record a `break` or a
`return`. A loop that assigns a single variable has that variable as its state. In the following
function the state is `(m, (n, ()))`, and the invariant names its components with a pattern:

```lean
mp def countBoth (w : Arr UInt64 4) ensures result ≤ 8 : UInt64 := do
  let mut n := 0
  let mut m := 0
  for i in 0...<4 do
    if w[i] == 1 then n := n +% 1
    if w[i] == 2 then m := m +% 1
  n +% m
mp prove countBoth.spec := by
  intro w; vcgen [countBoth] invariants
  · fun done _ (m, n, _) => m ≤ done.length ∧ n ≤ done.length
  all_goals (try have := range_split ‹List.range _ = _ ++ _ :: _›); grind
```

An invariant takes the counter values already done, those still to come, and the state, and the
lemma `range_split` gives the fact that the current counter is below the bound. For a contract, the automatic attempt tries the postcondition as the invariant. For obligations it tries
no invariant, then the precondition, then the postcondition, and then both.

An obligation inside a loop may depend on the loop's state, as when an index moves with each
iteration. Such a function is proved with `mp_auto invariants`, which takes one invariant for each
loop in the order the loops appear. In the following function, `j` stays in range because
`j + s = 4` holds before every iteration:

```lean
mp def walk (a : Arr UInt64 4) : UInt64 := do
  let mut j := 0
  let mut s := 4
  let mut t := 0
  for _ in 0...<100 do
    if s == 0 then break
    t := t +% a[j]
    j := j +% 1
    s := s -% 1
  t

mp prove walk.safe := by
  mp_auto invariants
  · fun _ _ (s, j, _) => j + s = 4
```

An invariant given to `mp_auto` or `mp_safe` reads words as naturals, like a contract. One given
to `vcgen` is a plain Lean term, in which a word compared with a natural is converted but
arithmetic on words wraps.

When a proof given by `mp prove f.spec` names loop invariants, the same invariants are also
tried for the obligations, so one invariant often proves both. A goal that is left is
reported at the invariant, with the components of the state named after the source variables.

## Contracts about events

A contract may say which calls a function makes. In the `ensures` of a function that makes calls,
`history` is the list of events before the call, `events` the events that the call appends, and
`exited` whether the call ends by `exit`. The oracle is `oracle`, and the answer to a call `c` made
after the events `pre` of this call is `oracle.answer (history ++ pre) c`. In the following function
the contract says that the call writes the greeting once, with the answer the oracle gives at
that point, and does not exit:

```lean
mp def greet ensures events = [writeCall.event (oracle.answer history writeCall)] ∧ exited = false
    : Unit :=
  let _w := sysWrite 1 "hello, world\n"
  ()
```

The contract is a statement about every run that starts before `exit`. Such a run ends with
the old history followed by a list of events, and the `ensures` holds of that list, of whether
the run exited and of the result, so a function only appends to the history. The `ensures`
fixes the events only as far as it states them: the contract of `greet` gives the one event
exactly, while a contract `events.length = 1` says that there is one event and nothing about
it. A run that starts after `exit` changes nothing, and `f.spec` states that too, so a caller's
proof continues after a callee that may exit and counts no events after it.

A caller's proof uses the callee's contract and not its body, so the events of a function are
proved from the contracts of the functions it calls. The automatic attempt unfolds the calls and
events that the contract names, those of the current file and imported ones. The invariant of a
loop that makes calls states the events so far after `history`. When the contract says
`events = t` and `t` names the loop's bound `N`, the automatic attempt tries as the invariant
that the events so far are `t` with `N` replaced by the number of iterations done; it then tries
the contract itself. Other invariants are given with `mp prove`. A contract that needs a lemma
relating the callees' values to the events is proved with `mp prove`, or automatically when the
lemma is a `@[simp]` lemma in the form that `simp` meets after `vcgen`: the contract of
`revStep`, that the bytes written are the bytes read, reversed, is proved so.

When `step` of a program has a contract about events, and `init` has one or makes no call,
`mp program` proves `p.reach`, which says that for every oracle every run keeps to the contracts
of `init` and `step`, and `p.events_reach`, the same for the trace that the compiler's theorem is
about. When the contract of `step` has a `requires` `R`, a step is related by `R r → E`, and the
proof that `R` holds of each root before `exit` is part of the induction that uses the theorem.
The trace of the program then follows from the two contracts by an induction on the number of
steps, without the body of `step`. The traces of `hello`, `revchunks` and the key-value server
`kvsrv` are proved so. The conjuncts of a contract about events that name none of `history`,
`events` and `exited` are its state part, which `mp def` also proves of a run from a world that
has exited, as `f.halt`. A caller then has the state part of the result after a callee that may
have exited, so a root invariant that the state part of `step`'s contract implies is carried by
`mp program` from the contract, without the body of `step`.

## Root invariants

A program's root invariant is declared by the clause `invariant I` of `mp program`. The command
generates two goals, that `init` establishes `I` and that `step` preserves it, and it tries to
prove them from the contracts of `init` and `step`. The second goal also says that `I` implies the
precondition of `step`. From the two, without further proof, it derives `p.inv`, which says that
`I` holds after any number of steps whatever the outside world answers, and `p.safe`, which says
that every obligation of every step holds. When a goal is not proved automatically, it is proved
with `mp prove p.inv_init := …` or `mp prove p.inv_step := …`.

## Proof burden

The proof burden of a program is the text a programmer writes beyond the program itself, such as
contracts, invariants, lemmas and proofs. The target is about twice the length of the program.
A larger burden is not an error, but it shows where the library's lemmas, the automation or the
types should improve. Current figures are in [../measurements.md](../measurements.md).

The forms of the tactics and options are listed in the
[surface reference](../reference/surface.md), and what the automation cannot yet do in
[../open-claims.md](../open-claims.md).
