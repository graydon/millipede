# Statements

The body of an `mp def` is either an expression or a block of statements introduced by `do`. A
block is written in the notation of Lean's `do` blocks and parsed by Lean, but Millipede gives it
its meaning and accepts only the forms described here.

| form | does |
|---|---|
| `let x := e`, `let x : T := e` | binds `x` for the rest of the block |
| `let mut x := e` | binds a variable that can be assigned |
| `x := e`, `p.f := e`, `a[i] := e` | assigns a variable or a part of one |
| `if c then … else if c then … else …` | runs one branch |
| `match e with \| … => …` | runs the arm of the value's constructor, or of its literal |
| `for i in lo...<hi do …`, `for i in lo...=hi do …` | a bounded loop |
| `break`, `continue` | leaves the loop, or ends the current iteration |
| `return e` | leaves the function |
| `(do …)` | a nested block |
| `e` | a call or other expression |
| `let mut x := s`, `x.advance k`, `x.truncate k`, `x := x[a...<b]` | binds and narrows a cursor over a slice |

## Blocks

A block is a sequence of statements that run in order. The value of the last statement is the
value of the block, and every other statement must have the type `Unit`. A value that is not
needed is bound to `_`, as in `let _ := f (&mut a)`, and a statement whose value would be
discarded is rejected.

```lean
mp def jumps (x : UInt64) : UInt64 := do
  let mut s := 0
  let mut n := 0
  for i in 0...<10 do
    if i % 3 == 0 then continue
    s := s +% i
    if s > x then break
    n := n +% 1
  s *% 100 +% n
```

A statement that follows `break`, `continue` or `return` in the same block can never run, and it
is rejected as unreachable.

## Bindings

`let x := e` evaluates `e` and binds its value to `x` for the rest of the block. The type may be
given, as in `let x : Arr UInt64 3 := #v[40, 91, 123]`. A binding may shadow an earlier variable
of the same name, but not a reference.

`let mut x := e` binds a variable that later statements may assign. Only a variable bound with
`let mut`, or a parameter or borrow of mode `&mut`, can be assigned.

## Assignments

An assignment replaces the value of a variable or of a part of one. `x := e` assigns the
variable `x`, `p.f := e` assigns the field `f` of `p`, and `a[i] := e` assigns an element of an
array or a slice. The index of an assigned element follows the same rules as a read, so
`a[i] := e` assigns with the obligation that `i` is in range. `Tests/Reactor.lean` assigns
fields through an exclusive reference:

```lean
mp def rPush (r : &mut Ring) (c : UInt64) requires RInv r ∧ r.n < 8
    ensures RInv r' : Unit := do
  let k := Pool8.alloc! (&mut r.pool) c
  let i := r.n
  let _ := r.keys.put i k
  r.n := i + 1
  ()
```

An assignment must be a statement of the block that binds its variable, or of a block nested in
it by `if`, `match` or `for`. An assignment inside the value of a `let`, as in
`let _ := if c then (do x := 1) else ()`, is rejected, because its effect would be lost at the
end of that value.

## Conditionals

`if c then s₁ else s₂` runs `s₁` when the condition `c` is true and `s₂` otherwise. The `else`
part may be another `if`, and as a statement it may be left out, in which case nothing runs when
`c` is false. The rest of the block runs after whichever branch ran.

```lean
mp def enter (d : &mut Depth) requires d.cur < 8 ∧ d.max ≤ 8
    ensures d'.cur = d.cur +% 1 ∧ d'.max ≤ 8 : Unit := do
  d.cur := d.cur + 1
  if d.max < d.cur then d.max := d.cur
```

The forms `if let` and `if h : c` are not supported.

## Match

A `match` takes apart a `Result` or a value of a derived enum. It has one arm for each
constructor, and each arm binds the constructor's field, if it has one. A missing or duplicate
arm is rejected. In an enum's `match` the last arm may be `_ => …`, which runs for every
constructor that has no arm of its own, and it is rejected when every constructor has one.

```lean
mp def useR (r : Result UInt64 UInt64) : UInt64 :=
  match r with
  | ok a => a
  | err e => e
```

The arms of an enum's `match` name the constructors as `.add n` or `Cmd.add n`. A `match h : e`
form is not supported. `Tests/Sugar.lean` gives two constructors of `Meth` an arm each and the
other two the arm `_`:

```lean
mp def methCode (m : Meth) ensures result ≤ 2 : UInt64 :=
  match m with
  | .get => 0
  | Meth.head => 1
  | _ => 2
```

A `match` on a word or a byte compares the value with the numerals and characters of each arm in
turn and runs the first arm with an equal one. An arm may list several of them, separated by
`|`, and the last arm must be `_`, which runs when no other arm does. Such a `match` is the chain
`if c == 200 then … else if c == 400 || c == 401 then … else …`, so its obligations and contract
are proved as those of the chain are.

```lean
mp def reason (code : UInt64) ensures result ≤ 3 : UInt64 :=
  match code with
  | 200 => 0
  | 400 | 401 => 1
  | 404 => 2
  | _ => 3
```

## Loops

The only loop is `for i in lo...<hi do body`, which runs the body once for each value of the
counter `i` from `lo` up to, but not including, `hi`, and the form `for i in lo...=hi` includes `hi`. Both bounds are evaluated once, before the first iteration, and when `lo` is greater than
`hi` the body does not run.

```lean
mp def ranges (x : UInt64) : UInt64 := do
  let mut a := 0
  for i in 3...<6 do
    a := a *% 10 +% i
  for i in 1...=2 do
    a := a *% 10 +% i
  for i in 5...<2 do
    a := a +% 1000000
  for i in x...<4 do
    a := a *% 10 +% i
  a
```

The counter is a size unless the lower bound is a word, such as `(0 : UInt64)` or a word variable, which makes the counter a word. A size counter stays below 2^32, the largest size on every target, so a loop that counts higher uses a word counter. The upper bound must be a size expression, so that the number
of iterations has a limit known before the program runs. A size expression is a numeric literal,
a `Nat` constant or variable, the length `s.len` of a slice, or a combination of these by `+`,
`-` and `*`, or by `/` and `%` with a positive literal. These operations have their meaning on
natural numbers, so `-` stops at zero. A bound known only at run time is written `min e N`, where
`N` is a size expression that caps it:

```lean
mp def capped (n : UInt64) : UInt64 := do
  let mut n := n
  let mut c := 0
  for i in 0...<min n 5 do
    n := n +% 1
    c := c +% 1
  c *% 100 +% n
```

An inclusive upper bound must be below 2^64 − 1, since the counter would otherwise wrap around.
A loop over a list or any other collection is not supported.

A loop body may assign variables bound outside the loop, and after the loop each holds the last
value assigned to it. The counter may not have the name of a variable the body assigns. A linear
variable bound outside the loop cannot be used inside it, because the body may run any number of
times. When `if c then break` is the first statement of the body, `c` must not use a linear
variable.

## Cursors

A cursor is a local view of a slice that only narrows. `let mut rest := s` binds a cursor `rest`
over the slice `s`, which is a slice parameter, a slice borrow or another cursor, and
`let mut rest := s[a...<b]` binds one over a part of it, with the obligation `a ≤ b ≤ s.len`.
A cursor is read as a slice, with `rest.len`, `rest[i]` and `&rest`, and `rest[i]` and
`&rest[a...<b]` carry the obligations `i < rest.len` and `a ≤ b ≤ rest.len`. When the slice
under it is mutable, `rest[i] := v` writes through the cursor.

A cursor changes only by narrowing, and each narrowing carries the obligation that the new bounds
lie inside the old ones. `rest.advance k` drops the first `k` elements, `rest.truncate k` keeps
the first `k`, and `rest := rest[a...<b]` keeps the part from `a` up to `b`. `rest.offset` is
the position of the cursor's first element in the slice under it. While a cursor is in scope,
the slice under it is written only through the cursor, so `s[0] := 1` after
`let mut rest := s` is refused. A cursor has no value of its own, so `let mut y := rest` binds a
second cursor with the same bounds, and a cursor is assigned only a part of itself.

The cursor is two hidden size variables `rest.lo` and `rest.hi`, with `rest` the slice
`s[rest.lo...<rest.hi]`, and a narrowing assigns them. A loop that narrows a cursor carries them,
and the automatic attempt adds `rest.lo ≤ rest.hi ∧ rest.hi ≤ s.len` to the invariants it tries
when `s` is a parameter. The following function from `Tests/Cursor.lean` counts the leading
spaces of a slice, and its obligations are proved automatically.

```lean
mp def leadSpaces (s : &[UInt8; N]) : usize := do
  let mut rest := s
  for _ in 0...<N do
    if rest.len == 0 then break
    if rest[0] != ' ' then break
    rest.advance 1
  rest.offset
```

A parameter `(rest : &mut cursor [T; n])` takes a caller's cursor, which the callee reads and
narrows like its own, and the caller passes it as `&mut x` for a cursor `x` bound with `let mut`.
The callee only narrows it, because the parameter requires `rest.lo ≤ rest.hi` and that the
bounds lie in the slice under it, and it ensures that the final bounds lie inside the initial
ones. The slice under a cursor parameter is read-only, and a call `x.f a` for a cursor `x` is
the call `f (&mut x) a`. Such a call narrows the caller's cursor before the expression around it
is evaluated, so it may be an operand, as in `if !rest.skip ' ' then return 0`. The right operand
of `&&` or `||` is evaluated only sometimes, so a call there is refused in a condition or in the
value of a `let`. A function with a cursor parameter
always has a contract, which states these bounds, and a caller's automatic attempt at its
obligations uses them at each call. A function that only reads a cursor takes it as a slice
parameter `&[T; n]`, to which the caller passes `&x`.

A function declared with the result type `view s` returns a view of its slice or cursor parameter
`s`, which it writes as a cursor over the slice under `s` in tail or `return` position. The
contract ensures that the view lies inside `s`. The caller binds the result with `let x := f …`,
or `let mut x := f …` when it narrows it, and `x` is then a cursor over the slice of the argument
it passed for `s`, which is a cursor or a slice variable.

In `requires` and `ensures`, `rest.toList` is the list of the elements of a byte cursor or byte
slice, `rest'.toList` the elements of a cursor parameter at the return, and `result.toList` the
elements of a returned view. `rest.len` and `result.len` are their lengths as sizes. The
following functions from `Tests/CursorParam.lean` are the parsers that split a request line, and
their contracts are proved there.

```lean
mp def takeUntil (rest : &mut cursor [UInt8; N]) (c : UInt8)
    ensures result.toList = rest.toList.takeWhile (· ≠ c) ∧
      rest'.toList = rest.toList.drop result.len.toNat : view rest := do
  let mut m := rest
  let mut k : usize := 0
  for _ in 0...<N do
    if k >= rest.len then break
    if rest[k] == c then break
    k := k + 1
  m.truncate k
  rest.advance k
  m

mp def skip (rest : &mut cursor [UInt8; N]) (c : UInt8)
    ensures result = (rest.toList.head? == some c) ∧
      rest'.toList = (if result then rest.toList.drop 1 else rest.toList) : Bool := do
  if rest.len == 0 then return false
  if rest[0] != c then return false
  rest.advance 1
  true
```

## Break and continue

`break` leaves the innermost loop, and execution continues after it. `continue` ends the current
iteration, and the loop goes on with the next value of the counter. Either one outside a loop is
rejected. The function `jumps` above uses both.

## Return

`return e` leaves the function at once with the value `e`. Inside a loop it also leaves every
enclosing loop.

```lean
mp def kindOf (c : UInt64) ensures result ≤ 3 : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 91, 123]
  for i in 0...<3 do
    if openers[i] == c then return i
  return 3
```

The value returned from inside a loop is held in a variable until the loops end, so a function
that returns from inside a loop must have a result type that is not linear and that has a
default value. `return` inside a nested `(do …)` block is not supported.

## Nested blocks

`(do …)` is a block used as an expression, for instance as a branch of an `if` expression. It
follows the rules of a block, except that it cannot contain `return`.

## Forms that are not supported

Some forms of Lean's `do` notation are not part of Millipede, and each is rejected with a message
at its position. They are `while` and `repeat`, `try`, `catch` and `finally`, the arrow `←`,
`unless`, `if let`, `if h : c`, `match h : e`, `for` over anything but a range, and `return` in a
nested block. The message for `unless` suggests `if !c then …`, and the one for `while` suggests
a bounded loop left with `if c then break`.
