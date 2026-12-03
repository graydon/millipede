# Types and expressions

This part of the reference describes the types of Millipede values and the expressions that
compute them. Expressions are written as Lean terms and parsed by Lean, but inside an `mp def`
Millipede gives them their meaning and accepts only the forms described here.

| form | meaning |
|---|---|
| `x`, `p.f`, `a[i]` | a variable, a field, an element with an obligation |
| `200`, `'a'`, `maxT` | a numeral, a character, a Lean constant of a word type |
| `a[i]?` | a checked element |
| `s.put i v`, `s.take i` | fills or empties a cell of `Slots` |
| `{ x := a }`, `{ p with x := v }`, `S.mk a b`, `⟨a, b⟩` | structure values |
| `E.c a`, `.c a`, `ok a`, `err e` | enum and `Result` values |
| `#v[a, b]`, `Vector.replicate n a`, `Slots.empty n` | array and `Slots` values |
| `&p`, `&mut p` | a shared or exclusive reference |
| `a[lo...<hi]` | a slice |
| `let (x, y) := &mut (a[i], a[j])` | two elements borrowed together |
| `a + b`, `a - b`, `a * b` | arithmetic with an obligation |
| `a +% b`, `a -% b`, `a *% b` | wrapping arithmetic |
| `a +? b`, `a -? b`, `a *? b` | checked arithmetic |
| `a / b`, `a % b`, `a /? b`, `a %? b` | division with an obligation, or checked |
| `&&& \|\|\| ^^^ <<< >>>` | bitwise operations and shifts |
| `== != < <= > >=`, `&&`, `\|\|`, `!` | comparisons and logic, and equality of enums |
| `x.toUInt64`, `x.toUInt8`, `x.toUsize` | widening, narrowing and conversion to a size |
| `KiB e`, `q.val`, `q.to u`, `q.toWrap u`, `q.to? u`, `q.toFloor u`, `q.toCeil u` | quantities |
| `let x := e; k`, `if c then a else b`, `match` | as in a block |
| `f x (&mut y)` | a call |

## Types

Every value has a type, which fixes its layout in memory and whether it may be copied.

The scalar types are `UInt64`, `UInt8` and `Bool`. A `UInt64` is an unsigned 64-bit word, a
`UInt8` is a byte, and a `Bool` is `true` or `false`. A numeric literal is a word, or a byte
where a byte is expected, and it must fit. The type `Unit` has the single value `()`, and a pair
of an `A` and a `B` has the type `A × B`.

A character literal such as `'a'` is the ASCII code of the character, and like a numeral it is a
byte where a byte is expected and a word otherwise. The escapes `'\n'`, `'\r'`, `'\t'`, `'\\'`,
`'\''` and `'\x41'` are accepted, and a character that is not ASCII is rejected with a message
that names it. `Tests/Sugar.lean` tests a byte with characters:

```lean
mp def isDigit (c : UInt8) ensures result = true ↔ 48 ≤ c ∧ c ≤ 57 : Bool :=
  '0' <= c && c <= '9'
```

A Lean constant of type `UInt64` or `UInt8` that takes no parameters is a literal whose value is
the constant, so a size that the specification names can be used in the code. The automatic
proofs unfold it, and the compiler evaluates it to a number.

```lean
def maxT : UInt64 := 64

mp def addMax (n : UInt64) requires n < 100 ensures result = n + maxT : UInt64 := n + maxT
```

`Arr T n` is an array of `n` elements of type `T`. `Slots T n` is an array of `n` cells, each of
which is either empty or holds a value of type `T`. Whether a cell is full is known only to
proofs, because the cells carry no tag at run time.

A value of type `Result ε α` is either `ok a` with `a : α` or `err e` with `e : ε`. `Result` is
linear, so a result must be taken apart with `match`, and an error cannot be ignored.

Structures and enums declared with `deriving Data` are types, as described in
[definitions.md](definitions.md). A quantity `Q u` is a word tagged with the unit `u`.

A value of a linear type must be used exactly once. Such a value cannot be copied out of a place,
a variable that holds one cannot be used after it was moved, and every path through the function
must use it the same number of times. The rules for linear values are given in
[../design/memory.md](../design/memory.md).

## Places

A place is a part of memory that holds a value: a variable `x`, a field `p.f` of a place, or an
element `a[i]` of an array. Reading a place gives its value.

`a[i]` reads the element with the obligation that `i` is in range, which must be proved before
the program can be compiled. A literal index below the length and the counter of an enclosing
loop whose bound is at most the length give obligations that are proved automatically, and the
element costs no test at run time. `a[i]?` tests the index when the program runs and gives a
`Result Unit T`, `ok` with the element or `err ()`:

```lean
mp def getChk (a : Arr UInt64 4) (i : UInt64) : Result Unit UInt64 := a[i]?
```

## Slots

The cells of a `Slots` value are read and written only by forms that carry obligations, since a
cell's state is not known at run time. `s[i]` reads a cell with the obligation that it is full.
`s.put i v` fills a cell with the obligation that it is empty, and `s.take i` empties a full
cell and gives its value. `Slots.empty n` is a value whose cells are all empty. There is no
checked form.

```lean
mp def slotsDemo (s0 : Slots UInt64 2) requires s0.isVacant 0 = true : UInt64 := do
  let mut s := s0
  let _ := s.put 0 7
  let x := s.take 0
  x +% 1
```

## Constructed values

A structure value is written `{ x := a, y := b }`, `S.mk a b` or `⟨a, b⟩`, and a copy of `p`
with one field changed is written `{ p with x := v }`. An enum value is written `E.c a` or
`.c a`, and a `Result` value `ok a` or `err e`. When the type of a `Result` cannot be inferred,
it is given with an ascription such as `(ok 3 : Result UInt64 UInt64)`.

An array value is written `#v[a, b, c]`, or `Vector.replicate n a` for `n` copies of `a`.
`Tests/Reactor.lean` builds a root from such values:

```lean
mp def rInit ensures RInv result : Ring :=
  { pool := Pool8.new, keys := Slots.empty 8, n := 0, seen := 0, sum := 0 }
```

A sealed structure cannot be built outside its own module, and its fields cannot be written
there. A structure is sealed when its Lean constructor is `private`. The library's arena keys are
sealed, so that client code cannot forge one.

A library may also provide constructors of its own. A Lean constant of type `Ctor ps t` is
applied like a function, and the pool arena makes and consumes its keys this way.

## References and borrows

A reference gives access to a place without copying it. `&p` is a shared reference, through
which the place can only be read, and `&mut p` is an exclusive reference, through which it can
also be written. A reference is passed as the argument of a call whose parameter has the matching
mode:

```lean
mp def rStep (r : &mut Ring) requires RInv r ensures RInv r' : Unit := do
  let c := rRead 0
  if c < 256 && underBudget (byte r.seen) then
    r.seen := r.seen + 1
    if r.n < 8 then rPush (&mut r) c
```

A reference may also be bound by `let r := &mut p`, which borrows the place until the end of the
block. While an exclusive borrow is live, the place and every place that overlaps it may be used
only through the reference. While a shared borrow is live, the place may be read but not written.
The same rules hold for the duration of a call that takes a reference argument. Nothing can be
assigned through a shared reference, and a linear value cannot be moved out of one.

## Slices

A slice is a run of consecutive elements of an array. `a[lo...<hi]` is the slice of the elements
from `lo` up to, but not including, `hi`. A slice is only borrowed or passed by reference, as `&a[lo...<hi]` or
`&mut a[lo...<hi]`. An array passed by reference where a slice is expected is the slice of all
its elements, so `&a` for `a : Arr T n` passes `&a[0...<n]`.

```lean
mp def sumToks (a : Arr UInt8 64) (len : UInt64) requires len ≤ 64 : UInt64 := do
  let mut pos := 0
  let mut sum := 0
  for k in 0...<64 do
    if pos ≥ len then break
    let e := tokEnd (&a[0...<len]) pos
    let v := if pos ≤ e && e ≤ len then parseNum (&a[pos...<e]) else 0
    sum := sum +% v
    pos := e +% 1
  sum
```

A slice parameter or a borrowed slice `s` has the length `s.len`. Its elements are `s[i]`, and
the loop `for i in 0...<s.len` runs over them. A slice is not assigned whole. The
slice parameters that receive it are described in [definitions.md](definitions.md).

A contract and its proof read the slice `s[lo...<hi]` of a slice `s` as the view
`sview s lo.toNat (hi - lo).toNat`, whose length is `hi - lo`. Two cases are folded: `s[0...<hi]`
is `sview s 0 hi.toNat` with the length `hi`, and `s[0...<s.len]` is `s` itself. The bytes of a
view are the parent's bytes `(Slots.bytes s hi.toNat).drop lo.toNat` when `lo ≤ hi`, so a
callee's contract about the slice it receives becomes a fact about the caller's slice, and the
lemmas that say so are in `Millipede.Lib.SliceView`.

A shared reference may also be taken to a value that is not a place, such as the value of a call,
and to a slice of such a value. The value is held in a temporary that nothing else can name, for
the duration of the call. `Tests/Sugar.lean` passes a constant text whole and in part:

```lean
mp def tText : Arr UInt8 4 := #v['a', 'b', 'c', 'd']

mp def sumText : UInt64 := sumS (&tText) +% sumS (&tText[1...<3])
```

An exclusive reference `&mut` needs a place, since a change made through it to a temporary would
be lost.

## Two elements at once

`let (x, y) := &mut (a[i], a[j])` borrows two elements of one array or slice until the end of the
block and binds a reference to each, with the obligation that both indices are in range and
differ. The references are used like any `&mut`, and a callee receives each of them as an
ordinary reference parameter. The obligation may come from `requires` or from a test before the
borrow, as in the following function, taken from a test:

```lean
mp def addInto (a0 : Arr UInt64 8) (i j : UInt64) requires i < 8 ∧ j < 8 : Arr UInt64 8 := do
  let mut a := a0
  if i != j then
    let _ := (do
      let (x, y) := &mut (a[i.toUsize], a[j.toUsize])
      x := x +% y
      ())
  a
```

The shared form `let (x, y) := &(a[i], a[j])` is two shared borrows, one inside the other, so it
needs no obligation that the indices differ. Two elements cannot be borrowed as one reference to a
pair, and they cannot be passed to a call without first binding them this way.

## Arithmetic

Each of `+`, `-` and `*` on words and on bytes has three forms, which differ in what happens when
the result does not fit.

The plain forms `a + b`, `a - b` and `a * b` carry the obligation that the mathematical result
fits, which must be proved before the program can be compiled. They compile to the machine's
instruction with no test, and they suit sizes, indices and budgets, where a result that wrapped
would be wrong.

The forms `a +% b`, `a -% b` and `a *% b` wrap around, as in C. They carry no obligation and
compile to the same instruction as the plain forms.

The forms `a +? b`, `a -? b` and `a *? b` test the result when the program runs and give a
`Result Unit T`, which is `ok` with the result exactly when it fits. `Tests/Overflow.lean` has
one function of each kind:

```lean
mp def addW (x y : UInt64) : UInt64 := x +% y
mp def addO (x y : UInt64) : UInt64 := x + y
mp def addC (x y : UInt64) : Result Unit UInt64 := x +? y
```

## Other operations

`a / b` and `a % b` divide words or bytes with the obligation that `b` is not zero. `a /? b` and
`a %? b` test the divisor when the program runs and give a `Result Unit T`, which is `err ()`
exactly when `b` is zero. The bitwise operations are `&&&`, `|||` and `^^^`, and the shifts are `<<<` and `>>>`. A byte cannot
be shifted, so a shift of a byte is written by widening it, shifting and narrowing it again.

The comparisons `==`, `!=`, `<`, `<=`, `>` and `>=` give a `Bool`. Equality is defined on words,
bytes and `Bool`, and on an enum whose constructors have no fields, where `a == b` is true when
both are the same constructor. When one side is a constructor, the comparison is one test of the
other side's tag; otherwise it is a `match` on `a` whose arm for each constructor tests the tag of
`b` once. `a && b` and `a || b` evaluate `b` only when `a` does not decide the
result, so `b` may carry an obligation that holds only when it is evaluated:

```lean
mp def shortInc (i : UInt64) : Bool := i < 100 && i + 1 < 50
```

`x.toUInt64` widens a byte to a word, and `x.toUInt8` narrows a word to its low byte. Neither
applies to a `Bool`.

## Sizes

A `usize` is a size, a length, an index or an offset, held in a 64-bit word. The largest size is
`Word.max`, which is `2^32 - 1` on a 32-bit target and `2^64 - 1` on a 64-bit one, and a proof
knows only that it is one of the two. A numeral is a size where a size is expected, and it must be
below `2^32`. Sizes have the plain `+`, `-` and `*` with the obligation that the result is at most
`Word.max`, `/` and `%` with the obligation that the divisor is not zero, and the comparisons, and
no wrapping, checked, bitwise or shift operators, which are refused with a message that names the
type. `x.toUInt64` turns a size into a word, `x.toUInt8` takes its low byte with the obligation
that it is below 256, and `x.toUsize` turns a word into a size with the obligation that it is at
most `Word.max` and widens a byte. A size and a word never mix, so an index that is a word is
converted with `.toUsize`. A `for` loop's counter is a size unless its lower bound is a word, as in
`for i in (0 : UInt64)...<10`, and a slice's length `s.len` is a size. A function whose
obligations hold only with 64-bit sizes states `requires Word.max = 2^64 - 1`, and when the
automatic attempt fails but would succeed under that assumption, `mp def` says so.
A proof does not know that a size parameter is at most `Word.max`, so a function whose result
grows with a parameter bounds it in its `requires`. `Tests/Usize.lean` has a midpoint whose
obligations follow from its precondition:

```lean
mp def mid (lo hi : usize) requires lo ≤ hi ∧ hi ≤ Word.max : usize := lo + (hi - lo) / 2
```

## Quantities

A quantity of type `Q u` is a word that counts units `u`. `KiB e` makes a quantity from the word
`e`, and `q.val` gives back the count. Neither costs anything at run time, and a bare numeral is
always a word, never a quantity.

The operations `+`, `-` and the comparisons need quantities of the same unit on both sides. `*`
multiplies a quantity by a `UInt64`, and `/` and `%` divide a quantity by a `UInt64`. The bitwise
operations and shifts are not defined on quantities. A mismatch is reported at the operand, with
both units named.

A quantity is converted to another unit of the same dimension. `q.to u` converts to a finer unit
with the obligation that the result fits, `q.toWrap u` does the same and wraps around when the
result does not fit, and `q.to? u` gives a `Result`. `q.toFloor u` and `q.toCeil u` convert to a coarser unit
and round down or up. Converting to a coarser unit with `to` is rejected, because it would round,
and converting to a finer one with `toFloor` or `toCeil` is rejected, because it is exact.
`Tests/Units.lean` adds sizes given in three units:

```lean
mp def sizeO (n : Q page) (hdr : Q KiB) (tail : Q byte) : Q byte :=
  n.to byte + hdr.to byte + tail
```

Units and dimensions are declared as described in [definitions.md](definitions.md).

## Calls

A call `f a b` runs an earlier `mp def` or `mp extern` with the given arguments, and its value is
the callee's result. An argument for a value parameter is any expression of the parameter's type.
An argument for a reference parameter is a reference to a place, `&p` or `&mut p`, and a call
that gives a value where a reference is expected, or a reference where a value is expected, is
rejected. A call to a function with a precondition adds the precondition at the arguments to the
caller's obligations.

A call to a generic function infers the function's variables as described in
[definitions.md](definitions.md), and a variable may be given by name, `f (x := e) a b`.
