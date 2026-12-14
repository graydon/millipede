# The Millipede reference manual

This manual describes the Millipede language as the elaborator in `Millipede/Meta/` accepts it
today. It is written for a programmer who knows Lean and wants to use Millipede, and it is meant to
be read through once and then consulted. Its examples are taken or trimmed from the modules in
`Millipede/Examples/`, `Millipede/Lib/` and `Millipede/Tests/`.

## Overview

Millipede is a small imperative language embedded in Lean 4. A function is written with the
command `mp def` in the notation of Lean's `do` blocks, and the command checks it, builds a term
of Millipede's core language for the compiler, and defines an ordinary Lean function with the
same meaning, called its normal form, which proofs about the program are about. A theorem checked
by Lean's kernel says that the two agree. A function may state a contract, which is a precondition
that its callers establish and a postcondition that it guarantees to them.

The following function returns the position of the character code `c` in a table of three opening
brackets, or 3 when `c` is not one of them:

```lean
mp def kindOf (c : UInt64) ensures result ≤ 3 : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 91, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3
```

A program is a set of Lean modules, each compiled on its own to a relocatable object, and the
objects are linked into one executable. The program is a reactor, which holds one persistent value
called the root, builds it once with a function `init`, and then calls a function `step` on it
again and again. Apart from that repetition every loop is bounded and no function calls itself, so
every call of `step` ends. When every C function the program calls declares its cost and stack,
the time and stack of a step have bounds computed before the program runs.

The language has no heap, no recursion, no stored references, no closures, no global variables, no
exceptions and no floating point, and a program is sequential. It reaches the outside world only by
calling externs, which are Linux system calls and C functions.

Millipede is an experiment that tests three hypotheses: that a highly restricted language can rule
out classes of bugs statically while still expressing useful programs, that a verified compiler can
ensure a program is compiled as written down to the bytes of the executable, and that embedding the
language in a proof assistant makes proofs of programs practical. Its theorems say only that the
compiled code behaves as the source does under trusted models of the machine and the system, so it
makes no claim that its programs withstand attackers in general.

## Modules and declarations

### Millipede modules

A Lean module that defines Millipede functions is a Millipede module. It is a file in Lean's
module system, so it starts with `module` and imports with `public import`, and it imports
`Millipede.Meta`. Every `mp` command that declares something is refused in a file that is not a
module and in one that imports a module with `import all`, because such a file would see the
bodies of the functions it imports. The commands are also refused while a syntax extension from
outside Lean and `Millipede.Meta` is in force, such as a macro or a notation that the file or one
of its imports declares, because it could change what the command declares. The examples set
`set_option experimental.vcgen true`, which the automation that proves contracts uses.

The command `mp unit` at the end of a module compiles the module's own functions to one object
against the declarations of the functions they import, and publishes the result. A function that
another module calls, or that a program links, must come from a module that ends with `mp unit`.

### Declarations

A declaration describes one function to its callers. It holds the function's symbol, its
parameter and result types, the calling convention those types give, its contract, its bounds on
cost, stack and events, its effect set and its labels. The compile of an importing module and
every proof about it read the declarations of the functions it calls and nothing else of them. A
function of the same module is called and proved exactly as an imported one, so the parts of one
module compose by the same rule as the modules of a program.

The calling convention is computed from the types alone, so an edit of a body never changes how
the function is called. Lean's module system keeps a function's core term, its normal form and
every proof private, and makes its declaration and the statements of its theorems public. Lake
rebuilds an importer only when that public part changes, so an edit of a body that keeps the
function's contract and bounds rebuilds only its own module. An inferred cost is rounded up to a
power of two, so most edits of a body leave it as it was.

## Types

Every value has a type, which fixes how the value is laid out in memory and whether it may be
copied.

### Scalars and sizes

The scalar types are `UInt64`, `UInt8`, `Bool` and `usize`. A `UInt64` is an unsigned word of 64
bits, a `UInt8` a byte and a `Bool` either `true` or `false`. A `usize` is a size, a length or an
index, which is held in a machine word but is a different type from `UInt64`, so a size and a word
never mix in one operation. In Lean, `usize` is another name for `Nat`, so a proof reads a size as
a natural number, `omega` reads a comparison of sizes, and a goal shows `Nat` where the source says
`usize`. The type `Unit` has the single value `()`.

A numeral takes the type its context expects, and a numeral with no expected type is a `UInt64`,
or a `usize` in the bounds of a loop. A numeral must fit its type, and a size numeral must be below
`2^32`. A character literal such as `'a'` or `'\n'` stands for its ASCII code, as a numeral does.
A Lean constant of type `UInt64`, `UInt8`, `Bool` or `Nat` that takes no parameters may be used as
its value, so a program and its specification can share one definition, and a `Nat` constant is a
size unless its context expects another scalar.

### Arithmetic

A partial operation is one that is not defined for every input. Its plain form performs no test
and carries an obligation, a statement that the operation is defined at that point, which must be
proved before the program is built. The plain operators on words and bytes carry these
obligations:

- `a + b` and `a * b`, that the result fits in the type;
- `a - b`, that `b ≤ a`;
- `a / b` and `a % b`, that `b` is not zero;
- `a <<< b` and `a >>> b` on words, that `b` is below 64.

The wrapping operators `+%`, `-%` and `*%` compute modulo the width of the type and are defined
everywhere. The checked operators `+?`, `-?` and `*?` test at run time whether the result fits and
give a `Result Unit α`, which is `ok r` or `err ()`:

```lean
mp def chk (a : UInt64) (b : UInt64) : UInt64 := do
  match a +? b with
  | ok s => return s
  | err _ => return 0
```

The bitwise operators `&&&`, `|||`, `^^^` and `~~~` apply to words and bytes. A byte is not
shifted, so a program widens it with `toUInt64` first. The comparisons `==`, `!=`, `≠`, `<`, `≤`,
`>` and `≥` take two operands of one scalar type, and a `Bool` is compared only for equality.
The operators `&&` and `||` evaluate their right operand only when the left one does not decide
the result, and `!` negates a `Bool`.

A size has only the arithmetic whose result does not depend on the width of a word. Its `+`, `-`
and `*` carry the obligation that the result is at most `sizeMax`, which is `2^32 - 1` on every
target, and its `/` and `%` that the divisor is not zero, and the wrapping and bitwise operators
are refused on it.

A conversion is written as a field of the value it converts. `x.toUsize` converts a word, with the
obligation that it is at most `sizeMax`, or a byte to a size. `x.toUInt64` converts a size or a
byte to a word, and `x.toUInt8` converts a size or a word to a byte, with the obligation that it is
below 256. An index is a size, so a program that indexes with a word writes `a[k.toUsize]`.

### Arrays, pairs and results

`Arr T n` is an array of `n` elements of type `T`, where `n` is known before the program runs. An
array is written `#v[40, 91, 123]`, with at least one element. Its element `a[i]` takes an index of
type `usize` and carries the obligation that `i < n`, and `a[i] := v` writes one element with the
same obligation. An array of at least 256 elements also takes an index of type `UInt8`, whose
obligation the automation proves from the byte's type.

A pair of an `A` and a `B` has the type `A × B` and is built with `(a, b)`. The language has no
form that reads the components of a pair.

`Result ε α` is either `ok a` or `err e`. It is linear, which means that each of its values must be
used exactly once, so an error cannot be ignored, and it is taken apart with `match`.

### Structures and enums

A Lean structure or inductive type becomes usable in Millipede when it is declared with
`deriving Data`, which fixes its layout in memory in the module that declares it. A structure
keeps its fields in declaration order, laid out as a C compiler lays out a structure. An enum is a
Lean `inductive` with at least two constructors, and it is laid out as a tag followed by the
payload of its constructor. A constructor of several fields has the structure of those fields as
its payload.

```lean
structure Depth where
  cur : UInt64
  max : UInt64
  deriving DecidableEq, Data

inductive Shape where
  | dot
  | rect (w h : UInt64)
  deriving Data
```

A structure is built with `⟨x, y⟩` where its type is known from the context, and an enum value
with a constructor such as `.rect n n`. A field is read with `p.f`. A structure that extends
another with `extends` holds its parent as its first field, and a field of the parent is read by
its own name, so `q.x` reads `q.toPoint.x`. Equality `==` does not apply to structures or enums,
which a body tells apart with `match`.

A type may not contain itself, so the nodes of a list or a tree are kept in an array and linked by
indices. The library in `Millipede/Lib/` has two such arenas over arrays of eight words, the pool
`Pool8`, which hands out keys and takes them back, and the bump arena `Bump8`, which hands out cells
in order until it is reset, as well as the containers of a later section.

### Linear types

A type is linear when each of its values must be used exactly once on every path through a
function. `Result` is linear, a type declared with `deriving Linear, Data` is linear, and so is a
structure, enum, array or pair that holds a linear value. A type is declared linear in its own
module, and `Linear` is written before `Data`, since the reverse order is refused.

The elaborator checks the following rules and refuses a breach with a message that names the
variable:

- Reading, passing, returning or matching on a linear variable moves it, and a later use is
  refused with "`d` is used after it was moved".
- A linear value that is never used is refused with a message that ends "is never used".
- The branches of an `if` and the arms of a `match` move the same linear variables.
- A loop does not move a linear variable bound outside it.
- A linear value is never moved out of a part of a variable or a reference, and a part that holds
  one is never overwritten.

Reading a field of a linear structure takes the structure apart. The statement `let ⟨a, b⟩ := x`
reads every field of `x` at once, binding each field written as a name and dropping each one
written `_`, which must not be linear, and after it `x` is used up. A linear value with no fields
that matter is used up this way, as `spend` does with a token:

```lean
structure Token where
  serial : UInt64
  deriving Linear, Data

mp def spend (t : Token) : UInt64 := do
  let ⟨serial⟩ := t
  serial
```

The statement `let old := replace p e` moves the value out of the place `p`, which is a variable or
a part of one such as `r.tok`, and writes `e` there in the same statement, so a linear value kept
in a field of the root or behind a reference is taken out while the field keeps a value. The
indices of `p` are variables or numerals. The reactor of `Examples/Tokens.lean` spends one token
at each step this way, where `r` is a reference through which `tokStep` writes the root:

```lean
mp def tokStep (r : &mut TokRoot) : Unit := do
  let old := replace r.tok ⟨r.next⟩
  r.next := r.next +% 1
  r.spent := r.spent +% spend old
```

### Type indices

A parameter of a structure that no field's type names is a type index. An index distinguishes
types without changing their layout, and the elaborator erases it before the core term. Two types
are equal when their indices reduce to the same term, and an index must be known before the
program runs, so a function generic over an index is refused. An index is how a type carries a
state, as the following functions of `Tests/MetaIndices.lean` open and close a door:

```lean
inductive DoorState where
  | opened
  | closed

structure Door (state : DoorState) where
  handle : UInt64
  deriving Linear, Data

mp def openDoor (h : UInt64) : Door .opened := ⟨h⟩

mp def closeDoor (d : Door .opened) : Door .closed := do
  let ⟨h⟩ := d
  ⟨h⟩
```

Passing an open door where a closed one is expected is refused with the message "this expression
has type Door DoorState.opened, but Door DoorState.closed is expected". The declaration of each
function holds the indices of its parameter types, so an importer's calls are checked against them
too.

### Units of measure

A quantity `Q u` is a word tagged with a unit `u`, which is a type index, so the tag costs nothing
at run time. A program declares its dimensions as a Lean type and each unit as an `abbrev` of type
`Measure D`, which gives a dimension and the number of base units in one of the unit:

```lean
inductive Dim where
  | time
  | bytes

abbrev ns : Measure Dim := ⟨.time, 1⟩
abbrev us : Measure Dim := ⟨.time, 1000⟩

mp def usToNs (t : Q us) requires t.val.toNat ≤ 18446744073709551 : Q ns := Q.conv t
```

The operators `+`, `-` and `%`, their wrapping forms and the comparisons take two quantities of one
unit. A quantity is multiplied or divided by a plain `UInt64`, and two quantities of one unit
divide into a plain number. Two quantities of different units are neither added nor compared, and
no two quantities are multiplied, because Millipede has no algebra of dimensions. A plain number is
given a unit with `⟨n⟩`, and a quantity's word is read as `t.val`.

`Q.conv t` converts `t` to the unit its context expects, which must have the same dimension. From a
coarse unit to a fine one it multiplies by the exact factor between them, with the obligation that
the product fits, and from a fine unit to a coarse one it divides, which rounds down. A conversion
between dimensions is refused, and so is one between scales that do not divide each other, such as
units of 1024 and of 1000 bytes.

### Ghost data and refinement types

A field of a `deriving Data` structure whose type is a proposition is ghost data. It takes no space
and no code is compiled for it, and a body never reads or writes it. It states an invariant of the
structure's other fields:

```lean
structure Buf where
  data : Arr UInt64 16
  len : usize
  cap : usize
  capOk : cap ≤ 16
  lenOk : len ≤ cap
  deriving Data
```

Building a value of such a structure carries the obligation that its propositions hold, and so
does assigning a field that a proposition mentions, while assigning any other field keeps the
proofs as they were. Where a value is read, its propositions are facts that the automation uses,
so in the following function the obligation `i < 16` of the index follows from the precondition and
the invariant of `Buf`:

```lean
mp def peek (b : &Buf) (i : usize) requires i < b.len : UInt64 := b.data[i]
```

A ghost field's proposition is decidable, because a write that rebuilds the structure tests it, so
a proposition named by a `def` has its own `Decidable` instance.

A refinement type is an `abbrev` of a Lean subtype of a Millipede type, such as
`abbrev NonZero := {d : UInt64 // d ≠ 0}`. It is laid out as its value, which a body reads as
`d.val`, and its proposition is an obligation where it is built and a fact where it is used. A
refined parameter thus adds its proposition to the function's precondition, and the following
division needs no further proof:

```lean
mp def divBy (x : UInt64) (d : NonZero) : UInt64 := x / d.val

mp def nonZero (x : UInt64) : Result Unit NonZero := if x == 0 then .err () else .ok ⟨x⟩
```

### Byte-order fields

A byte-order field holds a number in a fixed byte order, as a wire format or an on-disk structure
stores it. `Millipede/Lib/Bytes.lean` defines `BE2`, `BE4` and `BE8`, big-endian numbers of two,
four and eight bytes, and `LE2`, `LE4` and `LE8`, their little-endian forms. Each is a structure
of one field `bytes : Arr UInt8 w` whose order is a type index, so a field costs only its bytes, and
a field of one order passed where the other or a word is expected is a type error.

`BE2.get x` reads the number a field holds and ensures `result = decodeBE x.bytes.toList`, with the
bound `result < 2^16`, and `BE2.of v` makes the field that holds `v`, with the obligation that `v`
fits in two bytes. The other widths and orders have the same pair. A contract therefore speaks of
numbers and lists of bytes, never of shifts or masks. A field is written whole, as
`h.totalLen := BE2.of v`, and each function is `inline`, so a use costs a few shifts and no call.

### Bitfields and flag sets

The command `mp bitfield T : C where f : w …` declares a structure `T` of one word or byte `bits` of
type `C`, `UInt8` or `UInt64`, whose fields of `w` bits each are listed from the most significant
bit down and cover the whole word, so reserved bits are a named field. The word of flags and
fragment offset of an IPv4 header is declared so in `Examples/Ipv4.lean`:

```lean
mp bitfield Frag : UInt64 where
  unused : 48
  reserved : 1
  dontFrag : 1
  moreFrags : 1
  offset : 13
```

For each field `f` the command makes the model `T.f : T → Nat`, the inline getter `T.getF`, which
ensures `result = x.f`, and the inline setter `T.setF`, which requires that the value fits in `w`
bits and ensures that `f` reads back the value and every other field reads as before, so a
caller's proof never reasons about bits. Fields that do not cover the word are refused.

The command `mp flags S : E` declares `S`, a set of the constructors of the enum `E`, which has at
most 64 constructors without fields and derives `DecidableEq` and `Data`. Each constructor is the
bit of its position, and `S.single`, `S.insert`, `S.erase`, `S.contains`, `S.union` and `S.inter`
are inline functions whose contracts speak of the model `Flags.model s e : Bool`. The empty set is
the literal `⟨0⟩`. The following function of `Tests/MetaLayout.lean` grants a permission:

```lean
inductive Perm where
  | read
  | write
  | exec
  deriving DecidableEq, Data

mp flags Perms : Perm

mp def grantRead (s : Perms) ensures Flags.model result Perm.read = true ∧
    Flags.model result Perm.write = Flags.model s Perm.write : Perms :=
  Perms.insert s Perm.read
```

### Tables

The command `mp table t : Arr T N := spec` declares a table of 1 to 65536 entries of type `UInt8`
or `UInt64`, which Lean's kernel computes when the module is elaborated, so the specification's
iteration is structural, as with `Nat.repeat`. It defines the Lean constant `t` with the value
`spec`, the theorem `t.get : t[i] = f i` when `spec` is `Arr.ofFn f`, and the function `t.make ()`,
which builds the table from literals and ensures `result = t`. A program has no read-only data, so
it makes the table once and lends it to a function that requires it to be the table. The proof of
the CRC-32 of `Examples/Udp.lean` cites `crcTab.get`, so it reasons about the specification and
never about the entries:

```lean
mp table crcTab : Arr UInt64 256 := Arr.ofFn crcStep

mp def crc32 (tab : &(Arr UInt64 256)) (s : &[UInt8]) (init : UInt64)
    requires tab = crcTab ∧ s.len ≤ 65536
    ensures result = (crcFold init.toUInt64 s.toList).toNat : UInt64 := do
  let mut c := init
  for i in 0...<min s.len 65536 do
    let low := (c &&& 255).toUInt8
    c := tab[low ^^^ s[i]] ^^^ (c >>> 8)
  c
```

## Functions and bodies

### Definitions

A function is defined by the following command, in which every clause in brackets is optional:

```
mp def [inline] [atomic] f (x : T) … [effects [c, …]] [events [c ≤ n, …]]
    [requires P] [ensures Q] [cost N] : R := body
```

Each parameter is written `(x : T)` with its type. A parameter of type `&mut T` is an exclusive
reference, through which the function reads and writes a value of its caller, and one of type `&T`
is a shared reference, through which it only reads. The clause `effects` declares the classes of
externs the function may reach and `events` its event budgets. `requires` and `ensures` are the
function's contract, and `cost` a declared bound on the instructions of one call. The marks
`inline` and `atomic` and each clause are described in the sections below. The command refuses a
tactic block anywhere in it, so a type, a contract or a cost is written as a term.

A function may call only functions defined before it, by `mp def` or `mp extern`, in its own
module or in one it imports. A call of a function that is not yet defined is refused with "`fact`
is not a Millipede function; only functions defined with `mp def` or `mp extern` before this one
are called", so no function calls itself, directly or through another.

### Bodies

A body is an expression, an expression after term-level `let`s, or a `do` block of statements. The
statements of a block run in order, and the value of the last one is the value of the block. Every
other statement has the type `Unit`, and a value that is not needed is bound with `let _ := e`.

A block may contain the following statements:

- `let x := e` and `let x : T := e` bind `x` for the rest of the block.
- `let mut x := e` binds a variable that may be assigned.
- `x := e` assigns a variable, and `p.f := e` and `a[i] := e` assign a part of one, whose root
  variable was bound by `let mut` or is an `&mut` parameter.
- `let ⟨a, b⟩ := s` takes a structure apart into its fields, and `let x := replace p e` takes a
  value out of a place and writes `e` in its stead.
- `if c then … else if c then … else …` runs one branch, and needs an `else` when the block's value
  is not `Unit`.
- `match` runs the arm whose pattern one value matches.
- `for` is a loop, `break` leaves the innermost loop and `continue` ends its current iteration.
- `return e` leaves the function with the value `e`, and `return` alone leaves a function whose
  result is `Unit`.
- A call of a function whose result is `Unit` is a statement of its own.

An expression `if c then a else b` gives a value, and `min e N` is the smaller of a run-time value
and a number known before the program runs. Statements that follow `break`, `continue` or `return`
in the same block can never run, and they are refused.

A variable is assigned only by statements of the block that binds it or of blocks nested in it by
`if`, `match` and `for`, and a loop body that assigns a variable bound outside the loop leaves it
holding the last value assigned. The following function, whose loop runs at most five times, shows
this:

```lean
mp def capped (n : UInt64) : UInt64 := do
  let mut n := n
  let mut c := 0
  for i in 0...<min n 5 do
    n := n +% 1
    c := c +% 1
  c *% 100 +% n
```

### Matching

A `match` on an enum or a `Result` has one arm for each constructor, or a last arm `_` for the
constructors left, and a pattern binds each field of its constructor by name or `_`. A `match` on a
scalar compares it with numerals and characters, several of which may share one arm, and it
must end with an arm `_`:

```lean
mp def area (s : &Shape) : UInt64 := do
  match s with
  | .dot => return 0
  | .rect w h => return w *% h

mp def sw (c : UInt64) : UInt64 := do
  match c with
  | 'a' | 'b' => return 1
  | 200 => return 2
  | _ => return 3
```

A `match` takes apart one value, and a pattern of several values or `match h : e` is refused.

### Loops over ranges

The loop `for i in lo...<hi do body` runs the body once for each value of the counter `i` from `lo`
up to, but not including, `hi`, and `for i in lo...=hi do body` includes `hi`. Both bounds are
evaluated once, before the first iteration, and when `lo` is not below the upper bound the body does
not run. The counter is a new variable that the body may not assign, and it may be written `_`.

Every loop has a limit on its iterations known before the program runs, so the upper bound is a
`Nat` term that reduces to a number before the program runs, such as a numeral or a `Nat` constant,
a size parameter of a generic function, or `min e N`, where `e` is known only at run time and `N`
caps it. A loop up to a size parameter is written with `...<`. A bound known only at run time is
refused with "the upper bound of a loop must be known before the program runs; a bound known only
at run time is written `min e N`".

The counter has the type of the lower bound. When the lower bound is a numeral the counter is a
size, unless the upper bound is `min e N`, in which case it has the type of `e`. A loop over a word
therefore starts at `(0 : UInt64)`, as `kindOf` does.

### Loops over the elements of an array

A loop may also run over the elements of an array. In `for x in &mut a do body`, the name `x`
stands for the element `a[i]` at each index `i` of the array, so reading `x` reads that element and
assigning `x` writes it. The loops `for x in a` and `for x in &a` read the elements and refuse a
write through `x`. The array is any array place, such as a variable, a reference parameter or a
field of one. The following functions of `Tests/MetaPlaceA.lean` and `Tests/MetaPlace.lean` loop
over an array parameter and over the array field of a record `Pool`:

```lean
structure Pool where
  cells : Arr UInt64 8
  count : UInt64
  deriving Data

mp def bumpAll (a : &mut (Arr UInt64 8)) : Unit := do
  for x in &mut a do
    x := x +% 1

mp def total (p : &Pool) : UInt64 := do
  let mut s : UInt64 := 0
  for x in &p.cells do
    s := s +% x
  return s
```

The loop is a loop over the range of the array's indices, so it is bounded by the array's length,
and `x` is read again at each use, so the body sees its own writes through `x` and may name `a` as
well. Each index in the place of `a` is a numeral or a variable that cannot be assigned, so `x`
names one element throughout an iteration. The body may not bind the name of the array's root
variable again, and `x` is not in scope after the loop.

### Loop invariants

A loop may state its invariant in a clause before `do`, as in `for i in lo...<hi invariant pref
suff => P do body`. The names `pref` and `suff` are the lists of counter values done and left, and
either may be `_`. The proposition `P` holds before the first iteration, with `pref` empty, before
each later one, and after the last, with `pref` the whole range. The clause is read only by proofs,
and the program compiled is the same without it.

In `P` a variable that the loop assigns is named twice, as in a contract: `s` is its value before
the loop and `s'` its value at that point of the loop. A parameter passed as `&mut p` that the
loop writes is `p` and `p'` in the same way, and a writer `w` has `w.written` and `w'.written`.
When the body may leave the function by `return`, `result` is `none` until it does and `some r`
once it returns `r`, and the invariant that proofs see has a first conjunct added, that `result` is
`none` while values are left, so in the proof of `alloc` under "Proving" `hinv.2` is the clause
as written. Parameters and the variables bound before the loop are in scope with their
own names, and no binder of the body shadows them. `alloc` of `Lib/Pool.lean` finds the first
empty cell:

```lean
  for i in 0...<8 invariant pref _ =>
      (result = none → p' = p ∧ ∀ j < pref.length, p.Owns j) ∧
      ∀ r, result = some r → ∃ k, r = ok k ∧ AllocOk p v k p' do
    if !p.full[i] then
      p.full[i] := true
      p.cells[i] := v
      return ok i
  return err ()
```

A loop that stops early, by `break`, by `return` or at the test of a bound `min e N`, must give
`P` with `pref` the whole range, because the code after the loop reads `P` there alone. The
invariant of a loop up to `min e N` therefore speaks of `min pref.length e` rather than
`pref.length`, as `removeAt` of `Lib/Vec.lean` does. A function without a normal form does not
read the clause, and its proof gives `vcgen` the invariant as a term.

### Forms that are refused

Some forms of Lean's `do` notation are not part of Millipede, and each is refused with a message at
its position. They are `while` and `repeat`, `try`, `←`, `unless`, `let … | …`, `if let`,
`if h : c`, a nested `do` block, a `for` over anything but a range or the elements of an array or
a slice, `for h : x in`, and the clause `decreasing` of a loop, which "a Millipede loop takes no
`decreasing` clause, because its bound ends it" refuses. The message for a loop without a bound is
"a `while` or `repeat` loop is not part of Millipede, because every loop has a bound known before
the program runs; write `for i in lo...<hi`".

### Inline functions

A function marked `inline` publishes its body in its declaration, and the compile of a caller may
substitute that body at a call:

```lean
mp def inline isDigit (c : UInt64) : Bool :=
  48 ≤ c && c ≤ 57
```

Because the body is public, an edit of an inline function's body rebuilds every module that
imports it. A substitute passes a slice argument through to the caller's array, so the substituted
body writes the caller's elements in place. The inliner substitutes once, so a call inside a
substituted body stays a call, and it never substitutes a function that has any of the following:

- a `return` that is not at the end of its body;
- a shared slice parameter, because a call reads a copy of the elements;
- a slice parameter after a reference or slice parameter, because the substitute would write the
  parameters back in another order;
- a reference to a linear value.

`mp def inline` warns at the definition of such a function, as in "`early` is marked `inline`, but
the inliner never substitutes a call of it, because it returns from somewhere other than the end of
its body, so every call of it stays a call". The command `#mp_inlined` shows, for each function of
the current module, the functions it calls before and after inlining.

## References and borrowing

### References

A reference gives access to a place without moving the value out of it. A place is a variable or a
part of one, named by a path such as `p.f` or `a[i]`. A shared reference allows reading its place
and an exclusive reference allows reading and writing it. A parameter is declared as a reference by
the type `&T` or `&mut T`, and a call passes `&p` or `&mut p` for it. Inside the function the
parameter's name stands for the place itself, so the following function swaps the values of two
places:

```lean
mp def swap (a : &mut UInt64) (b : &mut UInt64) : Unit := do
  let t := a
  a := b
  b := t
  ()
```

A reference cannot be stored in a structure, an array or an enum, and a function cannot return
one, unless the function is an accessor, which names a place of its parameter and is expanded where
it is used. A reference therefore never outlives the call that passes it, and the language needs no
lifetimes. The compiled code passes a pointer to the place, and the normal form gives the final
value of each `&mut` parameter as an extra result, so `swap 1 2 = some ((), 2, 1)`.

A parameter passed by value is at most one machine word wide. The compile of a module refuses a
wider one with "a value of 16 bytes is wider than one word and cannot be passed by value; pass it by
reference instead". A result may be wider, and a result wider than two words is returned through
memory that the caller provides, as the C convention does.

### Borrowing

To borrow a place is to create a reference to it, and the borrow lasts while its reference can still
be used. Two places overlap when one contains the other, as `p` contains `p.f`. While a borrow of a
place is live, a checker restricts the use of every place that overlaps it:

- while an exclusive borrow is live, an overlapping place is used only through the reference;
- while a shared borrow is live, overlapping places may be read but not written;
- one call is not passed the same exclusive reference twice.

Two fields of a structure do not overlap, so they can be borrowed at once, as
`swap (&mut p.cur) (&mut p.max)` does. Two elements of one array whose indices are different
numerals do not overlap, and any other two elements are treated as overlapping, because their
indices may be equal.

The borrow checker runs on the core term when `mp unit` compiles the module. Its refusals name the
function and give a variable as a number counted back from the most recently bound one, as in
"variable 1 is written while it is borrowed exclusively".

A reference bound with `let r := &mut p` or `let r := &p` names the place `p`, as an accessor does,
and no variable is bound: `r` stands for `p` wherever it is used, so `swap (&mut r) (&mut y)` borrows
`p`, `r := v` writes `p`, and the borrow checker sees the uses of `p`. A reference bound with `&p`
is not written through. An index of `p` is a numeral or a variable bound by `let`, and `r` does
not outlive its block, since it cannot be returned or stored.

### Slices

A slice is a reference to a run of consecutive elements of an array, whose length may be known only
at run time. The type `&[T]` is a shared slice of elements of type `T` and `&mut [T]` an exclusive
one. The slice `&a[lo...<hi]` holds the elements of `a` from `lo` up to but not including `hi`,
with the obligation `lo ≤ hi ≤ n` for the length `n` of `a`, where `a` is an array variable, a
reference to an array or a slice. The exclusive slice `&mut a[lo...<hi]` is cut only from a mutable
array or an exclusive slice. The length of a slice `s` is `s.len`, its elements are `s[i]`, with the
obligation `i < s.len`, and an exclusive slice's elements are assigned with `s[i] := v`. The
following functions of `Tests/MetaSlice.lean` read a slice parameter, pass a slice of an array, and
write an exclusive slice:

```lean
mp def first (s : &[UInt64]) requires 0 < s.len : UInt64 := s[0]

mp def middle (a : Arr UInt64 4) : UInt64 := first (&a[1...<3])

mp def setFirst (s : &mut [UInt64]) (v : UInt64) requires 0 < s.len : Unit := do
  s[0] := v

mp def setMiddle (a : &mut Arr UInt64 4) : Unit := setFirst (&mut a[2...<4]) 7
```

A call passes a slice as a pointer and a length. An array lent with `&a` or `&mut a`, or a slice,
passed where a slice of the same kind or a shared one is expected is the slice of all of it. A
shared slice may be bound with `let s := &a[lo...<hi]`, while an exclusive slice is only passed to
a call, and the elaborator refuses `let` of one with "an exclusive slice is passed to a call and not
bound by `let`". A slice cannot be assigned, stored or returned, and a function whose result is a
slice is refused with "a slice is not returned, because it would outlive the array it views". While
a slice of an array is live, a write of the array is refused by the borrow checker when the module
is compiled, as for any other reference.

A slice of an array that is a field of a structure, such as `&mut p.data[0...<2]`, is refused with
"a typed term slices only an array variable or a reference's array", so a function that needs one
takes the array as a parameter of its own.

A loop over the elements of a slice, `for x in s` or `for x in &mut s` of an exclusive slice `s`, is
written as a loop over an array's elements, and its bound is the slice's length at run time.

In the normal form a slice is a `Slice T`, the list `s.toList` of at most `sizeMax` elements, and
`s.len` is its length. An exclusive slice parameter `s` is an `Arr T s.len` in the body, so its final
value has the length that the caller lent, and the caller writes it back into the elements it
lent.

### Cursors

A cursor is a slice that a parser consumes from the front and the back, and it only narrows. The
statement `let mut c := s.cursor` makes a cursor over an array or slice place `s`, and a function
takes a cursor as a parameter `(c : &mut Cursor T)`, which a caller passes as `&mut c`. The window
of `c` is the part of `s` it has not consumed, and the following forms read and narrow it:

- `c.len` is the number of elements in the window;
- `c[i]` is the element `i` of the window, with the obligation `i < c.len`, and `c.peek` is `c[0]`;
- `c.rest` is the slice of the window;
- `c.advance n` consumes `n` elements from the front, and `c.dropBack n` drops `n` from the back,
  each with the obligation `n ≤ c.len`;
- `let x := c.take n` binds the slice of the first `n` elements and consumes them.

The following functions of `Examples/CursorA.lean` skip spaces and read a decimal digit, and
`Examples/CursorB.lean` uses them to read a number of two digits. It sees them only through their
declarations, so the bound of its result follows from the contract of `digit`:

```lean
mp def skipSpaces (c : &mut Cursor UInt8) : Unit := do
  for _ in 0...<16 do
    if c.len == 0 then break
    if c.peek != 32 then break
    c.advance 1

mp def digit (c : &mut Cursor UInt8) ensures result ≤ 10 : UInt64 := do
  if c.len == 0 then return 10
  let d := c.peek
  if d < 48 || d > 57 then return 10
  c.advance 1
  (d - 48).toUInt64

mp def twoDigits (buf : &(Arr UInt8 16)) ensures result ≤ 110 : UInt64 := do
  let mut c := buf.cursor
  let hi := digit (&mut c)
  let lo := digit (&mut c)
  hi * 10 + lo
```

A cursor `c` is two variables: the slice `c_data` it reads, and its window, the two sizes
`c.lo ≤ c.hi`, which the forms above read and assign. A cursor parameter is the two parameters
`c_data : &[T]` and `c`, an exclusive reference to the window, and the compiled code takes a
pointer, a length and a pointer to the window. A cursor is never assigned whole, and `c := d` is
refused with "a cursor only narrows, with `advance`, `dropBack` and `take`". The window's type
carries the bounds `0 ≤ c.lo ≤ c.hi ≤ c_data.len` as ghost data, so a loop that narrows a cursor
needs no invariant for them, and a function that takes a cursor gives back a window inside the one
it was given. A contract names the bounds `c.lo` and `c.hi` and those of the final window `c'`.

### Writers

A writer is a cursor over an exclusive slice that writes elements in order from the front. The
statement `let mut w := out.writer` makes a writer over all of `out`, which is an exclusive slice
parameter, a mutable array variable or the array of an `&mut` parameter, and a function takes a
writer as a parameter `(w : &mut Writer T)`, which a caller passes as `&mut w`. The following forms
use it:

- `w.put x` writes `x` at the position and advances the position, with the obligation that the
  window has room;
- `w.pos` is the position, `w.end` the end of the window and `w.len` the room left;
- in a contract, `w.written` is the list of elements before the position, each byte or word read as
  its number, and `w'.written` is that list after the call.

The functions of `Examples/WireA.lean` write the fields of a response, and each contract says that
the bytes written are those written before followed by an encoding, so a function that writes
several fields states what it writes by list concatenation and `mp def` proves it from its callees'
contracts:

```lean
@[expose] public def be16 (v : Nat) : List Nat := [v / 256, v % 256]

@[grind =] public theorem length_be16 (v : Nat) : (be16 v).length = 2 := by simp [be16]

mp def putU16 (w : &mut Writer UInt8) (v : UInt64) requires v < 65536 ∧ w.pos + 2 ≤ w.end
    ensures w'.written = w.written ++ be16 v : Unit := do
  w.put (v / 256).toUInt8
  w.put (v % 256).toUInt8
```

The postcondition of every function that takes a writer has the conjunct `w'.end = w.end`, which
`mp def` adds and proves, and a caller learns where the position ends from the length of what the
contract appends. An encoding defined for a contract therefore has a lemma of its length tagged
`@[grind =]`, as `length_be16` is, or no caller can show that its next write has room. A writer
refuses `advance`, `dropBack`, `take`, `rest`, `peek` and `w[i]`, so every element of `w.written` was
put there, and a writer is not lent to a cursor parameter nor a cursor to a writer parameter. The
automation proves a run of a few dozen writes in one function, and a longer run is split into
helper functions.

A sticky writer, made by `let mut w := out.sticky` and taken as `(w : &mut Sticky UInt8)`, carries
a flag `w.ok` that starts true. Its `put` writes a byte when the window has room and clears the
flag otherwise, so it carries no obligation, and its contract is
`w'.ok → w.ok ∧ w'.written = w.written ++ [b]`, so a run of writes composes by concatenation.
`w.finish` gives `ok w.pos` when the flag holds and `err ()` otherwise, a `Result` that cannot be
ignored. A sticky writer is lent to a writer parameter as its writer, so a function can test the
room once and write a field of known size with obligations. `answerSticky` of
`Examples/WireB.lean` writes the six fields of a header through `let mut w := out.sticky` with no
test of room and ends with `w.finish`.

The `put` of a sticky writer is a call of the inline function `Millipede.Lib.Writer.stickyPut`,
which takes bytes, so a module that writes through a sticky writer imports `Millipede.Lib.Writer`,
and the inliner substitutes each call. Only the flag's own code writes it, and an assignment of it
is refused.

### Accessors

An accessor is a function that names a place inside one of its reference parameters. It is
declared by an `mp def inline` whose result type is a reference and whose body is `&mut p` or `&p`
for a path `p` into a reference parameter. The following accessors of `Tests/MetaPlaceA.lean` name
places of the record `Pool` shown with loops over arrays:

```lean
mp def inline count (p : &mut Pool) : &mut UInt64 := &mut p.count

mp def inline cell (p : &mut Pool) (k : usize) requires k < 8 : &mut UInt64 := &mut p.cells[k]
```

A use of an accessor stands for the place it names, so a caller writes `cell (&mut p) k := v`
wherever it could write `p.cells[k] := v`, and passes `&mut (count (&mut p))` to a function that
takes `&mut UInt64`. An accessor is a kind of inline function whose declaration publishes its place
in place of a body, so it makes no core function and no symbol, and an edit of it rebuilds its
importers. Its precondition is an obligation of each statement that uses it, and an accessor whose
result is `&T` gives a place that is only read.

An accessor is marked `inline` and has no `ensures` or `cost` clause. Its place is a path of fields
and elements into a reference parameter, and into an `&mut` parameter when it gives `&mut`, since a
reference into a value parameter or a local would outlive the call. Each index of the place is a
numeral or a value parameter that appears once, so a use evaluates each argument once.

A function that calls an extern and has no `ensures` clause has no normal form, so it may not use
an accessor with a precondition, which only the normal form tests.

## Contracts and proofs

### Contracts

A function states a precondition with `requires`, which every caller must establish, and a
postcondition with `ensures`, which the function guarantees to its callers. Together they are the
function's contract. Each is a Lean proposition over the parameters, and the postcondition may also
name `result` and, for each `&mut` parameter `p`, its final value `p'`:

```lean
mp def enter (d : &mut Depth) requires d.cur < 8 ∧ d.max ≤ 8
    ensures d'.cur.toNat = d.cur.toNat + 1 : Unit := do
  d.cur := d.cur + 1
  if d.max < d.cur then d.max := d.cur
```

In a contract, a parameter or result of type `UInt64` or `UInt8`, or a reference to one, reads as
the natural number it stands for, so the postcondition `result * result ≤ x` of the function
`isqrt` in `Examples/Basic.lean` bounds the mathematical product. A field keeps its Lean type, which
is why `enter` writes `d.cur.toNat`. A contract may use any Lean definition, such as the predicate
`Pool8.Owns` of the pool arena.

A size fits a word on every target, so the precondition of a function that takes a size `x` by
value ends with `x < 2 ^ 32`, after the `requires` clause. A caller proves it with the rest of the
precondition, and the obligations of size arithmetic and of conversions to `usize` already bound
each size they give below `2 ^ 32`. The body may assume the bound. A size held in a structure is
not bounded so, and a structure that a caller passes keeps its sizes below `2 ^ 32` in a ghost
field.

A call of a function with a precondition adds that precondition to the caller's obligations. The
obligations of a function are proved once, for all its calls, and the proof may assume the
function's own precondition. In the following functions of `Tests/Meta.lean`, the obligation that
`x + 1` fits in a word follows from `x < 100`, the call in `goodCall` meets the precondition, and the
call in `badCall` breaks it, so the safety of `badCall` stays unproved:

```lean
mp def under100 (x : UInt64) requires x < 100 ensures result ≤ 100 : UInt64 := x + 1

mp def goodCall ensures result ≤ 100 : UInt64 := under100 7

mp def badCall : UInt64 := under100 200
```

### What `mp def` generates

For a function `f`, `mp def` defines the following, among others:

- `f`, the normal form, a Lean function into `Option R` that gives `none` where an obligation
  fails, paired with the final values of the `&mut` parameters when there are any;
- `f.Pre` and `f.Post`, the precondition and postcondition;
- `f.sig`, the core signature, and `f.cost`, the declared cost;
- `f.spec`, a Hoare triple about the normal form that implies both safety and the contract, tagged
  `@[spec]` so that Lean's verification-condition generator `vcgen` uses it at calls;
- `f.safe : f.SafeGoal`, that the core term meets every obligation when `f.Pre` holds, for every
  meaning of its callees that meets their contracts;
- `f.contract : f.Contract`, that its result meets `f.Post`;
- `f.denote_eq : f.DenoteEq`, that the meaning of the core term is the normal form;
- `f.cost_le`, that the cost inferred from the body is at most the declared cost;
- `f.budgets` and `f.events_le`, the event budgets and their check;
- `f.atomic` for a function marked `atomic`, and `f.keeps` for one lent a guarded place;
- `f.coreSpec`, the contract over core values, which the theorems `safe`, `contract` and
  `denote_eq` of a caller cite, as the proofs about a caller's normal form cite `f.spec`.

A function with a `requires` clause has a normal form that tests the precondition first, and
`f.pre_of_isSome` says that the precondition held wherever `f` gives a result.

### Proving

`mp def` tries to prove every theorem when the function is defined. It proves `f.spec` with `vcgen`
and `grind` using the callees' contracts, and `f.denote_eq` by evaluating the core term symbolically
beside the normal form. For `f.safe` it first tries an interval analysis, which bounds each value of
the core term by an interval and whose soundness is proved once, and then derives `f.safe` from
`f.spec` and `f.denote_eq`. The interval analysis does not read a generic function. When a proof
fails, the command reports the goals left in a warning and the function is still defined. A failure
of `f.denote_eq` is an error, and so is an unproved `f.safe` once `f.spec` is proved. The option
`mp.proofHeartbeats` bounds each attempt, in thousands of heartbeats, and
`set_option mp.autoProve false in` before `mp def` skips the automation, leaving `f.spec` to the
`mp prove` that follows.

The command `mp prove f by tac` proves `f.spec` with a tactic, and then the theorems that follow
from it. For a function without a normal form it proves `f.safe` instead. It runs only in the module
that defines `f`. A proof may call `vcgen` itself, giving a loop without an `invariant` clause its
invariant after `invariants`. The tactic `mp_vcgen` introduces the parameters by their names, runs
`vcgen` with the function's body, precondition and postcondition, and the lemmas of
`mp_vcgen [l₁, l₂]` when they are given, discharges each loop's static bound, and names each goal
left by where it comes from:

- `loop_entry.i`, that the invariant of the loop with counter `i` holds before it;
- `loop_step.i`, that an iteration keeps it, one goal for each path through the body;
- `loop_exit.i`, that the invariant at the whole range gives what follows the loop;
- `obligation.loop_step.i`, the obligation of a partial operation, such as an index in range or an
  addition that must not overflow, followed by the part of the proof it falls in;
- `pre.f`, the precondition of the callee `f` at a call;
- `post`, the postcondition reached outside any loop.

A goal reached through branches of `match` and `if` has the branches it takes appended to its name,
in the order the program takes them. An arm of a `match` on the result of a call is named by the
callee's last name and the constructor, as `find_ok`, an arm of a `match` on any other value by
the constructor alone, and the branches of an `if` are `then` and `else`. In `Cache.put` of
`Examples/LruCache.lean`, the postcondition reached when the key is new, the cache is full, and
`Links.popFront`, `Map.remove` and `Map.insert` succeed is
`post.find_err.else.popFront_ok.remove_ok.insert_ok`.

The hypotheses of each goal are named from the source too. A callee's postcondition takes the
callee's last name, so a call of `Map.find` gives `h_find`, and the equation of a `match` arm or
the test of an `if` takes its branch's name, as `h_find_ok : r = ok s` or `h_then`. The test of an
`if` is the proposition it decides, so `if c.used < 16` gives `h_then : c.used < 16` and
`h_else : ¬c.used < 16`. The function's own precondition is `h_pre`. A name that comes again on one
path is numbered from its second time on, so a second call of `Map.find` gives `h_find_2`. A goal
whose hypotheses contradict each other outright is closed. In that goal of `Cache.put`, the
eviction is proved by
`h_pre.evict h_else h_find h_popFront.2 h_remove.1 h_remove.2 h_insert.1 h_insert.2 h_pushBack`.

A goal of `loop_step.i` has the counter values done and left under the names the clause binds,
the counter as `i`, the fact `hsplit` that splits the range there, the variables the loop carries
under their primed names, `result` first when the body returns, and the invariant `hinv`; a goal
of `loop_exit.i` has the variables and `hinv`. The tactic `mp_case n₁ n₂ => tac` runs `tac` on every
goal named `n₁` or `n₂`, where a name also matches a tag it begins or ends, so `mp_case
post.find_err` addresses every postcondition under the arm `err` of the first `match`, and
`remove_ok.insert_ok` every goal whose path ends so. When no goal answers to a name, `mp_case`
fails with the names the goals have. A goal's name does not depend on the goals before it, so an
edit before a loop or inside one arm leaves the proofs of the others as they were. `alloc` is
proved so:

```lean
mp prove alloc by
  mp_vcgen
  mp_case loop_exit => first
    | obtain ⟨k, rfl, hok⟩ := hinv.2.2 _ ‹_›; exact alloc_post_ok hok
    | obtain ⟨rfl, hall⟩ := hinv.2.1 ‹_›
      exact alloc_post_err fun j hj => hall j (by simpa [Range.toList] using hj)
  mp_case loop_step =>
    have := Range.split_usize hsplit
    simp_all [AllocOk, Owns, Vector.getElem?_set]
    grind
  all_goals grind
```

The command `#mp_open` lists the theorems of the current module's functions that are not proved,
with a line such as `f: [f.spec, f.contract]` for each function that has some, or says that every
theorem is proved. The command `#mp_module` shows the module's functions as core terms.

### Proofs see contracts only

A proof about a caller sees each callee through its contract alone. Once `mp def` has made its
proofs, the body of `f` is irreducible, so `unfold f`, `simp [f]`, `rfl` and `decide` reach no body,
and each proof is checked again by the kernel with the bodies of the module's other functions
sealed. A proof may use a statement about another function only when it is one of that function's
contract theorems as `mp def` or `mp prove` made them. A change to a callee's body that keeps its
contract therefore never breaks a caller's proof.

### Failure atomicity

A function marked `atomic`, as in `mp def atomic f …`, leaves each of its exclusive parameters as
it was when it returns `err`. The mark adds to `f.Post` the clause `∀ e, result = err e → p' = p`
for each exclusive parameter `p`, and `mp def` proves it as `f.atomic`. The function's own `ensures`
clause then speaks of the `ok` path alone, and a caller's proof reads the clause as part of the
contract. `insert` of `Examples/Sessions.lean` tests the table before it writes:

```lean
mp def atomic insert (t : &mut Table) (k v : UInt64)
    ensures result = ok () → t.Inv → t'.Inv : Result Unit Unit := do
  let i := slot k
  if t.used[i] then return err ()
  t.used[i] := true
  t.keys[i] := k
  t.vals[i] := v
  return ok ()
```

Before the proof, a check refuses a body in which a write of an exclusive parameter may be
followed by a return of `err`, with a message that names the write and the `err`. A call that lends
the parameter to an atomic callee counts as a write only on the callee's `ok` path, so a `match`
that returns the callee's `err` unchanged is accepted. When the automation does not prove the
clause, `f.atomic` stays unproved, and `mp prove f` proves the whole postcondition, the clause
included.

An atomic function returns a `Result`, has an exclusive parameter and takes no cursor. An exclusive
slice parameter `s` is kept in the sense `s' = s.toVector`, and an atomic function may lend a cut
`&mut a[lo...<hi]` of an exclusive parameter to an atomic callee and see the parameter unchanged
when the callee fails. `openRecord` of `Examples/Record.lean` lends
`&mut buf[start...<start + len]`, the free end of its buffer, to the atomic `aeadOpen` and counts
the plaintext only on `ok`, so a record that is short, too long or forged leaves the buffer and its
count as they were, which the automation proves.

A function that calls an extern may be atomic, and its clause speaks of the memory it is lent
alone: an `err` may follow an event of the world, which stays in the trace. A generic function may
be atomic when it calls no extern.

## Guarded places

A guarded place is one whose value changes between calls only along a relation that its type
declares, such as a counter that only rises or a connection that moves along a state diagram. A
function lent such a place by `&mut` publishes `f.keeps`, the theorem that the place's final value
is related to its first, and a caller's own `keeps` is proved from its callees' with no invariant
written, so a fact that the relation keeps holds across any number of calls and reactor steps.

### Guards

A guard is declared for a type, after the type's `deriving Data` and in the same module, by one of
the following forms of `mp guard`:

- `mp guard T ops [f, g] rel R` declares that a structure `T` changes only through the functions
  `f` and `g`, defined before it in the same module, each lent a `T` by `&mut`, calling no extern,
  and with a contract that implies the relation `R`;
- `mp guard T step P` declares that a place of the enum `T` moves by assignment only along the
  transition relation `P`;
- `mp guard T once` declares that the enum `T`, whose first constructor has no payload, is a cell
  that an assignment fills once;
- `mp guard T` and `mp guard T frozen [x, y]` declare a structure related field by field, each
  field of a guarded type by that type's guard, and the frozen fields `x` and `y` by equality.

A field's relation is the guard of the field's type, and an array of a guarded type relates its
elements one by one, so two fields of one type cannot carry two relations. `Lib/Mono.lean` gives
the counter `Mono`, which only rises, and the budget `Budget`, which only falls:

```lean
structure Mono where
  val : UInt64
  deriving Data

mp def Mono.incr (m : &mut Mono) requires m.val < 18446744073709551615
    ensures m'.val.toNat = m.val.toNat + 1 : Unit := do
  m.val := m.val + 1

mp guard Mono ops [Mono.incr, Mono.raise] rel fun a b => a.val.toNat ≤ b.val.toNat
```

`Mono.raise` keeps the larger of the counter and a value, and `Budget.spend` is the one operation
of `Budget`. A function lent a `Mono` therefore publishes that the counter did not fall, so an
identifier taken from it before an increment is below every later value of it.

An enum with a transition relation states the moves of a state machine. `Examples/ConnA.lean`
guards the state of a connection, and the structure that holds it field by field:

```lean
inductive ConnState.Step : ConnState → ConnState → Prop where
  | accept : Step .idle .synRcvd
  | ack : Step .synRcvd .established
  | reset : Step .synRcvd .closed
  | fin : Step .established .finWait
  | abort : Step .established .closed
  | done : Step .finWait .closed

mp guard ConnState step ConnState.Step

mp guard Conn
```

### What a guard checks

The checks apply to the places a function reaches through an `&mut` parameter, and a function's
own locals are built freely. A place inside a type with operations is written only by those
operations, and a place that holds guarded data is never written whole, which is refused with
"`c` holds guarded data, so it is never written whole; its guarded parts change only by their
guards' means". An assignment to an enum place with a transition relation carries the obligation
that the relation allows the move, which the automation proves in the arm of a `match` that fixed
the old value, so `| .established => c.state := .finWait` is proved, while the same assignment
outside such an arm leaves `f.spec` unproved. A place that holds guarded data is lent on only to an operation of
its guard, to a function that publishes `keeps` for it, or to one that writes a frozen field.

A frozen field may be written by any function, and the write is published in the declaration, so a
caller inherits it from its callees. `mp program` refuses a `step` that writes a frozen field, so a
frozen field of the root holds what `init` set for the whole run.

When the root's type is guarded, `mp program p` publishes `p.StepKeeps`, that a step relates the
root before it to the root after it, and proves it as `p.step_keeps`. The theorem `Runs.recall`
carries any predicate that the relation keeps from one step to every later one, whatever the world
answers, so `Examples/ConnB.lean` proves in a few lines that a closed connection stays closed, that
an identifier handed out is never handed out again, and that the configuration never changes. The
relation of an effectful function is part of its postcondition too, so a program's trace invariant
reads it without unfolding the step.

### Limits of guards

The proof of `keeps` carries only the relation across a join of branches and around a loop, so a
precondition of a call after an `if` or inside a loop must follow from the relation or from the
call's own arguments. A function that carries a local of the same type as a lent guarded place
through a loop or a join publishes no `keeps`, and neither does a generic function that calls an
extern, so a guarded place is never lent to one. A call that lends an element of an array and
another place at once is not covered, and there is no generic write-once cell, because a guard is
declared per type.

## Generic functions and structures

### Generic functions

A function may be generic over types and sizes, which are declared as Lean section variables,
`variable {T : Type}` or `variable {n : Nat}`. A function is generic over the variables its
signature names:

```lean
variable {T : Type}
variable {n : Nat}

mp def fill (a : &mut (Arr T n)) (x : T) : Unit := do
  for i in 0...<n do
    a[i] := x
```

A generic function is checked once, and its specification and its other theorems are proved once
for every value of its variables, as ordinary Lean statements over them. A call supplies the
variables by matching the parameter types against the arguments' types, as `fill (&mut r.words) 7`
does at `UInt64` and 4, and a caller's proofs cite the generic function's theorems at those values.
A type variable stands for a type that is not linear and holds no reference, slice or `usize`, and
a call at another type is refused. A generic function has no `cost` clause, because its cost is a
function of its variables, which `mp def` infers.

### Instances

Each call is of an instance, the function at particular values of its variables. A generic
function may call another generic function, at its own variables too, as `push` of
`Examples/StackB.lean` calls `put` at its own `T` and `n`. The unit of each module records the
instances each of its generic functions calls. The link collects the instances a program's modules
call, adds the instances that each of them calls at its arguments until no new one appears, and
compiles each instance once, in the unit of the defining module, under a symbol made of the
function's symbol and its arguments. The declaration of a generic function holds no body, so an
edit of a generic body that keeps the declaration rebuilds no importer, and the next link compiles
the instances again.

### Generic structures

A structure or enum may have type and size parameters, which the types of its fields name:

```lean
structure Stack (T : Type) (n : Nat) where
  data : Arr T n
  len : usize
  fits : len ≤ n ∧ n ≤ sizeMax
  deriving Data
```

Its layout follows its fields at the arguments, so `Stack UInt64 32` holds an array of 32 words, and
its `Data` instance takes the one of `T`. A parameter that no field's type names is a type index,
and a field whose type names a parameter of any other kind is refused. Because `Stack` holds a
`usize`, it is not itself a type argument, while a structure that counts its elements with a word
is, so the containers of the next section nest.

### Views lent to instances

A generic function may take slices, writers and cursors whose elements are of a type variable, and
a call binds the variable through the elements of the view it lends. `putArr` of
`Examples/CodecA.lean` lends its writer and a slice of all of its array to `putAll`:

```lean
mp def putAll (w : &mut Writer T) (src : &[T]) requires w.pos + src.len ≤ w.end
    ensures w'.written = w.written ++ src.toList : Unit := do
  for x in src invariant pref _ => w'.lo = w.lo + pref.length ∧ w'.hi = w.hi ∧
      w'.written = w.written ++ src.toList.take pref.length do
    w.put x

mp def putArr (w : &mut Writer T) (a : &(Arr T n)) requires w.pos + n ≤ w.end ∧ n ≤ sizeMax
    ensures w'.written = w.written ++ a.toList : Unit := do
  putAll (&mut w) (&a[0...<n])
```

A contract reads the elements a writer of `T` has written as values of `T`, and a caller whose
writer holds bytes or words reads them as numbers, which the lemma `written_map` relates to the
callee's contract. A function generic in its element type cannot write through a sticky writer,
whose `put` takes bytes.

## Containers

The library in `Millipede/Lib/` holds five generic containers. Each keeps its elements in arrays,
states its invariant in a ghost field or in its operations' contracts, and has a model that every
contract speaks of, so a caller's proofs are about lists and finite maps and never about slots. The
operations are generic functions in the namespace `Millipede.Lib`:

- `Vec T n` holds at most `n` elements in order, with the model `v.toList` and the operations
  `Vec.len`, `get`, `set`, `push`, `pop`, `clear`, `truncate`, `swapRemove`, `insertAt` and
  `removeAt`;
- `Ring T n` is a queue of at most `n` elements, with the model `r.toList` and the operations
  `Ring.len`, `get`, `peekFront`, `pushBack`, `popFront` and `clear`;
- `SortedVec T n` holds entries `Keyed T` of a word key and a value in key order, entries of equal
  keys in the order they were inserted, with the operations `SortedVec.len`, `get`, `upperBound`,
  `find`, `insert`, `remove`, `popFirst` and `clear`;
- `Map V n` maps word keys to values in `n` slots by open addressing, with the model
  `m.get k : Option V` and `m.size`, and the operations `Map.contains`, `Map.find`, `Map.insert`,
  `Map.update`, `Map.remove` and `Map.clear`;
- `Links n` threads a list of distinct slots among `n` through two arrays, with the model
  `l.toList` and the invariant `l.Inv`, which each operation requires and ensures, and the operations
  `Links.pushBack`, `pushFront`, `insertAfter`, `unlink`, `popFront`, `front` and `clear`.

An operation that stores a value takes it as `&T`, because a value wider than a word is not passed
by value. `Map.insert`, `Map.update` and `Map.remove` are atomic. `Vec`, `Ring` and `SortedVec`
count their elements with a word, so each is a type argument and they nest, as
`Vec (Vec UInt8 4) 3` does. A program's `init` empties each container of its root with `clear`,
because a proof of `init` assumes nothing of the root it is given. `arm` of `Examples/TimerA.lean` sets a timer in a
sorted vector, and its contract is a statement about lists:

```lean
mp def arm (s : &mut Sched) (e : &(Keyed Work))
    ensures (result = true → s'.timers.toList =
        s.timers.toList.insertIdx (Keyed.rank s.timers.toList e.key.toNat) e) ∧
      (result = false → s'.timers = s.timers) ∧ s'.ready = s.ready : Bool := do
  if SortedVec.len (&s.timers) < 32 then
    SortedVec.insert (&mut s.timers) (&e)
    return true
  return false
```

A loop over a container is a counted loop with a constant bound that breaks when the container is
empty, because a loop's bound is fixed before it runs, and its proof needs an invariant written at
the loop. `Map` removes an entry by marking its slot removed, so a map that has seen many removals
probes further on average until `Map.clear` resets it, and every probe is bounded by `n` slots in
any case.

## Effects

### Externs

An extern is a function implemented outside the program, and it is declared with one of these
commands:

```lean
mp extern c "mp_readbyte" readByte (fd : UInt64) : UInt64
mp extern c "mp_writebyte" writeByte (fd : UInt64) (b : UInt64) : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64
```

`mp extern c "sym" f` declares the C function `sym` as `f`, and `mp extern syscall n f` the Linux
system call of number `n`. The parameters of an extern are scalars, so a program reads and writes
bytes through small C functions, such as `mp_readbyte` and `mp_writebyte` of
`scripts/examples/sys.c`, which the build links with the program. The clauses, each optional,
follow the parameters in this order: `effects [c, …]`, then for a C function `stack S` and
`cost N`, then `ensures Q`.

`stack S` is the number of stack bytes the C function uses besides its return address, and
`cost N` the number of instructions of one call. Each is a number known before the program runs,
so it is not a function of the arguments. Both are trusted, and the ledger of each executable lists
them. A C function that declares only one of them, or neither, makes its callers unbounded. A
symbol has one declaration, so a second `mp extern c` of the same symbol states the same bounds.

A call of an extern is one event of the world, which records the extern's name, its argument
words, the bytes it reads and writes, and its answer, and the world is the list of events so far.
The answer comes from an oracle, which stands for everything outside the program, so a theorem
about a program holds for every oracle. The system calls `exit` and `exit_group` end the process.

The clause `ensures Q` states a contract of the extern over its parameters and its `result`, which
is a word, a byte or `Unit`. The oracle may answer anything, so the contract is an assumption about
the world. It defines `f.Assumption`, that an event of `f` answers as `Q` says, and a caller's
proof reads `Q` of a result only where the call's event meets the assumption. The line server of
`Examples/LineProto.lean` assumes that a read gives a byte or the end of input:

```lean
mp extern c "mp_readbyte" readByte (fd : UInt64) stack 32 cost 64 ensures result ≤ 256 : UInt64
```

A program's `p.Assumed` is the conjunction of the assumptions of the externs whose classes the
effect sets of its `init` and `step` cover, its theorems about traces assume that the oracle meets
it, and the ledger lists each contract.

### Effectful functions

A function that calls an extern, directly or through a callee, is effectful. In a function that
has a normal form, a call of an effectful function is a statement of its own, `let x := g …` or a
call of a `Unit` function, and a call nested in an expression is refused.

An effectful function without an `ensures` clause has no normal form, its contract is `True`, and
`mp def` tries to prove its safety on the core term by evaluating it against every oracle.

An effectful function with an `ensures` clause states a trace contract. Its normal form takes the
context of the run and the world before the call, `f ctx world xs`, and gives the world after it as
its last result. Its postcondition may name `trace`, the events before the call, `events`, the
events the call appends, and `width`, the width of a machine word. In a proof, each call of an
extern reads as one event of that extern's name, through the theorem `e.triple` that `mp extern`
proves. Each call of an effectful function reads through the callee's trace contract, so a callee
that a trace contract relies on states its own, even if that contract is only `ensures True`. The
following functions state how many bytes they write:

```lean
mp def writeNumber (n : UInt64) ensures events.length = 4 ∧
    Trace.Always (Trace.Calls (.cfn "mp_writebyte")) events : Unit := do
  let _ := writeByte 1 (48 +% (n / 100) % 10)
  let _ := writeByte 1 (48 +% (n / 10) % 10)
  let _ := writeByte 1 (48 +% n % 10)
  let _ := writeByte 1 10

mp def twoNumbers (n : UInt64) ensures events.length = 8 : Unit := do
  writeNumber n
  writeNumber (n +% 1)
```

An event's call has a name, which is `.cfn "sym"` for a C function and `.syscall n` for a system
call.

### Temporal properties and monitors

The namespace `Trace` holds predicates on lists of events for contracts to use.
`Trace.Always p` says that every event meets `p`, `Trace.Eventually p` that some event does, and
`Trace.Until p q` that some event meets `q` and every event before the first such meets `p`.
`Trace.Calls name` is the predicate of an event that calls the extern `name`, and
`Trace.PrefixClosed P` says that `P` holds of every prefix of a trace it holds of. `Always` is
closed under prefixes, so a property of a program's traces that it states carries to the machine's
traces through the compiler's theorem. The `simp` lemmas of the namespace take `Always` and
`Eventually` apart over `[]`, `::` and `++`, and `Previously`, `Since` and `Historically` read a
trace from its end.

A protocol is a `Trace.Monitor σ`, a deterministic automaton with a state `start` and a function
`step : σ → Event → Option σ` that gives `none` where the protocol forbids the event. `m.run s
events` is the state after the events from `s`, and `m.Accepts trace` says that the monitor forbids
none of the trace's events, which is closed under prefixes. A program conforms to a monitor when the
monitor's state after the trace so far is a function of the root, `m.Conforms view root trace`, so
the state costs nothing at run time. `Examples/LineProto.lean` states the line server's protocol so:

```lean
@[expose] public def protocol : Trace.Monitor Phase where
  start := .greeting 3
  step phase e :=
    if e.call.name = readName then phase.read (e.answer.result % 2 ^ 64)
    else if e.call.name = writeName then phase.write
    else if e.call.name = .syscall 60 ∧ phase = .closed then some .closed
    else none
```

A function's contract states the monitor's run over the events of a call, from the root's state
before to its state after. The automation of an effectful function runs the tactic `monitor_step`
on each goal before `grind`, which rewrites a run over a list of known events into one step per
event and unfolds the step of a monitor that is a constant, so such a contract is proved like any
other once the functions the monitor reads of the root are given to `grind`, for example with
`attribute [local grind =] … in` before the definition. The step of the key-value server of
`Examples/KvServer.lean` is proved so, with the contract
`Trace.Always readByte.Assumption events → protocol.run (phaseOf r) events = some (phaseOf r')`.

### Effect sets

Every function has an effect set, the classes of the externs it calls directly or through its
callees, which its declaration publishes. A class is a dotted name, and a class covers each class
whose name it begins, so `stdio` covers `stdio.out`. An extern declares its classes with
`effects [c, …]`, and an extern that declares none has the class of its own name. A function may
declare its effect set with the same clause, and a call of a callee whose class it does not cover
is then refused:

```
`Millipede.TestCaps.quiet` calls `Millipede.TestCaps.greet`, of effect `stdio.out`, which is
outside the effect set [net] that `Millipede.TestCaps.quiet` declares
```

A function that reaches no extern has the empty effect set, whatever it declares. A function adds
no event of a class outside its effect set to the trace, which `Core.Fn.meaning_appendsOnly` proves
once over the core language.

### Capability tokens

An extern that declares its classes is gated, and a function calls it only when it holds a
capability token whose class covers each of them. A token has the type `Cap c` for a class written
as a string, such as `Cap "stdio.out"`, and a function holds a token by taking it as a parameter of
type `Cap c` or `&Cap c`. A body never builds a token. `mp program` grants `init` and `step` the
tokens they take, and `Cap.narrow t` derives a token of a narrower class from a token `t` that the
function holds. A token is linear, so one held by value is passed on, or dropped with
`let ⟨_⟩ := t`, exactly once.

The reactor of `Examples/CapUpper.lean` grants its `step` the classes `stdio` and `proc`, and lends
`put` only the right to write. Its externs `capRead`, `capWrite` and `capExit` declare the classes
`stdio.in`, `stdio.out` and `proc`:

```lean
mp def put (out : &Cap "stdio.out") (b : UInt64) effects [stdio.out] : Unit := do
  let _ := capWrite 1 b

mp def capStep (r : &mut CapRoot) (io : &Cap "stdio") (proc : &Cap "proc") effects [stdio, proc] :
    Unit := do
  let c := capRead 0
  if c > 255 then
    let _ := capExit (r.lines % 256)
  else
    if c == 10 then r.lines := r.lines +% 1
    let out : Cap "stdio.out" := Cap.narrow io
    put (&out) (capUpperOf c)
    let ⟨_⟩ := out
```

A token holds no data, and the elaborator erases tokens before the core term and the normal form
are built, so a token costs nothing at run time and does not change a function's calling
convention. A token is not kept in a structure, an array, a pair or an enum, or behind `&mut`, and a
call of a gated extern without a token is refused with a message that names the extern and its
class.

### Event budgets

An event budget bounds the events of one class that one call appends. Every function publishes a
budget for each class of which it can make an event, inferred from its body with each callee's
budgets, so a loop multiplies its body's events by its bound and an `if` takes the larger branch.
The clause `events [c ≤ n, …]` declares budgets, which must be at least the inferred ones, so an
edit of the body that stays within them changes nothing an importer reads. A budget of a class
counts the events of every extern whose classes it covers, so a budget of `stdio` counts the events
of `stdio.out` and of `stdio.in`. In the following functions of `Tests/MetaEvents.lean`, `line`
calls `hexOut` eight times after a branch that may write once:

```lean
mp def hexOut (out : &Cap "stdio.out") (b : UInt64) events [stdio.out ≤ 2] : Unit := do
  let _ := putByte 1 (hexDigit (b / 16 % 16))
  let _ := putByte 1 (hexDigit (b % 16))

mp def line (out : &Cap "stdio.out") (flag : Bool) : Unit := do
  if flag then
    let _ := putByte 1 35
  for i in (0 : UInt64)...<8 do
    hexOut (&out) i

example : line.budgets = [("stdio", 17), ("stdio.out", 17)] := rfl
```

A declared budget below the inferred one is refused, as in "the declared budget 4 of `stdio.out`
events is below the inferred bound 32". `mp def` proves each function's budgets as `f.events_le`,
and the link bounds the events of each class in one reactor step by the larger of the budgets of
`init` and `step`, which the headline theorem carries to the machine. A generic function that
reaches the world has no budget, so its callers publish none and refuse an `events` clause. Two
declarations of one extern with different classes are not refused, and a program that has them is
outside the theorem.

## Labels and constant time

### Labels

A label says who may learn a value. A value of type `Labeled ℓ T` is a `T` with the label `ℓ`,
which is `T` itself to Lean and to Core, so a label costs nothing. A lattice of labels is a Lean
type with an instance of `LabelLattice`, which gives an order, a join and a least label. The
library gives `Secrecy`, with the labels `public` and `secret` and the abbreviations `Secret T` and
`Public T`, and `Trust`, whose labels `trusted` and `untrusted` are of integrity. A type without a
label has the least one.

`mp def` reads the labels written on parameters, results, `let`s and externs, and refuses a flow of
information to a lower label. The label of any other variable is the join of everything assigned
to it and of the conditions under which it is assigned, so `let mut acc := 0` becomes secret when
a secret is folded into it. A `return`, `break` or `continue` under a secret condition raises the
label of everything after it, and a call that reaches the world is refused under a secret
condition, because its event shows that the call was made. The labels of one function come from
one lattice, and a label on a type ascription is refused. An extern's labels are trusted, as its
contract is. A refusal names the flow, as for `sendKey` of `Examples/CtB.lean`, which passes a
secret key word to an extern:

```
in `Millipede.Examples.Ct.sendKey`, argument 1 of `Millipede.Examples.Ct.netSend` has the label
`Secrecy.secret`, which does not flow to `Secrecy.public`
```

### Releases

`declassify e` gives `e` at the least label of a secrecy lattice, and `endorse e` gives `e` at the
least label of an integrity lattice, and each refuses the other kind. When a lattice names a class
of capability, a release takes a token of that class first, as `declassify t e`. `checkTag` of
`Examples/CtB.lean` compares two tags in constant time and releases only the answer:

```lean
mp def checkTag (key : &Arr (Secret UInt64) 8) (nonce : &Arr UInt64 3) (msg : &[UInt8])
    (received : &Arr UInt8 8) : Bool := do
  let mut expected : Arr (Secret UInt8) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  macTag (&key) (&nonce) msg (&mut expected)
  declassify (ctEqBytes (&expected) (&received)) != 0
```

A function that releases is trusted. Its labels are published and checked at its callers, but its
body is not checked over Core, so a program keeps its releases in small functions.

### Label variables

A function may be generic over labels. A label variable is a section variable of a lattice,
`variable {ℓ : Secrecy}`, which the signature names, and a caller instantiates it as the join of
the labels of the arguments at the parameters that name it. A label variable flows only to a label
that names it, since it may be secret. The helpers of `Examples/CtA.lean` are written once and give
a public result from public arguments and a secret one from a secret argument:

```lean
variable {ℓ : Secrecy}

mp def ctIsZero (x : Labeled ℓ UInt64) : Labeled ℓ UInt64 := ((x ||| (0 -% x)) >>> 63) -% 1

mp def ctEqBytes (a b : &[Labeled ℓ UInt8]) : Labeled ℓ UInt64 := do
  if a.len != b.len || 4096 < a.len then
    return 0
  let mut acc := 0
  for i in 0...<min a.len 4096 do
    acc := acc ||| (a[i] ^^^ b[i]).toUInt64
  ctIsZero acc
```

### Constant-time mode

With `set_option mp.constantTime true`, `mp def` also refuses a secret value wherever it would make
the time of a run depend on it: the condition of an `if`, a loop's bound or the operand of its
`min`, the scrutinee of a `match`, an array index, the bound of a slice, the left operand of `&&` or
`||`, an operand of `/` or `%`, and an argument of a function that was not checked in the mode. The
refusal names the place, as in "`MetaLabels.ctIndex` is checked in constant-time mode, but an array
index has the label `Secrecy.secret`, so its time would depend on a secret". The mode is recorded in
each declaration, so a constant-time function in one module calls those of another.

### Lengths of slices

A slice parameter's length is public whatever its elements' label, and so is the length of a slice
cut from one at public bounds, so `ctEqBytes` branches on `a.len`. A slice cut at a secret count
has a secret length, and passing it to a slice parameter is refused. The check over Core does not
see types, so a slice of a secret array that is not a slice parameter, such as a local array or one
behind a reference, has a secret length there. A function that lends such a slice therefore
releases, as `checkTag` does, or takes the buffer as a slice parameter, as `openRecord` does.

### What is proved

The compile checks the labels again over the core term, each function against the labels its
callees publish, and `Millipede.LabelSound.statement` proves that a function this check accepts
does not leak. Two runs whose public arguments agree and whose slice arguments have the same
lengths, from worlds that agree on public events and against oracles that agree on public calls,
give the same public events, the same public result and the same public final values. The headline
theorem carries this to the machine's traces. A function generic over `n` label variables is
checked once for each of the `2 ^ n` instantiations. Constant-time mode has no theorem, and its
evidence is a test that runs core terms on pairs of secrets and compares their step counts.

## Programs and building

### Programs

A program is declared with `mp program`, which names it, the modules whose units it links, the type
of the root, the functions `init` and `step`, an optional trace invariant and an invariant of the
root:

```lean
mp program multi units [Millipede.Examples.MultiA, Millipede.Examples.MultiB]
  (root : MultiRoot) init multiInit step multiStep invariant fun _ => True
```

The units are linked in the order listed, followed by the current module, which ends with
`mp unit`. A function may call only functions of units before its own. `init` and `step` each have
the signature `(&mut R) → Unit` for the root type `R`, besides any capability tokens they take.
The root lives in the stack frame of the executable's entry function for the whole run, and every
other value lives in the frame of a call. The root starts as zero bytes before `init` runs, so the
link refuses a root type that has no value whose bytes are all zero. The program ends when it makes
the `exit` system call.

`mp program` defines `p.Invariant`, the invariant as a predicate on the root. When neither `init`
nor `step` is effectful it also states `p.InitEstablishes`, that `init` establishes the invariant,
and `p.StepPreserves`, that every call of `step` preserves it, which the programmer proves as Lean
theorems. Building a program does not require them.

The clause `trace T`, before `invariant`, states an invariant `T : R → List Event → Prop` of the
root and the trace so far, for a program whose `init` and `step` are both effectful. It defines
`p.TraceObligations`, that `init` establishes `T` from the empty trace, that `step` preserves it,
and that it gives `step`'s precondition, each from the contracts of `init` and `step` and under
`p.Assumed`, which the program proves as an ordinary Lean theorem. The line server's invariant is
conformance to its protocol:

```lean
mp program lineServer units [Millipede.Examples.LineProto] (root : LineRoot) init lineInit
  step lineStep trace (protocol.Conforms phaseOf) invariant fun _ => True
```

`Link.Headline.Holds.prefixTraces_of_invariant` then carries a property that `T` gives, closed
under prefixes, to the machine's traces, so `lineServer_conforms` of `Examples/LineServer.lean`
proves that the protocol accepts every prefix of the compiled program's trace, for every oracle
that meets the program's assumptions.

### Building

A program is linked by a separate Lean file that only links, which is not a module or imports with
`import all`, so that it sees the objects the modules hold privately. It imports the program's
module, defines and proves nothing, and runs these commands:

- `mp emit M "path.o"` writes the object of the imported module `M`, and `mp emit "path.o"` in a
  module writes that module's own object;
- `mp build p "path"` links the program `p` and writes the executable at `path`, with its entry's
  object at `path.entry.o`, each instance's object at `path.inst<i>.o` and its ledger at
  `path.ledger`;
- `mp build p "path" c ["sys.o"]` links the C objects named, which are ELF relocatable files,
  before the program's units.

The examples are linked this way by `scripts/test-examples.sh`:

```lean
import Millipede.Examples.Http
mp build Millipede.Examples.http "out/http.run" c ["sys.o"]
```

A module whose theorems are not all proved compiles with a warning that names the functions left,
and its unit records them. `mp build` refuses to link such a unit with a message naming the
functions, and `mp build p "path" unproved` builds an executable that no theorem covers.

The ledger is a text file of one entry per line, so two ledgers compare with `diff`. It lists the
C functions the program can call with their declared cost and stack, the stack bound, the bound on
the instructions of one step, the trusted models with the tests that back them, the assumptions
about the loader, and each extern contract the program assumes. It names no theorem, because
`mp build` checks no proof of the headline.

### Targets

The compiler builds for five targets from the same modules. They are named `x86_64-linux`,
`aarch64-linux`, `riscv64-linux`, `arm64-macos` and `x86_64-windows`. The commands `mp unit`,
`mp emit` and `mp build` compile and link for x86-64 Linux unless told otherwise. A module lists
the targets it is compiled for with `set_option mp.targets "x86_64-linux aarch64-linux"` before
`mp unit`, which compiles it once per target, against the same target's units of the modules it
imports, so every module of a program lists the targets the program is built for. A build names
its target with a clause, `mp build p "path" target "aarch64-linux"`, and links each module's unit
for that target; a module that was not compiled for it is refused, so no unit is linked with
another target's. `mp emit` writes the object of the first listed target. The targets differ in
what is proved and tested:

- x86-64, AArch64 and RISC-V 64 Linux are covered by the headline theorem, which says that the
  machine's run of the executable never gets stuck, has the source reactor's traces and keeps the
  stack and step bounds. It rests on no open claim, and on AArch64 and RISC-V it rests also on the
  axioms that `bv_decide` adds for their encoding lemmas. Programs on AArch64 and RISC-V run under qemu
  and are compared with their x86-64 runs.
- arm64 macOS makes its system calls through libSystem, and its Mach-O files are checked with the
  LLVM tools, since no macOS machine runs the tests.
- x86-64 Windows makes its system calls through kernel32, and its PE executables are run under
  wine. On macOS and Windows a system call that the system's table of functions lacks is refused.

The headline covers programs whose modules each define only generic functions or none, the
instances of generic functions among them. Every target has a 64-bit word. A trace names a system
call by its x86-64 Linux number on every target, so a trace means the same everywhere.

### Calls between C and Millipede

A Millipede function calls C through `mp extern c`, and C calls a Millipede function through its
symbol, which is the function's Lean name. Every function of a unit follows the C calling
convention of the target for its signature, so C declares it under that symbol, as the harness
`scripts/examples/harness.c` declares `kindOf` and the cursor parser `number`:

```c
extern uint64_t kind_of(uint64_t c) __asm__("Millipede.Examples.kindOf");
struct window { uint64_t lo; uint64_t hi; };
extern uint64_t cursor_number(const uint8_t *data, uint64_t len, struct window *w)
    __asm__("Millipede.Examples.Cursor.number");
```

A word, byte, `Bool` or size is one argument, a reference is a pointer, a slice is a pointer and a
length, a cursor or a writer is its slice followed by a pointer to its window, and a sticky writer
adds a pointer to its flag. A structure is laid out as C lays it out, and a `Result` is a tag word,
0 for `ok` and 1 for `err`, followed by its payload. A result of one or two words comes back in
registers. A wider result goes through a hidden pointer that the caller passes as each C convention
says: as the first argument on x86-64, which the callee also gives back, as the first argument on
RISC-V, and in `x8` on AArch64. Millipede's calls of its own functions and of C at such a signature
follow the same convention.

The headline theorem's form for programs that call C, `Link.Headline.CStatement`, is proved for
x86-64, AArch64 and RISC-V 64 Linux. It models a call of C as one step of the machine that makes
one extern call, so the C code is trusted to follow its convention, and the theorem says nothing of
the C code's own instructions. The link refuses a C function that no object defines. `scripts/test-abi.sh` runs
calls in both directions against C compiled by gcc on the three targets.

## Resource bounds

Every function's declaration states a bound on the instructions of one call and a bound on the
stack bytes it uses, each including the function's callees. The bounds are for ruling out denial
of service, so they are loose and stable under small edits.

### The `cost` clause

The clause `cost N` of `mp def` declares a bound on one call under the elaborator's model of the
core term, which charges each node a fixed number of instructions. `N` is a number known before
the program runs, and it must be at least the bound inferred from the body with each callee's
declared cost for its calls, and a smaller one is refused with a message that gives both numbers.
Without the clause, the declared cost is the inferred bound rounded up to the next power of two
from 64. `f.cost` is this number and `f.cost_le` its check.

### Costs from the code

When `mp unit` compiles a module, it computes each function's declared cost from the function's
selected code, separately from the `cost` clause, and publishes it in the unit. The cost grows with
the length of the code and with the iterations its loops may make, and it charges each callee's
declared cost once for each call the code can make, so costs add along a chain of calls and
multiply only where a loop calls a function. The declared cost is rounded up to a power of two, and
the compile refuses a function whose code is longer than the model allows for one pass over its
body. A declared stack bound is the function's frame plus the
largest declared stack of its callees, not rounded.

A function whose loops run over a slice parameter, or up to `min e N` for an argument `e`, also
declares a cost linear in the sizes of its arguments, where a size is a scalar's number or an
array's or slice's length. A call whose arguments have static bounds, such as a literal, a constant
or a slice cut to a literal length, charges the callee its cost at those bounds when that is less
than its declared cost. The CRC-32 `crc32` of `Examples/Udp.lean` declares `2^31` instructions and
`32768 + 32768 * len` in the length of its slice, so the following function of
`Examples/CrcRecords.lean`, which passes it 64 bytes, declares `2^30` where charging the CRC-32's declared cost would give `2^32`:

```lean
mp def recordCrc (buf : &(Arr UInt8 65536)) : UInt64 := do
  let tab := Udp.crcTab.make ()
  Udp.crc32 (&tab) (&buf[0...<64]) 0xFFFFFFFF
```

A loop over the elements of a slice has `sizeMax` as its static bound, so a function that loops
over a slice declares a cost that is a multiple of `sizeMax` and is cheaper only at calls that bound
the slice. The declaration of a generic function estimates the cost of its instances from its body,
as terms in its size variables and in the words of its type variables, and the compile of each
instance checks the instance's code against that estimate and refuses an instance that exceeds it.
The estimates are loose, by a factor of 100 to 1,600 for the instances of the examples that call
nothing.

### Bounds of a program

The link adds the reactor's own instructions to the costs of `init` and `step` and rounds up to a
power of two, which gives the bound on one step of the program, and the stack bound of the program
comes from the declarations of `init` and `step`. Both appear in the ledger. A function that calls a
C function, directly or through a callee, has the cost and stack its C functions declare with
`stack` and `cost`, and when one of them declares less than both, has unbounded cost and stack,
because Millipede does not know that C function's. A program whose `init` or `step` is unbounded
has no step or stack bound.

## What is not yet available

The design of the language includes the following, which are not built today:

- the double borrow `let (x, y) := &mut (a[i], a[j])` of two elements of one array;
- the storage primitive `Slots T n`, whose cells may be empty, which the core language has;
- the checked forms `a[i]?`, `a /? b` and `a %? b`, and a checked construction of a value with ghost
  data that would test its proposition at run time;
- generators, functions that yield places or values to a loop over them;
- parsers derived from format descriptions, and a table indexed by an enum;
- exclusive slices that may only permute their elements;
- 32-bit targets, and the `requires Word.max = 2^64 - 1` by which a function would ask for 64-bit
  sizes, so a size is at most `2^32 - 1` on every target today;
- the operator `wrap`, by which a contract would state arithmetic modulo the width of a word;
- a `stack` clause on `mp def`, so a function's stack bound is always the inferred one;
- a theorem of constant time, and a check of the classes of one extern across modules.
