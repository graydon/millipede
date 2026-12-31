# The Millipede reference manual

This manual describes the Millipede language as the elaborator in `Millipede/Meta/` accepts it
today, for a programmer who knows Lean. Its examples are taken or trimmed from the modules in
`Millipede/Examples/`, `Millipede/Lib/` and `Millipede/Tests/`.

## Overview

Millipede is a small imperative language embedded in Lean 4. A function is written with the
command `mp def` in the notation of Lean's `do` blocks. The command builds a term of Millipede's
core language for the compiler and an ordinary Lean function with the same meaning, called the
normal form, which proofs are about, and a theorem checked by Lean's kernel says that the two
agree. A function may state a contract, a precondition that its callers establish and a
postcondition that it guarantees them, which `mp def` tries to prove with tactics that this manual
calls the automation.

The following function returns the position of the character code `c` in a table of three opening
brackets, or 3 when `c` is not one of them:

```lean
mp def kindOf (c : UInt64) ensures result ≤ 3 : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 91, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3
```

A program is a set of Lean modules, each compiled on its own to a relocatable object, and the link
joins the objects into one executable. The program is a reactor, which holds one persistent value
called the root, builds it once with a function `init`, and then calls a function `step` on it
again and again. Every loop is bounded and no function calls itself, so every call of `step` ends,
and when the C functions the program calls declare their costs, a step has bounds on time and stack
computed before the program runs. The language has no heap, recursion, stored references, closures, global variables, exceptions or
floating point, and a program is sequential. It reaches the outside world only through externs,
which are system calls and C functions.

The compiler's correctness theorem, called the headline theorem, says that the machine's run of a
compiled program never gets stuck, has the traces of the source reactor and keeps its stack and
step bounds, under trusted models of the machine and the system. Beside each executable the build
writes a ledger, a text file that lists the program's bounds and what the theorem trusts.

Millipede is an experiment that tests three hypotheses: that a highly restricted language can rule
out classes of bugs statically while still expressing useful programs, that a verified compiler can
ensure a program is compiled as written down to the bytes of the executable, and that embedding the
language in a proof assistant makes proofs of programs practical. Its theorems say only that the
compiled code behaves as the source does, so it makes no claim that its programs withstand
attackers in general.

## Modules and declarations

### Millipede modules

A Millipede module is a file in Lean's module system that imports `Millipede.Meta`, so it starts
with `module` and imports with `public import`. Every `mp` command that declares something is
refused in a file that is not a module or that imports a module with `import all`, because such a
file would see the bodies of the functions it imports. The commands are also refused while a syntax
extension from outside Lean and `Millipede.Meta`, such as a macro or a notation, is in force,
because it could change what the command declares. The examples set `set_option experimental.vcgen
true`, which the automation needs.

The command `mp unit` at the end of a module compiles the module's functions, against the
declarations of the functions they import, to one object called the module's unit. A function that
another module calls, or that a program links, must come from a module that ends with `mp unit`.

### Declarations

A declaration describes one function to its callers. It holds the function's symbol, its parameter
and result types, the calling convention those types give, its contract, its bounds on cost, stack
and events, its effect set and its labels. The compile of an importing module and every proof
about it read only the declarations of the functions it calls, and a function of the same module
is called and proved exactly as an imported one.

The calling convention is computed from the types alone. Lean's module system keeps a function's
core term, its normal form and every proof private, and makes its declaration and the statements of
its theorems public. Lake rebuilds an importer only when that public part changes, and a declared
cost is rounded up to a power of two, so most edits of a body rebuild only their own module.

### Public and private functions

A module exports only its public functions. A function is public or private as Lean decides for
any declaration of a module outside a `public section`: `public mp def f` is public, and `private
mp def f` and `mp def f` are private. A module marks each function of its interface `public` by
itself, so `mp def` refuses a function written without either mark inside a `public section`,
which would make every function in it public, and `scripts/lib/lean-code.pl` refuses a `public
section` in any file that declares an `mp def`. A type, a definition or a theorem that an importer
names, such as the structure a public function takes or a specification its contract states, is
marked `public` in the same way, and `@[expose]` when an importer's proofs unfold it.

The declaration of a private function, its contract, its theorems, its cost and every other name
`mp def` makes for it are private to its module:

- an importer can neither name it nor call it, and a function of the same module calls it and
  cites its contract exactly as it does a public one's;
- the interface of the module's unit leaves it out, so an edit of its body or its contract leaves
  the module's public part as it was, and Lake rebuilds no importer. An edit that changes its cost
  or stack changes those of a public function that calls it, which may change the public part;
- its symbol is its Lean name made private, `_private.M.0.f` for the function `f` of the module `M`,
  and the object that `mp emit` writes holds it as a local symbol, so that no other object links to
  it. The link of `mp build` refuses a unit that imports another unit's private symbol;
- a private `inline` function, and a concrete private function without an `inline` mark whose
  body has a substitutable shape and at most 32 Core nodes, are substituted within their module
  and publish nothing.

The public part of a module holds a public function's contract and types, and an importer
substitutes the body of a public `inline` function, so `mp def` refuses a public function whose
contract or types name a private function, and a public `inline` function that calls one:

```lean
private mp def half (x : UInt64) ensures result ≤ x : UInt64 := x >>> 1

public mp def quarter (x : UInt64) ensures result ≤ x : UInt64 := half (half x)

-- refused: the body of a public `inline` function calls the private `half`
public mp def inline halfInline (x : UInt64) : UInt64 := half x
```

## Types

Every value has a type, which fixes how the value is laid out in memory and whether it may be
copied.

### Scalars and sizes

The scalar types are `UInt64`, `UInt32`, `UInt8`, `Int64`, `Int32`, `Bool` and `usize`. A `UInt64` is an
unsigned word of 64 bits, a `UInt32` an unsigned integer of 32 bits, a `UInt8` a byte and a `Bool`
either `true` or `false`. An `Int64` is a signed word, an integer from `-2^63` to `2^63 - 1`, held
as its two's-complement bits, so it is laid out as a C `long` on a 64-bit target, and an `Int32` is
an integer from `-2^31` to `2^31 - 1`, laid out as a C `int`. A `usize` is a size, a length or an
index, held in a machine word but a different type from `UInt64`, so a size and a word never mix in
one operation. Every size is at most `sizeMax`, which is `2^32 - 1` on every target. In Lean
`usize` is another name for `Nat`, so a goal shows `Nat` where the source says `usize`. The type
`Unit` has the single value `()`.

A Lean constant of `Bool`, `Nat` or any signed or unsigned scalar type without parameters may be used
as its value, so a program and its specification can share one definition. A `Nat` constant is a
size unless its context expects another scalar, and scalar conversions such as `.toUInt64`,
`.toUInt32`, `.toUInt8`, `.toInt64`, `.toInt32` and `.toUsize` apply to `Nat` constants as well as
scalar expressions. Arithmetic, checked arithmetic, comparisons, boolean operations and conversions
whose operands are concrete constants fold to literals before Core when their obligations hold.

### Arithmetic

A partial operation is one that is not defined for every input. Its plain form performs no test
and carries an obligation, a statement that the operation is defined at that point, which must be
proved before the program is built. The plain operators on words and bytes carry these
obligations:

- `a + b` and `a * b`, that the result fits in the type;
- `a - b`, that `b ≤ a`;
- `a / b` and `a % b`, that `b` is not zero;
- `a <<< b` and `a >>> b` on words, that `b` is below 64.

On an `Int64` the same operators read their operands as integers. `a + b`, `a - b` and `a * b`
carry the obligation that the result lies between `-2^63` and `2^63 - 1`; `a / b` truncates toward
zero and `a % b` has the sign of `a`, as in C, with the obligation that `b` is not zero and, for
`/`, that the quotient is not the one that overflows, `-2^63 / -1`; `a >>> b` shifts in copies of
the sign bit; and `<` and `≤` compare integers. `a <<< b` shifts the bits, with the obligation that
`b` is between 0 and 63. The wrapping and bitwise operators apply to an `Int64`'s bits, as to a
word's. An `Int32` has the same operators at 32 bits, with `-2^31` and `2^31 - 1` as its bounds and
31 as its largest shift. The checked operators apply to unsigned types only.

A `UInt32` has the plain, wrapping and bitwise operators of a word, at 32 bits, and its shifts
carry the obligation that the count is below 32.

The wrapping operators `+%`, `-%` and `*%` compute modulo the width of the type and are defined
everywhere. The checked operators `+?`, `-?` and `*?` test at run time whether the result fits and
give a `Result Unit α`, which is `ok r` or `err ()`, so `match a +? b with | ok s => … | err _ => …`
handles the overflow. They apply to `UInt64`, `UInt8` and `usize` on variables and constants, and on
`usize` addition and multiplication carry the obligation that the result is at most `sizeMax`.

`mulHi a b` gives the high word of the unsigned product of two words, the product divided by
`2^64`, and is defined everywhere. With `a *% b`, the low word, it gives the whole product of 128
bits, and `toNat_mul_wide` states that the product's number is the high word's times `2^64` plus
the low word's. It applies to words only, so a byte or a size is widened with `toUInt64` first. On
x86-64 it compiles to `mul`, on AArch64 to `umulh` and on RISC-V to `mulhu`, each of which takes
the same time whatever its operands, so constant-time mode allows a secret operand.

The bitwise operators `&&&`, `|||`, `^^^` and `~~~` apply to words and bytes. A byte is not
shifted, so a program widens it with `toUInt64` first. The comparisons `==`, `!=`, `≠`, `<`, `≤`,
`>` and `≥` take two operands of one scalar type, and a `Bool` is compared only for equality. The
operators `&&` and `||` evaluate their right operand only when needed, and `!` negates a `Bool`.

A size has the plain arithmetic of a word with `sizeMax` as its largest value, so its `+` and `*`
carry the obligation that the result is at most `sizeMax`. The wrapping and bitwise operators,
whose results would depend on the width of a word, are refused on a size.

A conversion is written as a field among `UInt8`, `UInt32`, `UInt64`, `Int32`, `Int64` and
`usize`, using `x.toUInt8`, `x.toUInt32`, `x.toUInt64`, `x.toInt32`, `x.toInt64` and `x.toUsize`.
Each keeps the integer and carries the obligation that the target holds it, so `x.toInt32` of an
`Int64` asks that it lie between `-2^31` and `2^31 - 1`, `x.toUInt32` of an `Int32` that it not
be negative, `x.toUsize` of a word that it is at most `sizeMax`, and `x.toUInt8` that it is below
256. An index is a size, so a program that indexes with a word writes `a[k.toUsize]`. A conversion
to a type that holds every value of the source carries no obligation: a byte converts to every
other type, a `UInt32` to `UInt64`, `Int64` and `usize`, and an `Int32` to `Int64`. Four functions
reinterpret bits between types of one width and are defined everywhere: `bitsToInt64 w` is the
`Int64` whose bits are the word `w`'s, so a word of `2^63` or more is negative, `bitsToUInt64 i` is
the word whose bits are `i`'s, and `bitsToInt32` and `bitsToUInt32` do the same between `UInt32`
and `Int32`. Every conversion that keeps the integer compiles to a move, since an integer's word is
the same in every type that holds it, and an `Int32`'s word is sign-extended.

### Arrays, pairs and results

`Arr T n` is an array of `n` elements of type `T`, where `n` is known before the program runs. An
array is written `#v[40, 91, 123]`, with at least one element. Its element `a[i]` takes an index of
type `usize` and carries the obligation that `i < n`, and `a[i] := v` writes one element with the
same obligation. An array of at least 256 elements also takes an index of type `UInt8`, whose
obligation the automation proves from the byte's type.

A pair of an `A` and a `B` has the type `A × B` and is built with `(a, b)`, and no form reads its
components.

`Result ε α` is either `ok a` or `err e`. It is linear, which means that each of its values must be
used exactly once, so an error cannot be ignored.

### Literals

A numeral is written in decimal, in hex after `0x`, in binary after `0b` or in octal after `0o`,
and `_` may separate its digits, as in `0xffff_ffff` or `1_000_000`. A numeral takes the type its
context expects, or `UInt64` when the context expects none, and it must fit its type. A character
literal such as `'a'` or `'\n'` is a numeral whose value is the character's code, so `'a'` is 97.
Character literals also coerce to numeric types outside function bodies, so an abbreviation such as
`abbrev tag : UInt64 := '#'` defines a named constant. A
negative numeral such as `-1` is an `Int64`, and is refused where another type is expected.

A string literal is an array of bytes, `Arr UInt8 n` where `n` is the number of its bytes, because
Millipede has no type of strings. A string literal stands for the array literal `#v[…]` of its
bytes, and it has three forms:

- `"text"` is the UTF-8 encoding of its text, so `"héllo"` has 6 bytes;
- `#b"bytes"` holds ASCII characters, each of which is its own byte, and writes any other byte with
  the escape `\xNN`;
- `#x"hex"` holds pairs of hex digits, each pair one byte, with whitespace ignored.

The escapes are Lean's: `\n`, `\t`, `\r`, `\\`, `\"`, `\'`, `\xNN` and `\uNNNN`, and a `\` at
the end of a line skips the line break and the indentation after it. In `"text"` an escape stands
for a character, which is encoded in UTF-8, so `"\xff"` is the two bytes of `ÿ`, while in `#b"…"`
the escape `\xff` is the byte 255.

Where an array is expected, its type must be `Arr UInt8 n` with `n` the literal's number of bytes.
With no type written, `let s := "hi"` gives `s` the type `Arr UInt8 2`. A call may lend a string
literal directly where a shared byte slice is expected, as `sizeOf` of
`Millipede/Tests/MetaLiterals.lean` does:

```lean
mp def size (s : &[UInt8]) : usize := s.len
mp def sizeOf (u : Unit) : usize := size (&"abc")
```

Outside a body, as in a contract, `#b"…"` and `#x"…"` are `Vector UInt8 n` and `"text"` is a Lean
`String`.

A fill `.replicate n x`, also written `Vector.replicate n x`, is the array literal of `n` copies of
`x`, which is a numeral or a character. Its count may be written `_` where an array type is
expected, and the type's length gives it. The operator `++` joins string literals, fills and array
literals into one array literal, so text followed by padding is written as one literal:

```lean
mp def padded (u : Unit) : Arr UInt8 8 := #b"ab\x00" ++ #v[7, 'c'] ++ .replicate _ 0xff
```

A fill and a join mean what Lean's `Vector.replicate` and `++` on vectors mean, so a contract may
use them over `#b"…"`, `#x"…"` and `#v[…]`.

### Structures and enums

A Lean structure or inductive type becomes usable in Millipede when it is declared with
`deriving Data`, which fixes its layout in memory. A structure keeps its fields in declaration
order, laid out as a C compiler lays them out. An enum is a Lean `inductive` with at least two
constructors, laid out as a tag followed by the payload of its constructor, and a constructor of
several fields has the structure of those fields as its payload.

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
with a constructor such as `.rect n n`. A shared borrow `&⟨x, y⟩` binds the constructed structure
to a temporary before the statement when its type is known from context, while `&mut ⟨x, y⟩` is
refused because a temporary is not a mutable place. A field is read with `p.f`. A structure that extends
another with `extends` holds its parent as its first field, and a field of the parent is read by
its own name, so `q.x` reads `q.toPoint.x`. Equality `==` does not apply to structures or enums,
which a body tells apart with `match`.

A type may not contain itself, so the nodes of a list or a tree are kept in an array and linked by
indices. The library in `Millipede/Lib/` has two such arenas over arrays of eight words: the pool
`Pool8`, which hands out keys and takes them back, and the bump arena `Bump8`, which hands out cells
in order until it is reset.

### Linear types

A type is linear when each of its values must be used exactly once on every path through a
function. `Result` is linear, a type declared in its own module with `deriving Linear, Data` is
linear, with `Linear` written first, and so is a structure, enum, array or pair that holds a linear
value. The elaborator refuses a breach of the following rules with a message that names the
variable:

- Reading, passing, returning or matching on a linear variable moves it, and a later use is
  refused with "`d` is used after it was moved".
- A linear value that is never used is refused with a message that ends "is never used".
- The branches of an `if` and the arms of a `match` move the same linear variables.
- A loop does not move a linear variable bound outside it.
- A linear value is never moved out of a field or an element, and a field or element that holds one
  is never overwritten.

A linear structure is read by taking it apart. The statement `let ⟨a, b⟩ := x` reads every field
of `x` at once, binding each field written as a name and dropping each one written `_`, which must
not be linear, and after it `x` is used up, as `spend` uses up a token:

```lean
structure Token where
  serial : UInt64
  deriving Linear, Data

mp def spend (t : Token) : UInt64 := do
  let ⟨serial⟩ := t
  serial
```

The statement `let old := replace p e` moves the value out of the place `p`, a variable or a part
of one such as `h.tok` whose indices are variables or numerals, and writes `e` there in the same
statement, so a linear value is taken out of a field while the field keeps a value. `swapToken` of
`Millipede/Tests/MetaIndices.lean` replaces and spends one token of a `Holder`:

```lean
mp def swapToken (h : &mut Holder) : UInt64 := do
  let old := replace h.tok ⟨h.count⟩
  spend old
```

## Functions and bodies

### Definitions

A function is defined by the following command, in which every clause in brackets is optional:

```
mp def [inline] [atomic] f (x : T) … [effects [c, …]] [events [c ≤ n, …]]
    [requires P] [ensures Q] [cost N] : R := body
```

A parameter of type `&mut T` is an exclusive reference, through which the function reads and
writes a value of its caller, and one of type `&T` is a shared reference, through which it only
reads. The clauses `requires` and `ensures` are the function's contract, `cost` bounds the
instructions of one call, `effects` declares the classes of externs the function may reach and
`events` its event budgets, and each mark and clause is described with its feature. A tactic block
is refused anywhere in the command, so a type, a contract or a cost is written as a term.

A function may call only functions defined before it, by `mp def` or `mp extern`, in its own module
or in one it imports, so no function calls itself, directly or through another. A call of a later
function is refused with "`fact` is not a Millipede function; only functions defined with `mp def`
or `mp extern` before this one are called".

### Bodies

A body is an expression, an expression after term-level `let`s, or a `do` block of statements. The
statements of a block run in order, and the value of the last one is the value of the block. Every
other statement has the type `Unit`, and a value that is not needed is bound with `let _ := e`.

A block may contain the following statements:

- `let x := e` and `let x : T := e` bind `x` for the rest of the block.
- `let mut x := e` binds a variable that may be assigned.
- `x := e` assigns a variable, and `p.f := e` and `a[i] := e` assign a part of one, whose root
  variable was bound by `let mut` or is an `&mut` parameter.
- `let ⟨a, b⟩ := s` takes a structure apart, and `let x := replace p e` takes a value out of a
  place.
- `if c then … else if c then … else …` runs one branch, and needs an `else` when the block's value
  is not `Unit`.
- `match` runs the arm whose pattern one value matches.
- `for` is a loop, `break` leaves the innermost loop and `continue` ends its current iteration.
- `return e` leaves the function with the value `e`, and `return` alone leaves a function whose
  result is `Unit`.
- `try? e`, `let x := try? e`, `let mut x : T := try? e` and `let _ := try? e` unwrap a `Result`
  in a function that returns a `Result` with the same error type, returning `err e` early when the
  expression fails and continuing with the `ok` value otherwise, as `tryChain` of
  `Millipede/Tests/MetaErgonomics.lean` does.
- A call of a function whose result is `Unit` is a statement of its own.

An expression `if c then a else b` gives a value, and `min e N` is the smaller of a run-time value
and a number known before the program runs. A statement after `break`, `continue` or `return` in
the same block is refused, since it can never run.

A variable is assigned only in the block that binds it or in blocks nested in it, and after a loop
that assigns it, it holds the last value assigned, as in this function whose loop runs at most five
times:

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

A `match` on an enum or a `Result` has one arm for each constructor, or a last arm `_` for the rest,
and a pattern binds each field of its constructor by name or `_`. A `match` on a scalar compares it
with numerals and characters, several of which may share one arm, and ends with an arm `_`. A
`match` on an `Int32` is refused, since its word is not its number:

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

A `match` on a scalar reads the value once and tests the arms in order, as a chain of `if`s would,
and it may give the block's value, assign variables or leave a loop from its arms as an `if` may.
A `match` on a scalar with no arm but `_` is refused.

A `match` takes apart one value, and a pattern of several values or `match h : e` is refused.

### Loops over ranges

The loop `for i in lo...<hi do body` runs the body once for each value of the counter `i` from `lo`
up to, but not including, `hi`, and `for i in lo...=hi do body` includes `hi`. Both bounds are
evaluated once, before the first iteration. The counter is a new variable that the body may not
assign, and it may be written `_`.

Every loop has a limit on its iterations known before the program runs, so the upper bound is a
`Nat` term that reduces to a number, such as a numeral, a `Nat` constant or a size variable of a
generic function, which is written only with `...<`, or it is `min e N`, where `e` is known only at
run time and `N` caps it. Any other bound is refused with "the upper bound of a loop must be known
before the program runs; a bound known only at run time is written `min e N`".

The counter has the type of the lower bound. A numeral lower bound makes the counter a size, or of
the type of `e` when the upper bound is `min e N`, so a loop over words starts at `(0 : UInt64)`, as
`kindOf` does.

### Forms that are refused

The following forms of Lean's `do` notation are refused with a message at their position: `while`
and `repeat`, Lean's `try … catch`, `←`, `unless`, `let … | …`, `if let`, `if h : c`, a nested `do`
block, a `for` over anything but a range or the elements of an array or a slice, `for h : x in`,
and the clause `decreasing` of a loop.

## References and borrowing

### References

A reference gives access to a place, a variable or a part of one named by a path such as `p.f` or
`a[i]`, without moving the value out of it. A call passes `&p` or `&mut p` for a parameter of type
`&T` or `&mut T`, and inside the function the parameter's name stands for the place itself, so the
following function swaps the values of two places:

```lean
mp def swap (a : &mut UInt64) (b : &mut UInt64) : Unit := do
  let t := a
  a := b
  b := t
  ()
```

A reference cannot be stored in a structure, an array or an enum, and only an accessor, an inline
function described below, returns one, so a reference never outlives the call that passes it and
the language needs no lifetimes. The compiled code passes a pointer to the place, and the normal
form gives the final value of each `&mut` parameter as an extra result, so
`swap 1 2 = some ((), 2, 1)`.

A reference bound with `let r := &mut p` or `let r := &p` binds no variable, and `r` stands for `p`
wherever it is used, so `swap (&mut r) (&mut y)` borrows `p` and `r := v` writes `p`. A reference
bound with `&p` is not written through, and an index of `p` is a numeral or a variable bound by
`let`.

A parameter passed by value is at most one machine word wide, and the compile refuses a wider one
with "a value of 16 bytes is wider than one word and cannot be passed by value; pass it by
reference instead". A result wider than two words is returned through memory that the caller
provides, as the C convention does.

### Borrowing

To borrow a place is to create a reference to it, and the borrow lasts while its reference can still
be used. Two places overlap when one contains the other, as `p` contains `p.f`. While a borrow is
live, the borrow checker restricts the use of every place that overlaps the borrowed one:

- while an exclusive borrow is live, an overlapping place is used only through the reference;
- while a shared borrow is live, overlapping places may be read but not written;
- one call is not passed the same exclusive reference twice.

Two fields of a structure do not overlap, so `swap (&mut p.cur) (&mut p.max)` is accepted. Two
elements of one array overlap for separate borrows unless their indices are different numerals.

A double mutable borrow borrows two places exclusively at once and carries the obligation that the
two places differ. It is written `let (x, y) := &mut (p, q)`, `let (x, y) := (&mut p, &mut q)`, or
as two exclusive arguments in one call such as `swapWords (&mut a[i]) (&mut a[j])`, and it applies
to elements of an array or an exclusive slice, to separate arrays and to fields of a structure, as
in `Millipede/Tests/MetaBorrow2.lean`:

```lean
mp def swapViaLet (a : &mut Arr UInt64 4) (i j : usize)
    requires i < 4 ∧ j < 4 ∧ i ≠ j
    ensures a'[i]! = a[j]! ∧ a'[j]! = a[i]! : Unit := do
  let (x, y) := &mut (a[i], a[j])
  let t := x
  x := y
  y := t
```

Both `x` and `y` are ordinary exclusive references. Each index of either place must be a numeral
or an immutable variable bound by `let`, the two names `x` and `y` must differ, a syntactically
identical place is refused, and a mutable borrow cannot also index another mutable borrow in the
same call.

The borrow checker runs on the core term when `mp unit` compiles the module. Its refusals name the
function and give a variable as a number counted back from the most recently bound one, as in
"variable 1 is written while it is borrowed exclusively".

### Slices

A slice is a reference to a run of consecutive elements of an array, whose length may be known only
at run time. The type `&[T]` is a shared slice of elements of type `T` and `&mut [T]` an exclusive
one. The slice `&a[lo...<hi]` holds the elements of `a` from `lo` up to but not including `hi`, with
the obligation `lo ≤ hi ≤ n` for the length `n` of `a`, which is an array variable, a reference to
an array or a slice, and `&mut a[lo...<hi]` is cut only from a mutable array or an exclusive slice.
The length of a slice `s` is `s.len`, its elements are `s[i]`, with the obligation `i < s.len`, and
an exclusive slice's elements are assigned with `s[i] := v`:

```lean
mp def first (s : &[UInt64]) requires 0 < s.len : UInt64 := s[0]

mp def middle (a : Arr UInt64 4) : UInt64 := first (&a[1...<3])

mp def setFirst (s : &mut [UInt64]) (v : UInt64) requires 0 < s.len : Unit := do
  s[0] := v

mp def setMiddle (a : &mut Arr UInt64 4) : Unit := setFirst (&mut a[2...<4]) 7
```

A call passes a slice as a pointer and a length. Where a slice parameter is expected, a call may
also pass `&a` or `&mut a` for an array `a`, which lends all of it, and an exclusive slice may be
passed where a shared one is expected. A shared slice may be bound with `let s := &a[lo...<hi]`,
while an exclusive slice is only passed to a call, and `let` of one is refused. A call may pass
`&"…"` for a shared slice of bytes, which binds the string literal to a temporary before the
statement, so `f (&"abc")` passes a slice of three bytes. A slice is never
assigned, stored or returned, and while a slice of an array is live the borrow checker refuses a
write of the array. Static array fields of variables and references, such as `&p.data[0...<2]`,
`&mut p.data[0...<2]` and nested array fields `&mut p.inner.arr[lo...<hi]`, are sliced as array
variables are, and `&p.data` or `&mut p.data` lends the whole field as a slice.

In the normal form a slice is a `Slice T`, the list `s.toList` of at most `sizeMax` elements. An
exclusive slice parameter `s` is an `Arr T s.len` in the body, so its final value has the length
that the caller lent, and the caller writes it back into the elements it lent.

### Loops over elements

A loop may run over the elements of an array or a slice. In `for x in &mut a do body`, the name `x`
stands for the element `a[i]` at each index `i`, so reading `x` reads that element and assigning
`x` writes it, while `for x in a` and `for x in &a` only read the elements. Here `a` is an array
place, such as a variable, a reference parameter or a field of one, or a slice, which must be
exclusive after `&mut`:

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

The loop is bounded by the array's length or the slice's length at run time. The body sees its own
writes through `x` and may name `a` as well. Each index in the place of `a` is a numeral or a
variable that cannot be assigned, so `x` names one element throughout an iteration. The body may
not rebind the array's root variable, and `x` ends with the loop.

### Inline functions and accessors

A function marked `inline` publishes its body in its declaration, so the compile of a caller may
substitute the body at a call, and an edit of the body rebuilds every module that imports it:

```lean
mp def inline isDigit (c : UInt64) : Bool :=
  48 ≤ c && c ≤ 57
```

A concrete private function without an `inline` mark is also substituted into callers of its own
module when its body has a substitutable shape and at most 32 Core nodes, without appearing in the
module's interface or warning when its shape prevents substitution. Public functions without an
`inline` mark are never substituted automatically.

A substituted body writes the elements of a slice argument in the caller's array in place. The
inliner substitutes once, so a call inside a substituted body stays a call, and it never substitutes
a function that has any of the following:

- a `return` that is not at the end of its body;
- a shared slice parameter;
- a slice parameter after a reference or slice parameter;
- a reference to a linear value.

`mp def inline` warns at the definition of such a function and says why. The command `#mp_inlined`
shows, for each function of the current module, the functions it calls before and after inlining.

An accessor is an inline function that names a place inside one of its reference parameters. Its
result type is a reference, and its body is `&mut p` or `&p` for a path `p` of fields and elements
into a reference parameter, which is an `&mut` parameter when the result is `&mut`. The following
accessors name places of a `Pool`:

```lean
mp def inline count (p : &mut Pool) : &mut UInt64 := &mut p.count

mp def inline cell (p : &mut Pool) (k : usize) requires k < 8 : &mut UInt64 := &mut p.cells[k]
```

A use of an accessor stands for the place it names, so a caller writes `cell (&mut p) k := v`
wherever it could write `p.cells[k] := v`, and passes `&mut (count (&mut p))` to a function that
takes `&mut UInt64`. An accessor makes no core function and no symbol, its precondition is an
obligation of each statement that uses it, and one whose result is `&T` gives a place that is only
read. An accessor has no `ensures` or `cost` clause. Each index of its place is a numeral or a value
parameter that appears once, so a use evaluates each argument once.

## Contracts and proofs

### Contracts

The precondition after `requires` and the postcondition after `ensures` are Lean propositions over
the parameters, and the postcondition may also name `result` and, for each `&mut` parameter `p`,
its final value `p'`:

```lean
mp def enter (d : &mut Depth) requires d.cur < 8 ∧ d.max ≤ 8
    ensures d'.cur.toNat = d.cur.toNat + 1 : Unit := do
  d.cur := d.cur + 1
  if d.max < d.cur then d.max := d.cur
```

In a contract, a parameter or result of type `UInt64`, `UInt32` or `UInt8`, or a reference to one,
reads as the natural number it stands for, and one of type `Int64` as the integer, an `Int`, so `ensures result * result ≤ x` bounds the mathematical product.
A field keeps its Lean type, which is why `enter` writes `d.cur.toNat`. A contract may use any Lean
definition, such as the predicate `Pool8.Owns` of the pool arena. The precondition of a function
that takes a size `x` by value ends with `x < 2 ^ 32`, which `mp def` adds and the body may assume.

A call adds the callee's precondition to the caller's obligations. The obligations of a function
are proved once, for all its calls, and the proof may assume the function's own precondition. In
the following functions, the obligation that `x + 1` fits in a word follows from `x < 100`, and the
call in `badCall` breaks the precondition, so the safety of `badCall` stays unproved:

```lean
mp def under100 (x : UInt64) requires x < 100 ensures result ≤ 100 : UInt64 := x + 1

mp def goodCall ensures result ≤ 100 : UInt64 := under100 7

mp def badCall : UInt64 := under100 200
```

### Loop invariants

A loop may state its invariant in a clause before `do`, as in
`for i in lo...<hi invariant pref suff => P do body`, which only proofs read. The names `pref` and
`suff`, either of which may be `_`, are the lists of counter values done and left. The proposition
`P` holds before the first iteration, with `pref` empty, before each later one, and after the last,
with `pref` the whole range.

In `P` a variable or `&mut` parameter `s` that the loop assigns is named twice, as in a contract,
with `s` its value before the loop and `s'` its value at that point of the loop. When the body may
leave the function by `return`, `result` is `none` until it does and `some r` once it returns `r`,
and proofs see a first conjunct added to the invariant, that `result` is `none` while values are
left. In a loop of an effectful function `events` names the events the loop has added to the trace
so far, and proofs see the conjuncts that mention it under an existential, so a `keeps` proof that
cannot carry them keeps the rest. No binder of the body may shadow a parameter or a variable bound
before the loop. `alloc` of
`Lib/Pool.lean` finds the first empty cell:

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

A loop that stops early, by `break`, by `return` or at the test of a bound `min e N`, must give `P`
with `pref` the whole range, because the code after the loop reads `P` there alone. The invariant
of a loop up to `min e N` therefore speaks of `min pref.length e` rather than `pref.length`, as
`removeAt` of `Lib/Vec.lean` does.

### What `mp def` generates

For a function `f`, `mp def` defines the following, and the features of later sections add more:

- `f`, the normal form, a Lean function into `Option R` that gives `none` where an obligation
  fails, paired with the final values of the `&mut` parameters when there are any;
- `f.Pre` and `f.Post`, the precondition and postcondition;
- `f.sig`, the core signature;
- `f.spec`, a Hoare triple about the normal form that implies both safety and the contract, tagged
  `@[spec]` so that Lean's verification-condition generator `vcgen` uses it at calls;
- `f.safe : f.SafeGoal`, that the core term meets every obligation when `f.Pre` holds, for every
  meaning of its callees that meets their contracts;
- `f.contract : f.Contract`, that its result meets `f.Post`;
- `f.denote_eq : f.DenoteEq`, that the meaning of the core term is the normal form;
- `f.coreSpec`, the contract over core values, which a caller's `safe`, `contract` and `denote_eq`
  cite.

A function with a `requires` clause has a normal form that tests the precondition first, and
`f.pre_of_isSome` says that the precondition held wherever `f` gives a result. For a private
function each of these names is private to its module.

### Proving

`mp def` tries to prove every theorem when the function is defined. It proves `f.spec` with `vcgen`
and `grind` from the callees' contracts, and `f.denote_eq` as an instance of one theorem proved
once, that a typed term's Core erasure agrees with its typed denotation, of which `f.core` and the
normal form are the two sides by `rfl`. It proves `f.safe` by an interval analysis of the core term, whose soundness
is proved once, or else from `f.spec` and `f.denote_eq`. A failed proof leaves its goals in a
warning and the function defined, but a failure of `f.denote_eq` is an error, and so is an
unproved `f.safe` once `f.spec` is proved. The option `mp.proofHeartbeats` bounds each attempt, in
thousands of heartbeats, and `set_option mp.autoProve false in` before `mp def` skips the
automation.

The command `mp prove f by tac`, in the module that defines `f`, proves `f.spec` with a tactic and
then the theorems that follow from it. A proof may call `vcgen` itself, giving a loop without an
`invariant` clause its invariant after `invariants`. The tactic `mp_vcgen`, or `mp_vcgen [l₁, l₂]`
with lemmas, introduces the parameters by their names, runs `vcgen` with the function's body and
contract and those lemmas, discharges each loop's static bound, and names each goal left by where
it comes from:

- `loop_entry.i`, that the invariant of the loop with counter `i` holds before it;
- `loop_step.i`, that an iteration keeps it, one goal for each path through the body;
- `loop_exit.i`, that the invariant at the whole range gives what follows the loop;
- `obligation.loop_step.i`, the obligation of a partial operation, such as an index in range or an
  addition that must not overflow, followed by the part of the proof it falls in;
- `pre.f`, the precondition of the callee `f` at a call;
- `post`, the postcondition reached outside any loop.

A goal reached through branches has the branches it takes appended to its name, in order. An arm
of a `match` on the result of a call is named by the callee's last name and the constructor, as
`find_ok`, an arm of any other `match` by the constructor alone, and the branches of an `if` are
`then` and `else`, giving structured names such as
`post.find_err.else.popFront_ok.remove_ok.insert_ok`. A goal's name does not depend on the goals
before it, so an edit before a loop or inside one arm leaves the proofs of the others as they were.

The hypotheses of each goal are named from the source too. A callee's postcondition takes the
callee's last name, so a call of `Map.find` gives `h_find`, and the equation of a `match` arm or
the test of an `if` takes its branch's name, as `h_find_ok : r = ok s` or
`h_then : decide (c.used < 16) = true`. The function's own precondition is `h_pre`. A name that
comes again on one path is numbered from its second time on, so a second call of `Map.find` gives
`h_find_2`. A goal with a hypothesis `False`, or with a hypothesis and its negation, is closed.

A goal of `loop_step.i` has in scope the lists the clause names, the counter `i`, the fact `hsplit`
that splits the range there, the carried variables under their primed names, `result` first when
the body returns, and the invariant `hinv`, and a goal of `loop_exit.i` has the variables and
`hinv`. The tactic `mp_case n₁ n₂ => tac` runs `tac` on every
goal named `n₁` or `n₂`, where a name also matches a tag it begins or ends, and fails with the
goals' names when none matches. `alloc` is proved so, where `hinv.2` is the clause as written:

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

A size, limit or protocol constant is a named `abbrev`, such as
`public abbrev roundCount : Nat := 10`, and a contract or invariant may name it where it would
write the number. A named constant is an `abbrev` of `Nat`, `Int` or a fixed-width integer type
whose value is a numeral or arithmetic on numerals and other named constants; a `def` keeps its
name. `mp def` states
`f.Pre` and `f.Post` with each named constant replaced by its value, and `mp_vcgen` does the same
in every goal and hypothesis, so `omega`, which reads a name as an unknown,
reads the number, and no proof names the constant. The tactic `mp_unfold_consts` does it
in a goal that a proof makes by other means.

The command `#mp_open` lists the unproved theorems of the current module's functions, as in
`f: [f.spec, f.contract]`, and `#mp_module` shows the module's functions as core terms.

### Proofs see contracts only

A proof about a caller sees each callee through its contract alone. Once `mp def` has made its
proofs, the body of `f` is irreducible, so `unfold f`, `simp [f]`, `rfl` and `decide` reach no body,
and the kernel checks each proof again with the bodies of the module's other functions sealed. A
proof may use a statement about another function only when it is one of the contract theorems that
`mp def` or `mp prove` made for it, so a change to a callee's body that keeps its contract never
breaks a caller's proof.

## Readers and writers

### Readers

A reader is a slice that a parser consumes from the front and the back, so it only narrows.
`let mut r := s.reader` makes a reader over an array or slice place `s`, and a function takes one
as `(r : &mut Reader T)`, which a caller passes as `&mut r`. The window of `r` is the part of `s`
not yet consumed, and these forms read and narrow it:

- `r.len` is the number of elements in the window;
- `r[i]` is the element `i` of the window, with the obligation `i < r.len`, and `r.peek` is `r[0]`;
- `r.restSlice` is the immutable slice of the unread window;
- `r.advance n` consumes `n` elements from the front, and `r.dropBack n` drops `n` from the back,
  each with the obligation `n ≤ r.len`;
- `let x := r.takeSlice n` binds the immutable slice of the first `n` elements and consumes them,
  with the obligation `n ≤ r.len`;
- `let mut sub := r.takeReader n` binds a mutable child reader over the first `n` elements and
  advances `r` past them, with the obligation `n ≤ r.len`, so `r.bytes = sub.bytes ++ r'.bytes`
  and `sub.bytes.length = n` for nested frames;
- in a contract or a loop invariant, `r.bytes` is the list of unread elements in `r`'s window, and
  `r'.bytes` is that list after the call.

The function `digit` of `Examples/Features/ReaderA.lean` reads a decimal digit, and `twoDigits` of
another module bounds its result from the contract of `digit`:

```lean
mp def digit (c : &mut Reader UInt8) ensures result ≤ 10 : UInt64 := do
  if c.len == 0 then return 10
  let d := c.peek
  if d < 48 || d > 57 then return 10
  c.advance 1
  (d - 48).toUInt64

mp def twoDigits (buf : &(Arr UInt8 16)) ensures result ≤ 110 : UInt64 := do
  let mut c := buf.reader
  let hi := digit (&mut c)
  let lo := digit (&mut c)
  hi * 10 + lo
```

A reader `r` expands in the normal form to the slice `r_data` it reads and its window, the two
sizes `r.lo ≤ r.hi`, while contracts and loop invariants refer to `r.bytes` and `r'.bytes` without
naming `r_data`. The window carries the bounds `0 ≤ r.lo ≤ r.hi ≤ r_data.len` as facts for proofs,
so a loop that narrows a reader needs no invariant for them, and a function that takes a reader
gives back a window inside the one it was given. A reader is never assigned whole.

### Writers

A writer is a reader over an exclusive slice that writes elements in order from the front. The
statement `let mut w := out.writer` makes a writer over all of `out`, which is an exclusive slice
parameter, a mutable array variable or the array field of an `&mut` parameter, and a function takes
one as `(w : &mut Writer T)`, which a caller passes as `&mut w`. The following forms use it:

- `w.put x` writes `x` at the position and advances the position, with the obligation that the
  window has room;
- `w.pos` is the position, the same as `w.lo`, `w.end` the end of the window, the same as `w.hi`,
  and `w.len` the room left;
- in a contract or a loop invariant, `w.bytes` is the list of elements written before the position
  at the element's own type, `w.written` is that list coerced to natural numbers for bytes and
  words, and `w'.bytes` and `w'.written` are those lists after the call.

Each function of `Examples/Features/WireA.lean` writes one field of a response, and its contract
appends an encoding to what was written before, so a function that writes several fields states what
it writes by list concatenation:

```lean
@[expose] public def be16 (v : Nat) : List Nat := [v / 256, v % 256]

@[grind =] public theorem length_be16 (v : Nat) : (be16 v).length = 2 := by simp [be16]

mp def putU16 (w : &mut Writer UInt8) (v : UInt64) requires v < 65536 ∧ w.pos + 2 ≤ w.end
    ensures w'.written = w.written ++ be16 v : Unit := do
  w.put (v / 256).toUInt8
  w.put (v % 256).toUInt8
```

`mp def` adds and proves the conjunct `w'.end = w.end` for every writer parameter, and a caller
learns where the position ends from the length of what the contract appends, so an encoding needs a
lemma of its length tagged `@[grind =]`, as `length_be16` is, or no caller can show that its next
write has room. A writer
refuses `advance`, `dropBack`, `takeSlice`, `takeReader`, `restSlice`, `peek` and `w[i]`, and it is
not lent to a reader parameter nor a reader to a writer parameter. The automation proves a run of
a few dozen writes in one function, so a longer run is split into helper functions.

A sticky writer, made by `let mut w := out.stickyWriter` and taken as
`(w : &mut StickyWriter UInt8)`, carries
a flag `w.ok` that starts true and that only `w.put` clears when the window has no room. Its `put`
writes a byte when room remains and clears the flag otherwise, so it carries no obligation, and its
contract composes by concatenation over `w.bytes` or `w.written`. `w.finish` gives
`ok w.pos` when the flag holds and `err ()` otherwise. A sticky writer may be lent to a writer
parameter, so a function can test the room once and write a field of known size with obligations.
Its `put` calls the inline function `Millipede.Lib.Writer.stickyPut`, which takes bytes, so a module
that uses a sticky writer imports `Millipede.Lib.Writer`.

### Pure parsers and codec combinators

`Millipede.Lib.Parser` defines pure byte parsers and formats over `List UInt8` for use in contracts
and specifications. `Parser α` is `List UInt8 → Option (α × List UInt8)`, `Format α` is
`α → List UInt8`, and `CharClass` is `UInt8 → Bool`. Every combinator recurses structurally on lists
or explicit fuel, so kernel reduction and `decide` evaluate it directly:

- combinators `pureP`, `failP`, `bindP`, `mapP`, `seqRightP`, `guardP`, `eofP`, `orElseP`, and
  `optionalP`;
- primitives `u8`, `take`, `rest`, `be2`, `be4`, `be8`, `le2`, `le4`, `le8`, `u32BE`, `u64BE`,
  `tag`, `fmtU8`, `fmtBE`, `fmtLE`, and `fmtTag`, built over `decodeBE`, `decodeLE`, `encodeBE`,
  and `encodeLE` from `Millipede.Lib.Bytes`;
- framing and scanning combinators `within`, `framed`, `lengthPrefixed`, `fmtLengthPrefixed`,
  `takeWhile`, `splitByte`, `takeLine`, `allSat`, `sepByTail`, and `sepBy`.

The module proves format lengths, round trips, ranges, and success or failure characterisations,
including `be2_encode` through `le8_encode`, `u32BE_encode`, `u64BE_encode`, `tag_append`,
`take_append`, `within_some`, `framed_append`, `lengthPrefixed_fmt`, `takeWhile_append`,
`splitByte_append`, `takeLine_crlf`, `takeLine_lf`, and `allSat_iff`.

`Millipede.Lib.Codec` implements executable combinators over `Reader UInt8`,
`Writer (Labeled ℓ UInt8)`, and `StickyWriter UInt8` whose contracts state refinement against
`Millipede.Lib.Parser` over `r.bytes` and `w.bytes`:

- atomic readers `readU8`, `readBE2`, `readLE2`, `readBE4`, `readLE4`, `readBE8`, `readLE8`,
  `expectTag`, `stripLineEnd`, `readLengthPrefixed`, and `copyToSlice`, which leave the reader and
  output slice unchanged on `err ()`;
- scanners `findByte`, `allInRange`, and `readerEq`, which leave the reader unchanged;
- writers `writeU8`, `writeBE2`, `writeLE2`, `writeBE4`, `writeLE4`, `writeBE8`, `writeLE8`,
  `writeBytes`, and `writeLengthPrefixed`, polymorphic over `{ℓ : Secrecy}`, together with
  constant-time equality `ctEqMask` and `ctEq`, all checked under `mp.constantTime true`;
- sticky writers `stickyBE2`, `stickyLE2`, `stickyBE4`, `stickyLE4`, `stickyBE8`, `stickyLE8`,
  `stickyBytes`, `stickyLengthPrefixed`, and `stickyReader`.

The reader and sticky-writer combinators of `Millipede.Lib.Codec` are not checked under
`mp.constantTime true`, so constant-time callers cannot call them directly. The module also exports
slice, window, and `takeReader` bridge lemmas for refinement proofs, and
`Millipede/Tests/LibCodec.lean` tests both modules.

### Declarative binary codecs

The command `mp codec Name where …` in `Millipede/Meta/Codec.lean` declares a fixed binary record
structure `Name` together with its pure specification and verified reader and writer functions.
Each item is either a literal `tag` byte sequence or a typed field `name : kind`, where `kind` is
one of `u8`, `be2`, `le2`, `be4`, `le4`, `be8`, or `le8`, as in
`Millipede/Tests/Programs/MetaCodec.lean`:

```lean
public mp codec Header where
  tag #b"MP\x01\x00"
  kind : u8
  seq : be4
  len : le2
  ts : be8
```

The command defines the structure `Name`, its well-formedness predicate `Name.wf`, its fixed byte
length `Name.byteLen`, its pure parser and encoder `Name.parseSpec` and `Name.encodeSpec`, the
round-trip theorem `Name.parseSpec_encodeSpec`, and verified `Name.decode` and `Name.encode`
functions over `Reader UInt8` and `Writer UInt8`. A tactic block is refused in a `tag` item.

### Standard library modules

Beside the arenas, containers, byte-order fields, parsers and codecs, `Millipede/Lib/` provides
verified library modules written in Millipede:

- `Millipede/Lib/Crc32.lean` computes IEEE 802.3 CRC-32 over a generated table;
- `Millipede/Lib/BitReader.lean` provides LSB-first bit readers `BitBuf` and bit writers `BitOut`
  over byte readers and sticky writers;
- `Millipede/Lib/Fmt.lean` formats and parses canonical unsigned and signed 64-bit decimal and
  fixed-width lowercase hexadecimal values with `Codec.WireCodec` values;
- `Millipede/Lib/Utf8.lean` validates, decodes and encodes RFC 3629 UTF-8 over slices and readers;
- `Millipede/Lib/Path.lean` validates and joins normalized safe relative POSIX paths, rejecting
  absolute paths, trailing slashes, empty segments, NUL bytes and dot or dot-dot traversal;
- `Millipede/Lib/Sys.lean`, `Millipede/Lib/Io.lean`, `Millipede/Lib/BufIo.lean` and
  `Millipede/Lib/Args.lean` provide Linux system-call wrappers, `openat2` jailed filesystem
  helpers, socket and PTY helpers, buffered descriptor I/O, reusable `Io.StdioLoop` trace helpers
  and `/proc/self/cmdline` argument reading;
- `Millipede/Lib/Crypto/` provides constant-time implementations proved against pure RFC or FIPS
  specifications: ChaCha20-Poly1305 in `CtA.lean`, `Poly1305.lean`, `Aead.lean` and
  `AeadProof.lean`, BLAKE2s and HMAC/HKDF in `Blake2s.lean` and `Hkdf.lean`, X25519 in
  `Field25519.lean` and `X25519.lean`, SHA-256 in `Sha256.lean`, single-shot and streaming SHA-512
  with `feedSlice` and `hash3` in `Sha512.lean`, SHA-3 and incremental SHAKE via `ShakeState` in
  `Sha3.lean`, AES-256-CTR in `Aes.lean`, Ed25519 in `Ed25519.lean`, ML-KEM-768 in `MlKem.lean`,
  `MlKemNtt.lean` and `MlKemSpec.lean`, and ML-DSA-44/65/87 verification in `MlDsa.lean`.

## Types that carry facts

### Type indices

A parameter of a structure that no field's type names is a type index. An index distinguishes
types without changing their layout, and the elaborator erases it before the core term. Two types
are equal when their indices reduce to the same term, and a function generic over an index is
refused. An index lets a type carry a state, as in the following functions that open and close a
door:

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

Passing an open door where a closed one is expected is refused, and a declaration holds the indices
of its parameter types, so an importer's calls are checked too.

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
divide into a plain number. Millipede has no algebra of dimensions, so quantities of different
units are neither added nor compared, and no two quantities are multiplied. A plain number is given
a unit with `⟨n⟩`, and a quantity's word is read as `t.val`.

`Q.conv t` converts `t` to the unit its context expects, of the same dimension. From a coarse unit
to a fine one it multiplies by the exact factor, with the obligation that the product fits, and
from a fine unit to a coarse one it divides, rounding down. A conversion between scales that do not
divide each other, such as units of 1024 and of 1000 bytes, is refused.

### Ghost data and refinement types

A field of a `deriving Data` structure whose type is a proposition is ghost data, which states an
invariant of the other fields. It takes no space, no code is compiled for it, and a body never
reads or writes it:

```lean
structure Buf where
  data : Arr UInt64 16
  len : usize
  cap : usize
  capOk : cap ≤ 16
  lenOk : len ≤ cap
  deriving Data
```

Building a value of such a structure, or assigning a field that a proposition mentions, carries
the obligation that its propositions hold. Where a value is read, its propositions are facts for
the automation, so here the obligation `i < 16` follows from the precondition and the invariant:

```lean
mp def peek (b : &Buf) (i : usize) requires i < b.len : UInt64 := b.data[i]
```

A ghost field's proposition is decidable, because a write that rebuilds the structure tests it, so
a proposition named by a `def` has its own `Decidable` instance. A ghost field is also how a
structure keeps its sizes below `2 ^ 32`, since the bound that a precondition adds covers only the
sizes passed by value.

A refinement type is an `abbrev` of a Lean subtype of a Millipede type, such as
`abbrev NonZero := {d : UInt64 // d ≠ 0}`, laid out as its value, which a body reads as `d.val`. Its
proposition is an obligation where it is built and a fact where it is used, so this division needs
no further proof:

```lean
mp def divBy (x : UInt64) (d : NonZero) : UInt64 := x / d.val

mp def nonZero (x : UInt64) : Result Unit NonZero := if x == 0 then .err () else .ok ⟨x⟩
```

### Byte-order fields

A byte-order field holds a number in a fixed byte order. `Millipede/Lib/Bytes.lean` defines `BE2`,
`BE4` and `BE8`, big-endian numbers of two, four and eight bytes, and `LE2`, `LE4` and `LE8`, their
little-endian forms. Each is a structure of one field `bytes : Arr UInt8 w` whose order is a type
index, so a field costs only its bytes, and a field of one order passed where the other or a word is
expected is a type error.

`BE2.get x` reads the number a field holds and ensures `result = decodeBE x.bytes.toList` and
`result < 2^16`, and `BE2.of v` makes the field that holds `v`, with the obligation that `v` fits in
two bytes, and the other widths and orders have the same pair. Both are inline, so a use costs a
few shifts and no call. A field is written whole, as `h.totalLen := BE2.of v`.

### Bitfields and flag sets

The command `mp bitfield T : C where f : w …` declares a structure `T` of one field `bits` of type
`C`, which is `UInt8` or `UInt64`. Its fields of `w` bits each are listed from the most significant
bit down and must cover the whole word, so reserved bits are a named field. A control byte is
declared so in `Millipede/Tests/MetaTypes.lean`:

```lean
mp bitfield Ctl : UInt8 where
  enable : 1
  mode : 3
  level : 4
```

For each field `f` the command makes the model `T.f : T → Nat`, the inline getter `T.getF`, which
ensures `result = x.f`, and the inline setter `T.setF`, which requires that the value fits in `w`
bits and ensures that `f` reads back the value and every other field reads as before, so a caller's
proof never reasons about bits.

The command `mp flags S : E` declares `S`, a set of the constructors of the enum `E`, which has at
most 64 constructors without fields and derives `DecidableEq` and `Data`. Each constructor is the
bit of its position, and `S.single`, `S.insert`, `S.erase`, `S.contains`, `S.union` and `S.inter`
are inline functions whose contracts speak of the model `Flags.model s e : Bool`. The empty set is
the literal `⟨0⟩`. For an enum `Perm` of the constructors `read`, `write` and `exec`,
`mp flags Perms : Perm` declares a set type, and the contract of `Perms.insert s Perm.read` says
that its result holds `read` and exactly the other constructors that `s` holds.

### Tables

The command `mp table t : Arr T N := spec` declares a table of 1 to 65536 entries of type `UInt8` or
`UInt64`, which Lean's kernel computes when the module is elaborated, so the specification's
iteration must be structural, as with `Nat.repeat`. It defines the Lean constant `t` with the value
`spec`, the theorem `t.get : t[i] = f i` when `spec` is `Arr.ofFn f`, and the function `t.make ()`,
which builds the table from literals and ensures `result = t`. A program has no read-only data, so
it makes the table once and lends it to a function that requires it to be the table, as the CRC-32
of `Millipede/Lib/Crc32.lean` does, whose proof cites `crcTab.get` and never reasons about the
entries:

```lean
mp table crcTab : Arr UInt64 256 := Arr.ofFn crcStep

public mp def crc32 (tab : &(Arr UInt64 256)) (s : &[UInt8]) (init : UInt64)
    requires tab = crcTab ∧ s.len ≤ crcMax
    ensures result = (crcFold init.toUInt64 s.toList).toNat : UInt64 := do
  let mut c := init
  for i in 0...<min s.len crcMax do
    let low := (c &&& 255).toUInt8
    c := tab[low ^^^ s[i]] ^^^ (c >>> 8)
  c
```

## Generic functions and structures

### Generic functions

A function may be generic over types and sizes, which are declared as Lean section variables,
`variable {T : Type}` or `variable {n : Nat}`, and a function is generic over the variables its
signature names:

```lean
variable {T : Type}
variable {n : Nat}

mp def fill (a : &mut (Arr T n)) (x : T) : Unit := do
  for i in 0...<n do
    a[i] := x
```

A generic function is checked once, and its theorems are proved once as Lean statements over its
variables, without the interval analysis. A call supplies the variables by matching the parameter
types against the arguments' types, as `fill (&mut r.words) 7` does at `UInt64` and 4, and a
caller's proofs cite the generic theorems at those values. A type variable stands for a type that
is not linear and holds no reference, slice or `usize`, and a call at another type is refused. A
generic function has no `cost` clause, because its cost is a function of its variables.

Each call is of an instance, the function at particular values of its variables, and a generic
function may call another at its own variables. The link collects the instances the units call, and
those that the instances call in turn, and compiles each once, in the unit of the defining module,
under a symbol made of the function's symbol and its arguments. The declaration of a generic
function holds no body, so an edit of a generic body that keeps the declaration rebuilds no
importer.

### Generic structures

A structure or enum may have type and size parameters, which the types of its fields name:

```lean
structure Stack (T : Type) (n : Nat) where
  data : Arr T n
  len : usize
  fits : len ≤ n ∧ n ≤ sizeMax
  deriving Data
```

Its layout follows its fields at the arguments, so `Stack UInt64 32` holds an array of 32 words. A
parameter that no field's type names is a type index, and a field whose type names a parameter of
any other kind is refused. `Stack` holds a `usize`, so it is not itself a type argument, while a
structure that counts its elements with a word is one.

### Views lent to instances

A generic function may take slices, writers and readers whose elements are of a type variable,
which a call binds through the elements of the view it lends, as `putArr` of
`Examples/Features/CodecA.lean` lends its writer and all of its array to `putAll`:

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

The library in `Millipede/Lib/` holds five generic containers. Each keeps its elements in arrays
and has a model that every contract of its operations speaks of, so a caller's proofs are about
lists and finite maps and never about slots. The operations are generic functions in the namespace
`Millipede.Lib`:

- `Vec T n` holds at most `n` elements in order, with the model `v.toList` and the operations
  `Vec.len`, `get`, `set`, `push`, `pop`, `clear`, `truncate`, `swapRemove`, `insertAt` and
  `removeAt`;
- `Ring T n` is a queue of at most `n` elements, with the model `r.toList` and the operations
  `Ring.len`, `get`, `peekFront`, `pushBack`, `popFront` and `clear`;
- `SortedVec T n` holds entries `Keyed T` of a word key and a value in key order, equal keys in
  order of insertion, with the operations `SortedVec.len`, `get`, `upperBound`, `find`, `insert`,
  `remove`, `popFirst` and `clear`;
- `Map V n` maps word keys to values in `n` slots by open addressing, with the model
  `m.get k : Option V` and `m.size`, and the operations `Map.contains`, `Map.find`, `Map.insert`,
  `Map.update`, `Map.remove` and `Map.clear`;
- `Links n` threads a list of distinct slots among `n` through two arrays, with the model
  `l.toList` and the invariant `l.Inv`, which each operation requires and ensures, and the
  operations `Links.pushBack`, `pushFront`, `insertAfter`, `unlink`, `popFront`, `front` and
  `clear`.

An operation that stores a value takes it as `&T`, because a value wider than a word is not passed
by value. `Vec`, `Ring` and `SortedVec`
count their elements with a word, so each is a type argument and they nest, as
`Vec (Vec UInt8 4) 3` does. A program's `init` empties each container of its root with `clear`,
because a proof of `init` assumes nothing of the root it is given.

A loop over a container is a counted loop with a constant bound that breaks when the container is
empty, and its proof needs an invariant written at the loop. `Map` removes an entry by marking its
slot removed, so a map that has seen many removals probes further, up to `n` slots, until
`Map.clear` resets it.

## Effects

### Externs

An extern is a function implemented outside the program. `mp extern c "sym" f` declares the C
function `sym` as `f`, and `mp extern syscall n f` the Linux system call of number `n`. The
parameters of an extern are scalars and byte slices, `&[UInt8]` and `&mut [UInt8]`, and its
result is a scalar or `Unit`. The clauses, each optional, follow the parameters in
this order: `effects [c, …]`, then for a C function `stack S` and `cost N`, then `ensures Q`:

```lean
mp extern c "mp_readbyte" readByte (fd : UInt64) stack 32 cost 64 ensures result ≤ 256 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64
```

`stack S` is the number of stack bytes the C function uses besides its return address, and
`cost N` the number of instructions of one call, each a number known before the program runs. Both
are trusted and listed in the ledger, and two declarations of one C symbol state the same bounds. A
function that reaches a C function that does not declare both has no bound on cost and stack.

A call of an extern is one event of the world, which records the extern's name, `.cfn "sym"` or
`.syscall n`, its argument words, the bytes it reads and writes, and its answer, and the world is
the list of events so far. The answer comes from an oracle, which stands for everything outside the
program, and a theorem about a program holds for every oracle. `exit` and `exit_group` end the
process.

A byte slice crosses the call as the word of its address and the word of its length, so a
program reads and writes a buffer at a time with the system calls themselves:

```lean
mp extern syscall 0 fdRead (fd : UInt64) (buf : &mut [UInt8]) : Int64
mp extern syscall 1 fdWrite (fd : UInt64) (data : &[UInt8]) : Int64
```

`let n := fdRead 0 (&mut block[0...<4096])` reads at most 4096 bytes into `block` and returns the count or, on error, the negated error number, so a program tests `n < 0` before calling `n.toUsize`. The event records the bytes of each shared slice a system call passes and of every slice a C function passes, and an exclusive slice afterwards holds the answer's bytes from its front and its old bytes past them. A system call passes only the slices that `SyscallSpec.linux` lists for it, as address then length: `read`, `write`, `connect`, `sendto`, and `bind`. Because a count or descriptor comes from the oracle, a program compares a count with the slice's length before using it.

`Millipede/Lib/Sys.lean` declares these externs answering `Int64`, such as `fdRead`, alongside `sysSocket`, `sysBind`, `sysSendTo`, `recvFrom`, and `sysExit`, which answer a word or size where errors are at least `2^63`. It also declares C wrappers in `scripts/examples/sys.c` for system calls whose arguments a slice does not give, together with linear `Result Int64` helpers for sockets, polling and monotonic clocks, `openat2` jailed directory operations such as `tryOpenBeneath` and `tryLstatBeneath`, and PTY management such as `tryOpenPtyMaster` and `tryForkExecPty`. `Millipede/Lib/Io.lean` writes a slice, reads a block, buffers bytes and provides reusable `Io.StdioLoop` trace helpers, `Millipede/Lib/BufIo.lean` provides 4096-byte descriptor buffers, and `Millipede/Lib/Args.lean` reads `/proc/self/cmdline`.

The clause `ensures Q` states a contract of the extern over its parameters and its `result`, which
is a word, an `Int64`, a byte or `Unit`. The oracle may answer anything, so the contract is an assumption about
the world, `f.Assumption`, that an event of `f` answers as `Q` says, and a caller's proof reads `Q`
only where the call's event meets it. A program's `p.Assumed` is the conjunction of the assumptions
of the externs whose classes the effect sets of its `init` and `step` cover, and its theorems about
traces assume that the oracle meets it.

### Effectful functions

A function that calls an extern, directly or through a callee, is effectful. In a function that has
a normal form, a call of an effectful function is a statement of its own, `let x := g …` or a call
of a `Unit` function, and a call nested in an expression is refused.

An effectful function without an `ensures` clause has no normal form and the contract `True`, and
`mp def` tries to prove its safety on the core term against every oracle. Such a function ignores
loop `invariant` clauses, so `mp prove` gives `vcgen` the invariant as a term, and it may not use an
accessor with a precondition, which only the normal form tests.

An effectful function with an `ensures` clause states a trace contract, and its normal form
`f ctx world xs` takes the run's context and the world before the call and gives the world after it
as its last result. Its postcondition may name `trace`, the events before the call,
`events`, the events the call appends, and `width`, the width of a machine word. In a proof, each
call of an extern reads as one event through the theorem `e.triple` that `mp extern` proves, and
each call of an effectful function reads through the callee's trace contract, so such a callee
states one, even if only `ensures True`:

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

### Temporal properties and monitors

The namespace `Trace` holds predicates on lists of events for contracts to use. `Trace.Always p`
says that every event meets `p`, `Trace.Eventually p` that some event does, and `Trace.Until p q`
that some event meets `q` and every event before the first such meets `p`. `Trace.Calls name` holds
of an event that calls the extern `name`, and `Trace.PrefixClosed P` says that `P` holds of every
prefix of a trace it holds of, as `Always` does, which is what lets the headline theorem carry a
property to the machine's traces. `Previously`, `Since` and `Historically` read a trace from its
end, and `simp` lemmas take `Always` and `Eventually` apart over `[]`, `::` and `++`.

A protocol is a `Trace.Monitor σ`, a deterministic automaton with a state `start` and a function
`step : σ → Event → Option σ` that gives `none` where the protocol forbids the event. `m.run s
events` is the state after the events from `s`, and `m.Accepts trace`, which is closed under
prefixes, says that the monitor forbids none of the trace's events. A program conforms to a monitor,
`m.Conforms view root trace`, when the monitor's state after the trace so far is a function of the
root, so the state costs nothing at run time:

```lean
@[expose] public def protocol : Trace.Monitor Phase where
  start := .greeting 3
  step phase e :=
    if e.call.name = readName then phase.read (e.answer.result % 2 ^ 64)
    else if e.call.name = writeName then phase.write
    else if e.call.name = .syscall 60 ∧ phase = .closed then some .closed
    else none
```

A function's contract states the monitor's run over the events of a call, as `wgInit` and `wgStep`
of `Millipede/Examples/Wg/Wg.lean` do against `protocol` of `Millipede/Examples/Wg/WgProto.lean`.
For an effectful function the automation runs the tactic `monitor_step` on each goal before
`grind`, which rewrites a run over known events into one step per event and unfolds the step of a
constant monitor, so such a contract is proved once the functions the monitor reads of the root are
given to `grind`, for example with `attribute [local grind =] … in` before the definition.

### Two-party protocols

A conversation between two programs can be written once, as a global monitor over messages, and
each program's monitor derived from it. A `Trace.Msg α` is a direction, `toServer` or `toClient`,
and a payload; `Trace.Chunk` is the payload of a byte stream, a byte, the end of a party's input
`eof`, or the close of its output `close`, which are different events. A port,
`Event → Option (List (Trace.Port α))`, says what each of a party's events is in the conversation: a
list of payloads it sends or receives, or `none` for an event that has no place in it.
`global.project port .server` is the server's monitor: it reads each of the server's events through
the port as the messages the server sends and receives, and runs the global monitor over them.
`Monitor.project_coupled` of `Millipede/Meta/TwoParty.lean` then says that two traces conforming to
the two projections agree: the data each party sends and receives merge into one transcript the
global monitor accepts. It needs three conditions:
- `OneSpeaker`: in each state of the global monitor only one party may send data;
- `EndsFinal`: no data passes after the end of a stream;
- `InOrder`: each party's reads are a prefix of the other's writes, which a pipe or a TCP stream
  gives.

`Examples/Ssh/Theorems.lean` applies this coupling in `ssh_session_coupled` to `sshServer` and
`sshClient` over `sshGlobalFull`, while `Examples/Wg/WgCoupling.lean` proves `wg_session_coupled`
for two `wg` endpoints over a reordering and dropping UDP channel without `InOrder`. The
`Monitor.project_coupled` theorem couples data only and does not include stream ends, and more than
two parties are not supported.

### Effect sets

A function's effect set, which its declaration publishes, is the classes of the externs it
reaches. A class is a dotted name that covers each class whose name it begins, so `stdio` covers
`stdio.out`. An extern declares its classes with `effects [c, …]`, or has the class of its own
name. A function may declare its effect set with the same clause, and a call outside it is then
refused:

```
`Millipede.TestCaps.quiet` calls `Millipede.TestCaps.greet`, of effect `stdio.out`, which is
outside the effect set [net] that `Millipede.TestCaps.quiet` declares
```

A function that reaches no extern has the empty effect set, whatever it declares, and
`Core.Fn.meaning_appendsOnly` proves that no function adds an event of a class outside its effect
set to the trace.

### Capability tokens

An extern that declares its classes is gated, and a function calls it only when it holds a
capability token whose class covers each of them. A token has the type `Cap c` for a class written
as a string, such as `Cap "stdio.out"`, and a function holds one by taking a parameter of type
`Cap c` or `&Cap c`. A body never builds a token, but `mp program` grants `init` and `step` the
tokens they take, and `Cap.narrow t` derives a token of a narrower class from a token `t` held. A
token is linear, so one held by value is passed on, or dropped with `let ⟨_⟩ := t`, exactly once.
In `Millipede/Tests/MetaEffect.lean`, whose externs `putByte` and `getByte` declare `stdio.out`
and `stdio.in`, `greet` narrows a `stdio` token to `stdio.out` for `say` and drops it:

```lean
mp def stdoutOf (io : &Cap "stdio") : Cap "stdio.out" := Cap.narrow io

public mp def greet (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  say (&out) 104
  say (&out) 105
  let ⟨_⟩ := out
```

The elaborator erases tokens before the core term and the normal form, so a token costs nothing at
run time and does not change a calling convention. A token is not kept in a structure, an array, a
pair or an enum, or behind `&mut`, and a call of a gated extern without a token is refused.

### Event budgets

An event budget bounds the events of one class that one call appends. Every function publishes a
budget for each class it can make an event of, inferred from its body with each callee's budgets,
so a loop multiplies its body's events by its bound and an `if` takes the larger branch. A budget
of `stdio` counts the events of `stdio.out` and of `stdio.in`. The clause `events [c ≤ n, …]`
declares budgets of at least the inferred ones, so an edit of the body that stays within them
changes nothing an importer reads. Here `line` calls `hexOut` eight times after a branch that may
write once:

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

A declared budget below the inferred one is refused. `f.budgets` lists a function's budgets, which
`mp def` proves as `f.events_le`, and the link bounds the events of each class in one reactor step
by the larger budget of `init` and `step`, which the headline theorem carries to the machine. A
generic function that reaches the world has no budget, so its callers publish none and refuse an
`events` clause. `mp program` checks across its units that any two declarations of one extern agree
on their event-budget classes and C bounds, and refuses a conflict, as tested in
`Millipede/Tests/Programs/CrossExtern.lean`.

## Failure atomicity

A function marked `atomic`, as in `mp def atomic f …`, leaves each of its exclusive parameters as
it was when it returns `err`. The mark adds to `f.Post` the clause `∀ e, result = err e → p' = p`
for each exclusive parameter `p`, which `mp def` proves as `f.atomic`, so the `ensures` clause
needs no frame condition on `err`. `Map.remove` of `Lib/Map.lean` tests the table before it writes:

```lean
mp def atomic Map.remove (m : &mut (Map V n)) (k : UInt64)
    ensures (result = ok () → (∀ x, m'.get x = if x = k then none else m.get x) ∧
        m'.size + 1 = m.size) ∧ (result = err () → m.get k = none) : Result Unit Unit := do
  let i := Map.probe (&m) k
  let c : usize := n
  if i < c then
    if m.tags[i] == 1 then
      m.tags[i] := 2
      return ok ()
  return err ()
```

A check refuses a body in which a write of an exclusive parameter may be followed by a return of
`err`, naming both. Lending the parameter to an atomic callee counts as a write only on the
callee's `ok` path, so a `match` that returns the callee's `err` unchanged is accepted. When the
automation fails, `mp prove f` proves the whole postcondition, the clause included.

An atomic function returns a `Result` and has an exclusive parameter, including `&mut Reader`,
`&mut Writer` and `&mut StickyWriter` parameters as well as exclusive references and slices. An
exclusive slice parameter `s` is kept in the sense `s' = s.toVector`. A cut `&mut a[lo...<hi]`, a
field `&mut r.f` or a nested field of an exclusive parameter lent to an atomic callee leaves the
whole parameter unchanged when the callee fails, as in `aeadOpen` of
`Millipede/Lib/Crypto/Aead.lean`, where a forged tag leaves the output buffer as it was. The
automation hands `grind` the structure extensionality rules of the parameter's record types so
rebuilt records match the original parameter. `Map.insert`, `Map.update` and `Map.remove` of the
containers, and the reader combinators of `Millipede/Lib/Codec.lean`, are atomic. A function that
calls an extern may be atomic, and its clause then speaks only of the memory it is lent, since the
events before the `err` stay in the trace. A generic function may be atomic when it calls no
extern.

## Guarded places

A guarded place is one whose value changes only along a relation that its type declares, such as
a counter that only rises or a connection that moves along a state diagram. A function lent such a
place by `&mut` publishes `f.keeps`, that the place's final value is related to its first, proved
from its callees' with no invariant written, so a fact that the relation keeps holds across any
number of calls and reactor steps.

### Guards

A guard is declared in the module of its type, after the type, by one of these forms:

- `mp guard T ops [f, g] rel R` declares that a structure `T` changes only through the functions
  `f` and `g`, defined before it in the same module, each lent a `T` by `&mut`, calling no extern,
  and with a contract that implies the relation `R`;
- `mp guard T step P` declares that a place of the enum `T` moves by assignment only along the
  transition relation `P`;
- `mp guard T once` declares that the enum `T`, whose first constructor has no payload, is a cell
  that an assignment fills once;
- `mp guard T` and `mp guard T frozen [x, y]` declare a structure related field by field, each
  field of a guarded type by that type's guard, and the frozen fields `x` and `y` by equality.

A field's relation is the guard of its type, so two fields of one type cannot carry two relations,
and an array of a guarded type relates its elements one by one. `Lib/Mono.lean` gives the counter
`Mono`, a structure of one word `val` that only rises, and the budget `Budget`, which only falls:

```lean
mp guard Mono ops [Mono.incr, Mono.raise] rel fun a b => a.val.toNat ≤ b.val.toNat
```

A function lent a `Mono` therefore publishes that the counter did not fall, so an identifier taken
from it before an increment is below every later value of it. An enum with a transition relation
states the moves of a state machine, as in `Millipede/Tests/MetaRelation.lean`, which guards `Door`
with `Door.Step` and the structure `Room` that holds it:

```lean
mp guard Door step Door.Step

mp guard Room
```

### What a guard checks

The checks apply to the places a function reaches through an `&mut` parameter, and its own locals
are built freely. A place inside a type with operations is written only by those operations, and a
place that holds guarded data is never written whole. An assignment to an enum place with a
transition relation carries the obligation that the relation allows the move, which the automation
proves in the arm of a `match` that fixed the old value, so `| .established => c.state := .finWait`
is proved while the same assignment outside such an arm is not. A place that holds guarded data is
lent on only to an operation of its guard, to a function that publishes `keeps` for it, or to one
that writes a frozen field.

Any function may write a frozen field, and its declaration publishes the write, so a caller
inherits it from its callees. `mp program` refuses a `step` that writes a frozen field, so a frozen
field of the root holds what `init` set for the whole run.

When the root's type is guarded, `mp program p` states `p.StepKeeps`, that a step relates the root
before it to the root after it, and proves it as `p.step_keeps`. The theorem `Runs.recall` carries
any predicate that the relation keeps from one step to every later one, whatever the world answers,
so a program whose root has a guarded or frozen field proves persistence across steps in a few
lines, as `ticker` of `Millipede/Tests/MetaRelation.lean` does. The relation of an effectful
function is part of its postcondition too, so a proof about a program's trace reads it without
unfolding the step.

### Limits of guards

The proof of `keeps` carries the callees' postconditions across a join of branches, but around a loop
it carries only the relation and the loop's `invariant` clause, so a precondition of a call in a loop
without a clause must follow from the relation or the arguments. A
function that carries a local of the same type as a lent guarded place through a loop or a join
publishes no `keeps`, and neither does a generic function that calls an extern, so a guarded place
is never lent to one. A call that lends an element of an array and another place at once is not
covered, and there is no generic write-once cell, because a guard is declared per type.

## Labels and constant time

### Labels

A label says who may learn a value. A value of type `Labeled ℓ T` is a `T` with the label `ℓ`,
which is `T` itself to Lean and to the core term, so a label costs nothing. A lattice of labels is
a Lean type with an instance of `LabelLattice`, which gives an order, a join and a least label, and
a type without a label has the least one. The library gives `Secrecy`, with the labels `public` and
`secret` and the abbreviations `Secret T` and `Public T`, and `Trust`, an integrity lattice of
`trusted` and `untrusted`.

`mp def` reads the labels written on parameters, results, `let`s, structure fields and externs, and
refuses a flow of information to a lower label. A structure may mark individual fields `Secret`, as
the key structures of `Millipede/Examples/Ssh/` and `Millipede/Examples/Wg/` do for secret byte
arrays while keeping public headers unlabelled. Any other variable takes the join of everything
assigned to it and of the conditions under which it is assigned, so `let mut acc := 0` becomes
secret when a secret is folded into it. A `return`, `break` or `continue` under a secret condition raises the label of
everything after it, and a call that reaches the world is refused under a secret condition, because
its event shows that the call was made. The labels of one function come from one lattice, a label
on a type ascription is refused, and an extern's labels are trusted as its contract is. A refusal
names the flow:

```
in `Millipede.Examples.Ct.sendKey`, argument 1 of `Millipede.Examples.Ct.netSend` has the label
`Secrecy.secret`, which does not flow to `Secrecy.public`
```

### Releases

`declassify e` gives `e` at the least label of a secrecy lattice, and `endorse e` gives `e` at the
least label of an integrity lattice, and each refuses the other kind. When a lattice names a class
of capability, a release takes a token of that class first, as `declassify t e`. `reveal` of
`Millipede/Tests/MetaLabels.lean` releases a single secret word:

```lean
mp def reveal (k : Secret UInt64) : UInt64 := declassify (mix k 1)
```

A function that releases is trusted, because its body is not checked over the core term, though
its callers check its published labels. A program therefore keeps its releases in small functions.

### Label variables

A function may be generic over labels. A label variable is a section variable of a lattice,
`variable {ℓ : Secrecy}`, which the signature names, and a call instantiates it as the join of the
labels of the arguments at the parameters that name it. A label variable flows only to a label that
names it, since it may be secret. The helpers of `Millipede/Lib/Crypto/CtA.lean` give a public
result from public arguments and a secret one from a secret argument:

```lean
variable {ℓ : Secrecy}

public mp def ctIsZero (x : Labeled ℓ UInt64) ensures result = if x = 0 then 2 ^ 64 - 1 else 0 :
    Labeled ℓ UInt64 :=
  ((x ||| (0 -% x)) >>> 63) -% 1

public mp def ctEqBytes (a b : &[Labeled ℓ UInt8]) : Labeled ℓ UInt64 := do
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
each declaration, so a constant-time function calls those of other modules.

A slice's length is public whatever its elements' label, as a packet's length is on the wire, so
`ctEqBytes` branches on `a.len`. A slice is cut only at public bounds, so a length computed from a
secret is released first, in a small function of its own as every release is:

```lean
mp def publicCount (n : Secret usize) : usize := declassify n

mp def clipped (a : &[Secret UInt8]) (n : Secret usize) : Secret UInt64 := do
  let m := publicCount n
  if m ≤ a.len then
    return sumAll (&a[0...<m])
  0
```

Core's label check sees every slice's length as public because the type check keeps every array at
its declared length, so a slice of a slice parameter, a local array or an array behind a reference
passes freely to a slice parameter when cut at public bounds. Code that tracks a secret length
without releasing it carries a fixed-capacity array together with a secret `usize` count rather
than a slice.

### What is proved

The compile checks the labels again over the core term, each function against the labels its
callees publish, and `Millipede.LabelSound.statement` proves that what this check accepts does not
leak. Two runs whose public arguments agree and whose slice arguments have the same
lengths, from worlds that agree on public events and against oracles that agree on public calls,
give the same public events, result and final values, and the headline theorem carries this to the
machine's traces. A function generic over `n` label variables is checked once for each of the
`2 ^ n` instantiations.

In constant-time mode, `Millipede.CtSound.ctCheck_sound` in `Millipede/Compile/CtSound.lean` proves
that any Core function accepted by Core's constant-time, type and borrow checks produces identical
leakage traces `Fn.leak` on secret-equivalent inputs, tested in `Millipede/Tests/CtSound.lean` and
`Millipede/Tests/MetaLabels.lean`, and `Millipede.LowerCt.lowerFn_ct_sound` in
`Millipede/Compile/LowerCt.lean` carries leakage-trace noninterference through `lower` to Flat on
64-bit targets. Carrying leakage-trace preservation from Flat through `linearize` and the backend
to machine code remains open.

## Programs and building

### Programs

A program is declared with `mp program`, which names it, the modules whose units it links, the type
of the root, the functions `init` and `step`, an optional trace invariant `trace T`, and a required
invariant of the root. The clause `units [A, B]` is left out when every function comes from the
current module:

```lean
mp program multi units [Millipede.Examples.Features.MultiA, Millipede.Examples.Features.MultiB]
  (root : MultiRoot) init multiInit step multiStep invariant fun _ => True
```

The units are linked in the order listed, then the current module, which ends with `mp unit`, and
a function may call only functions of units before its own. `init` and `step` each
have the signature `(&mut R) → Unit` for the root type `R`, besides any capability tokens they take.
The root lives in the stack frame of the executable's entry function for the whole run, and every
other value in the frame of a call. The root starts as zero bytes, so the link refuses a root type
that has no value whose bytes are all zero. The program ends when it makes the `exit` system call.

`mp program` defines `p.Invariant`, the invariant as a predicate on the root. When neither `init`
nor `step` is effectful it also states `p.InitEstablishes` and `p.StepPreserves`, that `init`
establishes the invariant and every call of `step` preserves it, which the programmer may prove as
Lean theorems, though building does not require them. The command `mp obligations p` then assembles
`p.sources` and `p.sourceObligations_of` from the program's proved unit bridges and invariants,
discharging `Link.SourceObligations` directly into the headline theorem, as demonstrated in
`Millipede/Tests/Programs/HeadlineBridge.lean`.

The clause `trace T` states an invariant `T : R → List Event → Prop` of the root and the trace so
far, for a program whose `init` and `step` are both effectful. It defines `p.TraceObligations`,
that `init` establishes `T` from the empty trace, that `step` preserves it, and that it gives
`step`'s precondition, each from the contracts of `init` and `step` and under `p.Assumed`, which
the programmer proves as a Lean theorem. `Link.Headline.Holds.prefixTraces_of_invariant` carries a
property that `T` gives, closed under prefixes, to the machine's traces. `wg_conforms` of
`Millipede/Examples/Wg/Wg.lean`, `gzip_encodes` and `gunzip_decodes` of
`Millipede/Examples/Gzip/GzipTool.lean`, `lz4c_encodes` and `lz4d_decodes` of
`Millipede/Examples/Lz4/Lz4.lean`, and `sshServer_headline_invariant` of
`Millipede/Examples/Ssh/Theorems.lean` prove trace conformance of compiled programs this way.

### Building

A program is linked by a separate Lean file that is not a module, so that it sees the objects that
modules hold privately. It imports the program's module, defines and proves nothing, and runs these
commands:

- `mp emit M "path.o"` writes the object of the imported module `M`, and `mp emit "path.o"` in a
  module writes that module's own object;
- `mp build p "path"` links the program `p` and writes the executable at `path`, with its entry's
  object at `path.entry.o`, each instance's object at `path.inst<i>.o` and its ledger at
  `path.ledger`;
- `mp build p "path" c ["sys.o"]` links the C objects named, which are ELF relocatable files,
  before the program's units.

The examples are linked this way by `scripts/test-examples.sh`:

```lean
import Millipede.Examples.Wg.Wg
mp build Millipede.Examples.Wg.wg "out/wg.run" c ["sys.o"]
```

A module whose theorems are not all proved compiles with a warning that names the functions left,
and `mp build` refuses its unit unless given `unproved`, as in `mp build p "path" unproved`, which
builds an executable that no theorem covers.

Within each function, the backend runs constant folding, loop unrolling, frame store-load
forwarding, copy propagation, dead-store elimination, peephole and dead-definition elimination,
loop-invariant code motion, target-specific scaled indexing or strength reduction, and 32-bit
rotate fusion. `set_option mp.optReport true` before `mp unit` reports, for each function on the
first target, the Lin instruction counts after each optimiser pass, after register allocation, and
after instruction selection.

The ledger has one entry per line, so two ledgers compare with `diff`. It lists the C functions the
program can call with their declared cost and stack, the stack bound, the bound on the instructions
of one step, the trusted models with the tests that back them, the assumptions about the loader,
and each extern contract the program assumes. It names no theorem, because `mp build` checks no
proof of the headline.

### Targets

The compiler builds for six targets from the same modules, named `x86_64-linux`, `aarch64-linux`,
`riscv64-linux`, `riscv32-linux`, `arm64-macos` and `x86_64-windows`. `riscv32-linux` has a 32-bit
word, and the other five have 64-bit words. The commands `mp unit`, `mp emit` and `mp build` work
for x86-64 Linux unless told otherwise. A module lists its targets with
`set_option mp.targets "x86_64-linux aarch64-linux"` before `mp unit`, which compiles it once per
target, so every module of a program lists the targets the program is built for. A build names its
target with a clause, as in `mp build p "path" target "aarch64-linux"`, and refuses a module that
was not compiled for it, and `mp emit` writes the object of the first listed target. All six
targets are covered by both the headline theorem and its C-calling form, resting only on Lean's
three standard axioms with no `bv_decide` uses:

- `x86_64-linux`, `aarch64-linux`, `riscv64-linux` and `riscv32-linux` make raw Linux system calls,
  prove `x64_headline`, `a64_headline`, `rv64_headline` and `rv32_headline` together with their
  C-calling forms, and run on the host or under qemu against hardware and differential ISA tests.
- `arm64-macos` makes its system calls through libSystem, proves `a64_macos_headline` and
  `a64_macos_cheadline`, and checks its Mach-O objects and executables with LLVM tools.
- `x86_64-windows` makes its system calls through kernel32, proves `x64_windows_headline` under
  `X64.WindowsIO` together with `x64_windows_cheadline`, and runs its PE executables under wine.
  On macOS and Windows a system call that the system's table of functions lacks is refused.

The code differs too. On x86-64 an element of an array or slice at a variable index, of 1, 2, 4
or 8 bytes, is read in one instruction or written in one instruction when its word sits in a
register, on AArch64 one instruction reads or writes it when there is no extra offset and the scale
matches the element size or is zero, and RISC-V computes the element's address first.

The headline theorem covers a program only when each of its modules defines either generic
functions alone or no generic function. A trace names a system call by its x86-64 Linux number on
every target, so a trace means the same everywhere.

### Calls between C and Millipede

C calls a public Millipede function through its symbol, which is the function's Lean name. Every
function of a unit follows the target's C calling convention for its signature, so C declares it
under that symbol, as `scripts/examples/harness.c` declares a reader parser:

```c
struct window { uint64_t lo; uint64_t hi; };
extern uint64_t reader_number(const uint8_t *data, uint64_t len, struct window *w)
    __asm__("Millipede.Examples.Reader.number");
```

A word, byte, `Bool` or size is one argument, a reference is a pointer, a slice is a pointer and a
length, a reader or a writer is its slice followed by a pointer to its window, and a sticky writer
adds a pointer to its flag. A structure is laid out as C lays it out, and a `Result` is a tag word,
0 for `ok` and 1 for `err`, followed by its payload. A result of one or two words comes back in
registers. A wider result goes through a hidden pointer that the caller passes as each C convention
says, as the first argument on x86-64, which the callee also gives back, as the first argument on
RISC-V, and in `x8` on AArch64.

The headline theorem's form for programs that call C is proved for all six targets:
`Link.Headline.CStatement` for the four Linux targets, `A64.macosCStatement` for arm64 macOS, and
`X64.windowsCStatement` for x86-64 Windows. Each models a call of C as one machine step that makes
one extern call, so the C code is trusted to follow its convention and the theorem says nothing of
its instructions. The link refuses a C function that no object defines. `scripts/test-abi.sh` runs
calls in both directions against C compiled by gcc or clang on the Linux targets.

## Resource bounds

Every function's declaration bounds the instructions of one call and the stack bytes it uses,
callees included. The bounds are meant to rule out denial of service, so they are loose and stable
under small edits.

### Costs

Two costs are computed for each function. The first is `f.cost`, a bound on one call under the
elaborator's model of the core term, which charges each node a fixed number of instructions. The
clause `cost N` declares it, and a number below the bound inferred from the body and the callees'
`f.cost` is refused with a message that gives both. Without the clause, `f.cost` is the inferred
bound rounded up to the next power of two from 64, and `f.cost_le` is its check.

The second is the cost in the declaration, which the headline theorem uses and which `mp unit`
computes from each function's machine code, apart from the `cost` clause. It grows with the length
of the code and with the iterations its loops may make, and it charges each callee's declared cost
once for each call the code can make, so costs add along a chain of calls and multiply only where a
loop calls a function. It is rounded up to a power of two, and the compile refuses a function whose
code is longer than the model allows for one pass over its body. A declared stack bound is the
function's frame plus the largest declared stack of its callees, without rounding.

A function whose loops run over a slice parameter, a subslice cut from a slice or array, a reader's
`restSlice`, `takeSlice` or `takeReader`, or up to `min e N` for an argument `e`, also declares a
cost linear in the sizes
of its arguments, where a size is a scalar's number or an array's or slice's length. A call whose
arguments have static bounds, such as a literal, a constant or a slice cut to a literal length,
charges the callee its cost at those bounds when that is less than its declared cost, which reaches
one level of calls. `crc32` of `Millipede/Lib/Crc32.lean` declares `2^27` instructions and `4096 + 2048 * len` in the
length of its slice, so `crcOf` of `Millipede/Tests/Programs/CostCalls.lean`, which passes it 64
bytes, is charged `2048 * 66` for the call and stays within `2^27`:

```lean
mp def crcOf (buf : &(Arr UInt8 65536)) : UInt64 := do
  let tab := Lib.crcTab.make ()
  Lib.crc32 (&tab) (&buf[0...<64]) 0xFFFFFFFF
```

A loop over the elements of a slice has `sizeMax` as its static `f.cost` bound, while the linear
cost in the declaration keeps the symbolic length of the slice, or of the base slice or array that
a subslice or reader views, so calls that statically bound the slice or array are charged at that
bound rather than `sizeMax`. The declaration of a generic function estimates the cost of its
instances from its body, as terms in its size variables and in the words of its type variables, and
the compile refuses an instance whose code exceeds the estimate. The estimates are loose, by a
factor of 100 to 1,600 for the instances of the examples that call nothing.

### Bounds of a program

The link adds the reactor's own instructions to the costs of `init` and `step` and rounds up to a
power of two, which gives the bound on one step, and takes the stack bound from the declarations of
`init` and `step`. A program that reaches a C function without both a declared cost and a declared
stack has neither bound.

## What is not yet available

The design of the language includes the following, which are not built today:

- the storage primitive `Slots T n`, whose cells may be empty, which the core language has;
- the checked forms `a[i]?`, `a /? b` and `a %? b`, and a checked construction of a value with ghost
  data that would test its proposition at run time;
- generators, functions that yield places or values to a loop over them;
- general parsers derived from format descriptions beyond fixed `mp codec` records, and a table
  indexed by an enum;
- exclusive slices that may only permute their elements;
- 32-bit x86 and arm32 targets, and the `requires Word.max = 2^64 - 1` by which a function would
  ask for 64-bit sizes, so a size is at most `2^32 - 1` on every target today;
- the operator `wrap`, by which a contract would state arithmetic modulo the width of a word;
- a `stack` clause on `mp def`, so a function's stack bound is always the inferred one;
- surface syntax on `mp build` to pass fixed-address C symbols;
- carrying the Flat constant-time leakage theorem from `lower` through `linearize` and the backend
  to machine code.
