# Types, places and views

These notes cover ghost data and refinements, type indices, linearity and units, places and aliases,
slices, readers and writers, and layout descriptions. `doc/REFERENCE.md` describes the forms under
"Types", "References and borrowing", "Readers and writers" and "Types that carry facts".

## Signed and 32-bit integers

- `Int64` and `UInt32` are Core scalars beside `UInt64`, `UInt8`, `Bool` and `usize`. A Core value
  of every scalar is a natural number below the type's size, and an `Int64`'s number is its
  two's-complement pattern, so a value, its layout and its word are those of a `UInt64`, and
  `Scalar.toInt` reads the integer back. Only the operations differ: `BinOp.apply` sends an
  `Int64`'s `+`, `-`, `*`, `/`, `%`, `>>>`, `<` and `≤` to `BinOp.applySigned`, which reads the
  integers, and every other operation, and every operation of an unsigned type, to
  `BinOp.applyNat`, the unsigned semantics as it was. `BinOp.apply_of_nat` takes an unsigned case
  back to the old proofs, which is why most proofs about operations changed by one rewrite.
- The canonical word `Scalar.word` of every scalar gives one word representation for every type
  that holds an integer, equal to its number except for `Int32`, whose word is sign-extended. A
  conversion that keeps the integer, `UnOp.conv`, therefore compiles to a move, and
  `UnOp.conv_word` states that its word is unchanged. A conversion that reinterprets or wraps,
  `UnOp.convW`, computes the word modulo the target's size, `UnOp.convW_number`, which is a move for
  a 64-bit target and a mask for a narrower one, because every size divides `2^64`.
- An `Int32`'s Core number is its 32-bit pattern, but its word in a Flat slot is sign-extended,
  `Scalar.word`, so `wordOf` in `LowerSimInv` gives `s.word n` and every other scalar's word stays
  its number by `Scalar.word_of_ne`. `Lower.canonOf` makes a slot canonical from its low bits: a
  mask for a narrow unsigned type, and a shift left by 32 and an arithmetic shift right by 32 for
  `Int32`, used where a word comes from outside a slot, a parameter, a call's result and a load.
  The operations then compute on canonical words, and `binWord_correct` and `un_reaches` in the
  lowering proofs state the result as the canonical word of the Core result.
- A word that crosses a call holds the value's number, as every other scalar's does: an `Int32`
  argument is masked to 32 bits by `argWords`, and an `Int32` result by `emitReturn`, so
  `ArgHolds` and `resultRepresents` did not change. The callee and the caller sign-extend it again
  with `canonOf`. A `match` on an `Int32` is refused, since its cases are numbers and its word is
  not, and a loop counter or checked arithmetic is never an `Int32`.
- Every conversion between two of `UInt8`, `UInt32`, `UInt64`, `Int32`, `Int64` and `usize` is
  `UnOp.conv`, which Core defines once for every pair, so the work of a pair is in the
  elaborator: a row of the conversion table in `Meta/Check.lean`, a Lean function in the normal
  form, an `Op` with the obligation when the target may not hold the value, and a case of
  `unK_conv`. The older `toU64`, `toU8` and `toUsize` operations stay for the conversions of bytes,
  words and sizes that predate it.
- Checked arithmetic, `+?`, `-?` and `*?`, applies to `UInt64`, `UInt8` and `usize` only, by
  `Scalar.hasChecked`. A checked operation's `Result` is stored by code proved for a payload of a
  word or a byte, and an `Int64`'s overflow test is a different comparison.
- The interval analysis keeps a range of numbers, which for a signed type are two's-complement
  patterns, so a range that holds a negative integer is not an interval of integers. It analyses a
  signed `+ - * / %` and `>>>` only on ranges below the type's `natBound`, half its size, where
  every number stands for itself and the operation is the unsigned one, with the obligation that
  the result stays below `natBound`; `BinOp.checkSigned_sound` proves it by one case per
  operation. A conversion that keeps the integer is analysed on the same ranges, and a wrapping
  conversion gives the target's whole range. A negative operand, a negative literal among them, is
  left to the other tactics. Comparisons, wrapping and bitwise operations are analysed as a
  word's.
- In a contract an `Int64` reads as its `Int` and a `UInt32` as its `Nat`. The normal form uses
  Lean's `Int64` and `UInt32`, and the checked operations `Op.sadd`, `Op.ssub`, `Op.smul`,
  `Op.sdiv`, `Op.smod`, `Op.sshl` and `Op.sshr` state their obligations through the class `Signed`,
  whose bounds are literals: stating them as `2^63` made the kernel's reduction of the soundness
  proofs overflow its stack.

## Ghost data and refinements

- Ghost data, a field whose type is a proposition, is erased by the elaborator, so Core, `lower`,
  the backend and the correctness theorem never see a proposition, and a structure lays out as a C
  structure with the same data members does. `DESIGN.md` has `lower` erase it; the elaborator does.
- A refinement type is an `abbrev` of a Lean `Subtype` and lays out as a structure of one field.
- The obligation of building a value with ghost data lives in the normal form alone: the checked
  constructor `T.mk?` returns `none` when a proposition fails, and the Core term builds the value
  with no test. A function that builds a bad value may have `f.safe` proved while `f.spec` stays
  unproved, and no caller's proof can use it.
- Assigning a field that no proposition mentions keeps the proofs; assigning one that a proposition
  mentions rebuilds the value through `T.mk?`.
- A ghost field's proposition needs a `Decidable` instance, because `T.mk?` tests it. Without one
  the function is refused as not covered by a typed term. A proposition that is a `def` has its own
  instance, which `Refine.ghost_eq_some` takes by unification.
- `deriving Data` tags each ghost field that mentions a data field `@[grind! .]`. A tag for which
  `grind` finds no pattern is dropped silently, and on the terms a caller's goal holds the tag often
  does not fire, so a module states `grind_pattern`s that bring the invariant in wherever its model
  or a constrained field appears.
- The proof that a call's arguments fit the callee's Core types unfolds fields and elements and
  bounds each size by the callee's precondition and the invariants of the values passed. A size
  passed with no bound leaves `safe` unproved, since a Lean size has no upper bound.
- The checked construction `?`, which would test a proposition at run time, and validated decoding
  are not built; a body writes the test as an `if`.

## Type indices, linearity and units

- An argument of a user type, as in `Door .opened` or `Q ms`, is a type index, reduced with every
  exposed definition unfolded in the public view by `reduceIndex`. A field's type may not depend on
  an index, so every index has one Core type. An index that names a variable is refused, because a
  function generic over an index would need unit polymorphism, which DECISIONS 6 leaves out.
- A type is linear by `deriving Linear, Data` in its own module, with `Linear` first, because Lean
  runs handlers in the order written and the `Data` instance cannot change once made. An attribute
  would have needed a registry outside the extensions the code audit allows.
- Core has no form that takes a structure apart, so reading a field of a linear structure, or a
  linear field, uses the variable up: each linear field may be read once and must be read before the
  scope ends. `let ⟨a, b⟩ := x` reads every field. A field of a linear value is read without using
  it up only through a reference.
- `let x := replace p e` is the Core term `let x := p; p := e`, which `Borrow.linExp` recognises by
  shape. Its indices are variables or numerals.
- The elaborator checks linearity on the typed body, with the same rules as the compile's check on
  Core, so that a refusal names the variable as the source writes it.
- Quantities are `Q u` over `Measure D`, whose Core type is a structure of one `UInt64`, one word in
  one register. `Q.conv` multiplies by the exact factor from a coarse unit to a fine one, with the
  obligation, or divides the other way, rounding down. Units whose scales do not divide each other,
  such as `KiB` and `kB`, do not convert. A unit is declared with `abbrev`, since one whose value is
  not exposed has no scale anywhere.

## Places and aliases

- An accessor is an `mp def inline` whose result type is a reference, taken by a second command
  elaborator in `Meta/Accessor.lean`. It must be `inline`, because its place crosses the module
  boundary as an inline body does, and `effects`, `ensures` and `cost` are refused. Its `FnDecl`
  holds the typed place in `accessor?`, because the caller's check needs the parts' types. A use
  substitutes the arguments, so an index of the place is a value parameter or a numeral, used at
  most once.
- An accessor's precondition is a `require` statement put before the statement that uses it, tested
  in the normal form by `Op.ghost` and left out of Core. It is an obligation of the whole statement,
  which is conservative inside a branch of an `if` expression.
- A loop over an array's elements is the range loop of DECISIONS 10 with a hidden counter, and
  names `a[i]` again at each use, as a C pointer to the element would.
- A reference bound by `let r := &mut p`, or `&p`, is a place alias, bound in `checkBlock` by
  `refAlias?` with no statement, so `r` passed is `&mut p` and a write through `r` writes `p` in
  Core and the normal form alike. Refused: a write through a shared alias, an index that is a
  variable assigned in the function, and returning `r`. A use of `p` while `r` is live acts on the
  same place with no borrow conflict. `Millipede/Tests/MetaRefLet.lean` proves the cases and seeds a
  bug that binds the alias as a value, which then fails `denote_eq` and `safe`.
- A call that lends an element of an array and another place at once is not covered by a typed term.

## Slices and readers

- A slice's normal form is a `Slice T`, a list with the ghost bound `len ≤ sizeMax`, because Core
  passes a slice to a call as the array of its elements, so the normal form needs no addresses.
  Every slice is cut from an array whose size the program knows, and `Op.sliceArr` tests it.
- An exclusive slice parameter `s` is an `Arr T s.len` in the body, so its final value has the
  length lent, and the caller writes it back with `Op.splice`. An exclusive slice is not bound by
  `let`; a body writes through one only by passing it to a call.
- A typed term holds a slice as a `Span` and reads an element when the read runs, as Core does. A
  callee with an exclusive slice parameter is seen through `Fun.via`, which passes elements at the
  callee's types and converts the final value back.
- A reader is a shared slice and a window, two `let` variables in Core and the normal form; a reader
  parameter is `r_data : &[T]` and `r : &mut Window`, which C calls as a pointer, a length and a
  pointer to the window. Core refuses assigning a slice, so a reader narrows by assigning its
  window.
- `Window lo₀ hi₀` holds its bounds as ghost data, so a function that takes a reader gives back a
  `Window c.lo c.hi`, and the type states that the window only narrows. The window is passed whole
  with positions into the whole slice. A call recasts it with `Window.recastK`.
- A loop `for x in s` is bounded by `s.len` at run time and by `sizeMax` statically, so its declared
  cost is a multiple of `sizeMax`.

## Writers

- A writer is a reader whose slice is exclusive, `w_data : &mut [T]` and `w : &mut Window`, so its
  final window type says that the position only advances. The functions of `Meta/Slice.lean` take a
  kind, read, write or sticky, rather than a copy per kind.
- A local writer names the array variable, the array of a `&mut` parameter, or the exclusive slice
  parameter it writes, because Core refuses binding an exclusive slice. `w.put b` assigns element
  `w.pos` and then the window. `w.written` is computed from the slice and the window, so a writer
  has no ghost state.
- The automation does not find the invariant `w'.end = w.end` of a loop that writes, so such a loop
  states it. A type that fixed the end would need a second window code in `Typed.Code`.
- `vcgen` reads `Window.mk?`, `Op.spanElems` and `Op.spanWrite` by triples rather than unfolding
  them, because unfolded terms doubled with each write or call and four calls took minutes. Their
  triples state the whole-array span apart, as an `if` branch, since a writer is lent whole and
  `take`/`drop` facts sent `grind` to its instance limit.
- A writer refuses the reader's moves because a position moved without a write would make
  `w.written` hold bytes that no `put` wrote.
- `StickyWriter T` is a writer and a flag `w_ok : &mut Bool`, so it is lent to a writer parameter as
  its writer; a flag in every writer would add a parameter and a conjunct to every call. Its `put` calls
  the `inline` function `stickyPut` and is read through its contract, because an `if` in place
  makes a join the automation could not take apart. A precompiled module cannot import
  `Millipede.Lib.Writer`, so it cannot write through a sticky writer.
- `stickyPut` takes a writer of bytes, so a function generic in its element type cannot write
  through a sticky writer; one generic only in sizes can. The flag only falls because `stickyPut`
  alone writes it and the checker refuses assigning `w_ok`; no type states this.
- A writer or sticky writer over a field of a reference is refused, so reactors that write a root
  field through a writer pass that array as its own reference.

## Layout descriptions

- A byte-order field is a structure with the order as a type index, and its round trip is proved
  once for every width. It is read with `BE2.get x` and made with `BE2.of v` because the language
  has no dot-call.
- The bitfield commands' proofs cite lemmas of `Meta/Bits.lean` and prove by `decide` only the mask
  facts; neither `bv_decide` nor `native_decide` is used. `Flags E` and its lemmas are in
  `Meta/Bits.lean`, because `mp flags` generates code that names them and the library is not
  precompiled. There is no `S.empty`, since a function without parameters cannot be called.
- `mp table` makes `t.make ()` because Core has no read-only data. Its entries are computed by the
  kernel's `whnf` and `t.make` is proved by `rfl`, so the specification must reduce in the kernel,
  iterating with `Nat.repeat`, since a loop over a range is well-founded recursion. A table indexed
  by an enum is not built: an enum has no operation that gives its tag.
