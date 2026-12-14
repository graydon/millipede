# Proof-shaped types

This report proposes types and disciplines for Millipede, each of which encodes a pattern that
recurs in low-level code so that proofs about programs that use the pattern become simpler. A type
or discipline earns its place when it turns a recurring, error-prone proof obligation into
something discharged by construction, by the type checker, or by a small fixed lemma proved once.
Two features of the language already meet this test. A cursor only narrows, so the bound of every
read reduces to arithmetic on its window, and an exclusive reference `&mut T` has no alias, so a
function's frame is everything its caller did not lend it.

Each entry describes the pattern and where it occurs, sketches an encoding, says which obligation
the encoding removes, and says what it costs and which stages of the compiler it reaches. A change
that stays in the elaborator and the library leaves Core, `lower`, the backend and the headline
theorem untouched, which makes it the cheapest kind of change this compiler has. The code in the
entries is proposed syntax, and a status line closes each entry with what is built, where the
reference manual, `doc/REFERENCE.md`, describes it, and how it differs. Features that `DESIGN.md`
and `LANGUAGE_EXTENSIONS.md` already propose, such as `Slots`, the double borrow, generators,
derived serialisation, information-flow labels and session types, are proposed again only where an
entry takes a different angle on them, and the entry then says what the difference is.

The entries are grouped by the kind of code they serve. A section of rejected ideas follows them,
then a short account of the few mechanisms that most entries share, and the report ends with a
ranked shortlist and the status of each item on it.

## Buffers and wire formats

### Write cursors

Every encoder writes a message into a buffer from front to back, whether it is a network stack
building a reply, a codec emitting a frame or a kernel filling a structure for user space. The
recurring bug is a write past the end, and the recurring proof is that each offset is in bounds and
that the bytes written are the encoding intended.

A write cursor is the dual of the cursor that exists. The statement `let mut w := buf.writer` over
a mutable array place or an exclusive slice parameter gives a window `w.pos ≤ w.end`, and `w.put b`
writes `buf[w.pos]` and advances the position, with the obligation `w.pos < w.end`. A function
takes `(w : &mut Writer UInt8)`, and its declaration says that the position only advances, as a
cursor's declaration says that its window only narrows. A contract names `w.written`, the list of
elements from the start of the window to the position, which is computed from the buffer, so the
writer needs no ghost state.

```lean
mp def putU16 (w : &mut Writer UInt8) (v : UInt64) requires v < 65536 ∧ w.pos + 2 ≤ w.end
    ensures w'.written = w.written ++ encodeBE 2 v : Unit := do
  w.put (v >>> 8).toUInt8
  w.put (v &&& 255).toUInt8
```

The bound of every write reduces to `w.pos + k ≤ w.end`, and the content of the output becomes
list concatenation, so a serialiser whose contract is `w'.written = w.written ++ encode x` composes
through its calls by `List.append_assoc` alone. An encoder that first computes `size x` and requires
`size x ≤ w.end - w.pos` discharges every per-byte obligation from that one comparison.

The writer reuses the cursor's representation, a slice and a window, and its rules in the
elaborator. It differs in one respect, which is that it writes through an exclusive slice, and an
exclusive slice today is only passed to a call. The writer would be the one sanctioned way to hold
an exclusive slice in a local, as a place alias, and Core would see an exclusive slice and two
sizes. It is the natural output side of derived serialisation, which as proposed writes into an
`Arr UInt8 N`. Prior art includes BoringSSL's CBB, Rust's `bytes::BufMut` and the serialisers of
LowParse in Low*.

Status: built, described under "Writers" in the manual. A writer is a cursor whose slice is
exclusive, and a local writer writes an array variable or an exclusive slice parameter in place
rather than holding the slice in a local (`Millipede/Meta/Slice.lean`). `w.written` and the lemmas
that `grind` reads it with are in `Millipede/Meta/SliceOps.lean`. The window's type says only that
the end does not grow, so every function that takes a writer also states `w'.end = w.end`, which the
elaborator adds and the automation proves. `Millipede/Tests/MetaWriter.lean` tests writers, and
`Millipede/Examples/WireA.lean` and `WireB.lean` serialise DNS-style responses with them.

### Disjoint splits and chunks of an exclusive slice

In-place algorithms often work on two parts of one buffer at once. A merge reads one half while it
writes the other, a packet is split into a header and a payload that go to different functions, and
an image or a matrix is processed one row at a time.

The double borrow of `DESIGN.md` gives two elements of one array, and this entry gives two ranges,
which is a different shape of disjointness. A call may pass `&mut a[lo...<mid]` and
`&mut a[mid...<hi]` together, with the obligation that the first range ends where or before the
second begins, and a loop `for ch in &mut s.chunks k` binds each chunk of `k` elements in turn as
an exclusive slice.

A callee that writes one part cannot touch the other, so a proof about a merge or a chunked loop
needs no fact that writing one range kept the other, and a loop over chunks needs no invariant
about the chunks already done beyond their own ranges. The cost reaches Core, because the borrow
checker runs on the Core term and treats any two slices of one array as overlapping. It would gain
a rule for two ranges with a disjointness obligation, as `Exp.borrow2` has for two indices, and the
normal form would gain a lemma that writing back two disjoint ranges commutes. The backend is
unchanged, since a slice is a pointer and a length. Prior art is Rust's `split_at_mut` and
`chunks_exact_mut`.

Status: open.

### Byte-order fields

Every wire format and on-disk structure fixes a byte order, and a missing or doubled byte swap is a
classic bug of network stacks and file system drivers. Linux marks such fields `__be32` and checks
them with the static checker sparse.

Millipede has words and bytes and no types of 16 or 32 bits, so a field of a wire structure would be
`BE 4` or `LE 2`, an array of bytes tagged with an order and a width by type indices. The accessor
`x.get` gives a `UInt64` and ensures `result = decodeBE x.bytes`, and `x.set v` carries the
obligation `v < 2^(8 * w)`. Arithmetic on the tagged value is refused, as it is between two units.

A contract then mentions the number `x.get` and never a shift or a mask, the round trip
`decodeBE (encodeBE v) = v` is proved once for each width, and a forgotten conversion is a type
error. The accessors read bytes one at a time, because the backend is endian-agnostic and Core has
no unaligned word loads, so each costs a few instructions. The type is library code over a type
index that the elaborator erases, the mechanism that units of measure use. Prior art is sparse's
`__bitwise` annotation and the `zerocopy::byteorder` types of Rust.

Status: built and proved in `Millipede/Lib/Bytes.lean`, described under "Byte-order fields" in the
manual. `BE2` to `LE8` are `Bytes2`, `Bytes4` and `Bytes8` of an `Order`, a type index. `BE2.get x`
ensures `result = decodeBE x.bytes.toList`, and below `2^16` for two bytes and `2^32` for four, and
`BE2.of v` requires `v < 2^16` and ensures that the bytes are `encodeBE 2 v`. The round trip
`decodeBE_encodeBE` is proved once for every width. A field is made whole by `of` rather than
changed by `set`, since a field is a value. The examples `Millipede/Examples/Ipv4.lean` and
`Udp.lean` read and build IPv4 and UDP headers and refuse a little-endian field where a big-endian
one is expected.

### Flag sets and bitfield layouts

Flags, such as open modes, TCP control bits and permission masks, and packed bitfields, such as the
version and header length that share one byte of an IPv4 header or the fields of a page-table
entry, appear in every kernel and protocol stack. C's own bitfields have an implementation-defined
layout, so systems code masks and shifts by hand, and proofs about masking and shifting are where
`grind` and SMT solvers struggle most.

A flag set `Flags E` is a word for an enum `E` of at most 64 constructors, with `insert`, `erase`,
`contains`, `union` and `inter`, whose contracts state a model of type `E → Bool`. A bitfield layout
is a declaration from which the elaborator generates inline getters and setters:

```lean
bitfield Ipv4Lead : UInt8 where
  version : 4
  ihl : 4
```

Each setter carries the obligation that the value fits its width and ensures that its own field
reads back the value and every other field is unchanged. These are the tedious frame facts of bit
manipulation, and user proofs would cite them instead of reasoning about `&&&` and `>>>`. Each
generated lemma is proved once, at the declaration, by `decide` over a small width or by fixed
lemmas about `Nat.testBit`. The tactic `bv_decide` would be convenient here, but it trusts Lean's
compiled evaluator through `Lean.ofReduceBool`, which would add to the trusted base, so it is
avoided.

Flag sets are a library, and bitfield layouts are a command in the elaborator. Both are layout
descriptions, as derived serialisation is, and byte-order fields belong to the same family. Prior
art includes Rust's `bitflags`, `enumset` and `bitfield-struct` crates, and the header types of P4.

Status: built and proved, described under "Bitfields and flag sets" in the manual. `mp bitfield T :
C where f : w …` and `mp flags S : E` are in `Millipede/Meta/Layout.lean`, and the lemmas their
proofs cite, with `Flags E` and its model, are in `Millipede/Meta/Bits.lean`. The fields of a
bitfield cover its `UInt8` or `UInt64` exactly. Each field has a model `T.f`, a getter `T.getF` and
a setter `T.setF`, whose contract states the field read back and the frame of every other field,
proved by `bitsAt_setField_same` and `bitsAt_setField_other` and a `decide` over the mask. A flag
set has `single`, `insert`, `erase`, `contains`, `union` and `inter`, whose contracts state
`Flags.model`, and callers in `Millipede/Tests/MetaLayout.lean` prove automatically from them.
`Examples/Ipv4.lean` reads the version, the header length and the fragment fields of an IPv4 header
through them.

### Running folds over a cursor

A checksum, a CRC or a hash is often computed while a message is parsed, as the IPv4 header
checksum or the CRC trailer of a frame is. The bug is a checksum over the wrong range or one that
misses bytes, and the proof needs a loop invariant saying that the accumulator is the specification
applied to exactly the bytes consumed so far.

A folding cursor `FoldCursor f T` would be a cursor with an accumulator, where `f` is a Lean
function of type `Acc → T → Acc` given as a type index, and implemented by an inline Millipede
function proved equal to it. Advancing the cursor also folds the elements it consumes. The
invariant `c.acc = List.foldl f init (consumed c)` holds by construction, and `consumed c` is
computed from the cursor's slice and its window, so no ghost state is needed.

The loop invariant of every checksumming parser then comes with the type, and the final fact, that
the accumulator is the checksum of the whole message, follows from `List.foldl_append`. The same
type counts bytes or tracks a maximum. It extends the cursor's rules in the elaborator, and its
`advance n` becomes a loop bounded by the length of the slice, which the language already allows.
Prior art is zlib's incremental `crc32` and the verified streaming functor of HACL*.

Status: open. The CRC-32 of `Millipede/Examples/Udp.lean` states its result as a fold in its
contract instead.

## Indices, keys and arenas

### Branded indices of a slice

Code often checks an index once and uses it many times, as a parser does with a section index read
from an ELF header. Rust repeats the bounds check at each use and C usually skips it.

A branded index `Ix s` would name a slice or array parameter `s`, so that a function can take
`(s : &[T]) (i : Ix s)`. The test `s.check k` gives a `Result Unit (Ix s)` once, and `s[i]` with
`i : Ix s` then carries no obligation. In the normal form the brand is the Lean subtype
`{k : Nat // k < s.len}`, which is legal there because `s` is an ordinary argument. A call passes
the place it lends for `s` and an index branded by that same place, which the elaborator checks.

The language's second-class references make the brand cheap to keep sound. Rust's GhostCell needs
rank-2 lifetimes to stop a brand escaping its scope, while here a slice is never stored or
returned, so an index branded by it cannot outlive it. The gain is still modest, because
`requires i < s.len` says the same thing today and composes through contracts. The new piece is a
parameter type that mentions an earlier parameter, which only the elaborator sees, while Core sees
a size. Prior art includes the `indexing` crate of Rust, GhostCell, Haskell's
`justified-containers` and the array bounds of Dependent ML.

Status: open.

### Arena-branded keys

A program without a heap links its structures by indices, as `DESIGN.md` requires. A key of the
node arena used in the edge arena, or a key of one connection table used in another, is an index
bug that a bounds check does not catch, which is why the Rust compiler gives each kind of index its
own type.

A brand here is a Lean constant used as a type index, so it is known before the program runs, as
an index must be. A key has the type `Key .nodes` and an arena the type `Pool Node 64 .nodes`, and
the elaborator refuses a root type that holds two arenas of one brand, so a brand names exactly one
arena. Keys may be linear, as `DESIGN.md`'s pool hands them out, or copyable. An interned symbol is
a copyable key of an intern table whose contract makes interning injective, so the equality of two
strings becomes the equality of two keys.

Using a key in the wrong arena becomes a type error, and the ownership precondition of `get` and
`free` names the one arena of the brand. With linear keys a dangling key cannot exist, because
`free` consumes the key. The cost is library code, a type index that the elaborator erases, and a
check over the root type. The pool of `Millipede/Lib/Pool.lean` today hands out plain sizes and
keeps keys apart by contracts alone. Prior art is the Rust compiler's `newtype_index!` and
`Symbol`, and the `typed-index-collections` crate.

Status: open.

### Generational handles

When many places refer to one object, as in a graph, a timer that both a connection and a timer
wheel refer to, or the entities of a game, linear keys do not fit, because a linear key cannot be
copied. A generational index stores a generation in each slot and in each handle, so a stale handle
fails when it is looked up.

A handle `Handle b` would be a copyable pair of an index and a generation, the arena would bump a
slot's generation when it frees the slot, and `get h` would give a `Result` after comparing the two
generations. The generation of each slot only rises, which is a monotone place as described below,
so a fixed lemma follows. A handle resolves only to the object it was made for, and once it fails it
fails forever.

Use after free becomes a checked outcome with a one-line model, and the program needs no global
invariant that every stored key is live, which is the hard invariant of the linear design once keys
are shared. Each access costs one comparison. A generation could in principle wrap, so the arena
retires a slot whose generation reaches its maximum, which keeps the lemma unconditional. The cost
is library code over `Slots`. Prior art includes Rust's `slotmap` and `generational-arena` and
Vale's generational references.

Status: open, and it waits for `Slots`, which the surface does not have.

### Containers with abstract models

A language without a heap uses fixed-capacity containers everywhere. Stacks replace recursion,
which Millipede forbids, ring buffers queue packets and events, sorted arrays serve binary search,
and open-addressed maps hold connection tables. Each carries index arithmetic, such as the
wraparound `(head + i) % n` of a ring, and invariants that every user would otherwise prove again.

The library would hold generic types `Vec T n`, `Ring T n`, `SortedVec T n` and `Map K V n`, each
with an abstraction function to a Lean model, which is a list or a list of pairs. Contracts speak
of the model, so `push` requires `v.toList.length < n` and ensures
`v'.toList = v.toList ++ [x]`, and each container's invariant is a ghost field.

A user's proofs about queues and stacks become proofs about lists, which `grind` handles well, and
the modular arithmetic and capacity invariants are proved once in the library. The cost is library
code only, but its proofs are real work for each container. Two restrictions of the language shape
it. An element type holds no `usize`, reference or slice, and a container wider than a word is
passed by `&mut`. Prior art is Rust's `heapless` crate and the formal containers of SPARK, whose
functional models this design follows.

Status: built and proved in `Millipede/Lib/`, described under "Containers" in the manual. `Vec`,
`Ring` and `SortedVec` are each counted by a word so that containers nest, with stored values passed
as `&T`. `SortedVec` orders entries of a word key and a value, and its `find` is a binary search of
32 rounds. The timer queue of `Millipede/Examples/TimerA.lean` and `TimerB.lean` uses a `Ring` of
work and a `SortedVec` of deadlines, and proves its reactor's invariant from the containers'
contracts by lemmas on lists. `Map V n` of `Millipede/Lib/Map.lean` is an open-addressed hash map
with word keys, linear probing and tombstones, whose model is `Map.get` and `Map.size` and whose
`Map.insert`, `Map.update` and `Map.remove` are atomic. Its keys are words, because a key type would
need hashing and equality as parameters, which generic functions do not take without interfaces.

### Index-linked lists

Intrusive doubly linked lists, such as Linux's `list_head`, hold LRU caches, run queues, timer lists
and free lists threaded through free slots. Unlinking in constant time is why they exist, and their
proofs are notoriously hard, because they need acyclicity and separation.

A list `Links n` would be two arrays of indices, `next` and `prev`, with a sentinel, and its model
`toList` a walk of at most `n` steps. Its invariant says that the walk reaches the sentinel and
visits no index twice. `insertAfter` and `unlink` state their contracts on the model, so
`unlink k` ensures that the new model is the old one with `k` erased.

A user sees a list of keys, and separation stops being a problem because the nodes are indices and
the only state is two arrays. The hard lemma, that `unlink` keeps the list well formed, is proved
once. The cost is library code, but this is likely the largest proof among the library entries.
Prior art is Linux's `list.h`, Rust's `intrusive-collections` and the verified lists of VeriFast.

Status: built and proved in `Millipede/Lib/Links.lean`, described under "Containers" in the manual,
with `pushBack`, `pushFront`, `insertAfter`, `unlink`, `popFront`, `front` and `clear` on the model
`toList`. The proofs never walk the list: `Links.Wf` describes the arrays position by position, and
two lemmas, `Wf.insert` and `Wf.erase`, carry each link and unlink. The bound on codes is a ghost
field and the shape of the list a precondition. `Examples/LruCache.lean` and
`Examples/LruServer.lean` join it with `Map` in an LRU cache whose invariant is stated on the two
models alone, and `Examples/LruRefine.lean` proves that the cache refines a list model that evicts
the least recently used key.

### Tables over finite types and tables derived from specifications

Lookup tables keyed by small domains are everywhere, mapping an opcode to its properties, a byte to
its character class in a lexer, a state and an input to the next state of an automaton, or an index
to an entry of a CRC table.

A table `Table E T` indexed by an enum `E` is read as `t[e]` with no obligation, and an
`Arr T 256` indexed by a `UInt8` needs none either. A command
`mp table crcTab : Arr UInt64 256 := Arr.ofFn crcStep` would compute the table when the module is
elaborated and publish the theorem `crcTab[i] = crcStep i`.

The bounds obligation disappears by typing, and a user's proofs cite the specification function
instead of 256 literals, so a CRC proof becomes a fold over `crcStep`. The cost is in the
elaborator. An enum has no operation that gives its tag, so `t[e]` would elaborate to a generated
`match` that gives the index. The table's theorem is proved by `rfl`, which makes the kernel
evaluate the specification for every entry, which is fine for 256 entries and slow for 65536.
Prior art includes Rust's `enum-map`, CRC tables computed by `const fn`, and the tables that re2c
generates.

Status: `mp table` and the byte index are built and proved, described under "Tables" in the manual,
and `Table E T` is open. `mp table t : Arr T N := Arr.ofFn f`, in `Millipede/Meta/Layout.lean`,
computes the entries with the kernel, publishes `t.get : t[i] = f i`, and defines `t.make ()`, which
returns the literal array, since Core has no read-only data. An array of at least 256 elements
accepts a `UInt8` index, whose bound the automation proves. `Millipede/Examples/Udp.lean` computes
the CRC-32 over `crcTab` with a contract that states the result as `crcFold`, a fold of `crcUpdate`
over the bytes, and checks the standard's check value.

## Integer domains and time

### Range types with computed bounds

Ada's range types give a counter, a percentage or a retry count a declared interval, and its
arithmetic gives results whose interval is computed from the operands'.

A type `Rng lo hi` over a word would give `a + b` the type `Rng (lo₁ + lo₂) (hi₁ + hi₂)`, with an
obligation only when the computed upper bound exceeds the word, which the type checker decides.
Saturating operators `+|` and `-|` would sit beside them, defined everywhere with the model
`min (a + b) max`, for counters and budgets that should stop at a limit.

This entry is weak in Millipede. Refinement types already state an interval, the interval analysis
already discharges most arithmetic obligations inside a function, and a refined parameter or a
precondition carries the same facts across a call. Types computed from arithmetic also fight the
second Lean rule of `STYLE.md`, which forbids functions that compute types where `simp` must see
through them. The saturating operators are cheap new `Op`s and worth having on their own. Prior art
is Ada and SPARK, the refined integer types of Wuffs, and Rust's `Saturating`.

Status: left out by the triage of `EXTENSIONS_PLAN.md`, and the saturating operators are open.

### Wrapping sequence numbers

TCP sequence numbers, Linux's jiffies, the producer and consumer counters of a ring and some
generation counters all wrap around. Comparing two of them with `<` is wrong across the wrap, so
Linux compares them through a signed difference with `before()` and `time_after()`.

A sequence number `Seq w` would be a counter of `w` bits in a word, with `w` a type index. It would
offer addition of a distance, the modular distance `a.dist b`, and `a.before b`, which holds when
`(b - a) mod 2^w` lies strictly between zero and `2^(w-1)`, and `<` would be refused.

The fixed lemma is that when every live sequence number lies within half the space of a reference
point, `before` agrees with the order of their unwrapped values. A program's invariant is then a
window condition, such as that the unacknowledged sequence number is at most the next one, stated
on unwrapped values. The unwrapped value is history and not a function of the word, so this entry
needs ghost values, fields that hold data for proofs only, which Millipede lacks today because a
ghost field must be a proposition. Without them a contract carries the unwrapped number as an
explicit parameter, which works but is clumsy. Prior art is RFC 1982 and Linux's `before()` and
`time_after()`.

Status: open, and it waits for ghost values.

### Points and differences

An instant and a duration, a file position and a length, an address and an offset all differ in the
same way. Two instants are not added, and subtracting one from another gives a duration. Units of
measure tag a dimension and a scale but cannot tell a point from a difference, so `Q ns + Q ns`
is accepted even when both are timestamps.

A point `At c u` on a clock or axis `c` in unit `u` would allow `At c u - At c u : Q u`,
`At c u + Q u : At c u` and comparisons between points of one clock, and refuse the sum of two
points. The clock index keeps a monotonic clock apart from a wall clock.

This removes a class of type errors and gives a timeout its proper shape, `now ≥ start + timeout`.
An extern contract saying that a monotonic clock's answers never decrease is an assumption about
the world, which belongs in the ledger, and with it a deadline becomes a trace fact. The cost is an
extension of the quantity checker in the elaborator. The angle that differs from units is the
affine structure. Prior art includes Rust's `Instant` and `Duration`, C's `ptrdiff_t`, and Haskell's
`UTCTime` and `NominalDiffTime`.

Status: open.

### Fixed-point numbers

Millipede has no floating point, so fractional values are fixed-point, as they are in DSP code,
control loops and the smoothed round-trip estimate of TCP, which Linux keeps scaled by eight.

A type `Fix q` with `q` fractional bits as a type index would add values of one scale and multiply
two values into a result shifted back by `q` with a stated rounding, and `Fix.conv` would change
scale. Its model is the integer value divided by `2^q`.

A missing or doubled rescale becomes a type error. The entry is weaker than it looks, because the
difficult part of a fixed-point proof is the error bound of rounding, which the type does not help
with. Multiplying two fixed-point values is exactly what units refuse, so this needs its own rules
in the elaborator, and a model over rationals must make do with Lean's core library, since the
project does not use Mathlib. Prior art is Ada's fixed-point types, ISO/IEC TR 18037 and Rust's
`fixed` crate.

Status: left out by the triage of `EXTENSIONS_PLAN.md`.

## Places that change only in declared ways

### Relation-preserving places

Many fields change only in one direction or along one relation over the life of a program.
Counters rise, cursors narrow, a cell is set once, an error flag once set stays set, a connection
moves along its state diagram, and a sort only permutes. Each such fact is a two-state invariant
`R x x'` that every function touching the field proves again, and across reactor steps it is a
property that the one-state invariant of `mp program` cannot state.

A place would be declared with a relation `R` that is reflexive and transitive, and with a set of
operations each proved once to preserve `R`. The elaborator refuses any other write to the place,
and every function whose `&mut` parameter holds such a place gets `R p.f p'.f` added to its
declaration, as a cursor's declaration says that its window only narrows. `mp program` would
publish the same relation between the root before and after each step.

Every two-state fact about the place then comes free, proved from the operations' lemmas and
transitivity without the user stating it. The larger prize is across steps. A predicate that `R`
preserves, once it holds of the root, holds at every later step, so a fact established once never
has to be restated in the program's invariant. F* calls this pair of moves witness and recall.

The mechanism lives in the elaborator, which checks the writes and adds the conjuncts, and their
proofs are the operations' lemmas composed by transitivity. The cursor is its first instance, and
the five entries that follow are others. Prior art is F*'s monotonic references, the monotone
resources of Iris, Liskov and Wing's history constraints and Dafny's two-state predicates.

<<<<<<< HEAD
Status: built and proved. `mp guard` of `Millipede/Meta/GuardCommand.lean` declares a guard as an
instance of `Guarded`, the checks of `Millipede/Meta/Relation.lean` refuse every other write to a
lent place, and `Millipede/Meta/Keeps.lean` proves `f.keeps` of every function lent a guarded
place that has a normal form: pure ones, generic ones for every value of their parameters, and
effectful ones over `f ctx world xs`, whose relation is also conjoined to `f.Post` so a caller
reads it from the declaration. An effectful function's `keeps` reads its callees' postconditions,
across joins and in loops whose `invariant` clause it carries, so `kvStep` of
`Examples/KvServer.lean` calls `act` in a loop, each time under the precondition the clause
carries. `mp program` publishes `p.StepKeeps` and proves `p.step_keeps`, and
`Steps.recall` of `Millipede/Meta/Guard.lean` is witness and recall, or `Runs.recall` for a step
that calls the world, across any answers. A generic effectful function publishes no `keeps`, so a
guarded place is not lent to one. `Examples/ConnB.lean` is a server whose effectful step reads
segments from the world and whose cross-step theorems and trace invariant use the relation alone.
`Millipede/Examples/ConnA.lean` and `ConnB.lean` are a server's connection table, and
`Millipede/Tests/MetaRelation.lean` tests the checks and the refusals.
=======
Status: built and proved, described under "Guarded places" in the manual. `mp guard` declares a
guard as an instance of `Guarded`, the checks of `Millipede/Meta/Relation.lean` refuse every other
write to a lent place, and `Millipede/Meta/Keeps.lean` proves `f.keeps` of every function lent a
guarded place that has a normal form, pure, generic or effectful. An effectful function's relation
is conjoined to `f.Post`, and its `keeps` reads its callees' postconditions, so `kvStep` of
`Examples/KvServer.lean` calls `act` twice. `mp program` proves `p.step_keeps`, and `Steps.recall`
and `Runs.recall` of `Millipede/Meta/Guard.lean` are witness and recall across any answers of the
world. `Millipede/Examples/ConnA.lean` and `ConnB.lean` are a server's connection table whose
cross-step theorems use the relation alone, and `Millipede/Tests/MetaRelation.lean` tests the
refusals. Two limits are open. A generic effectful function publishes no `keeps`, so a guarded place
is not lent to one, and a `keeps` proof carries only the relation across a join or a loop, so a
precondition of a call after an `if` or inside a loop must follow from the relation alone.
>>>>>>> main

### Monotone counters and budgets

A counter that only rises gives fresh identifiers, epochs and statistics, and a high-water mark
only rises too. A budget only falls, as a TCP send window's credit, a per-step work limit or a rate
limiter's tokens do.

A field of type `Mono` would be changed only by `incr`, which carries the usual obligation that
the result fits, and by `raise v`, which keeps the maximum. A `Budget` would be changed only by
`spend k`, with the obligation that `k` is at most what is left.

Freshness then follows without an invariant. Every identifier handed out earlier is below the
counter, which is a predicate the counter's relation preserves, so a new identifier differs from
all of them. The total spent by a step is at most the budget it started with, by transitivity. A
monotone counter cannot wrap, so a counter that must wrap is a sequence number instead. Prior art is
F*'s monotonic counters.

Status: built and proved, described under "Guarded places" in the manual. `Mono` and `Budget` are in
`Millipede/Lib/Mono.lean`, and each operation's `keeps` is proved once from its contract. `id_fresh`
of `Millipede/Examples/ConnB.lean` proves that an identifier handed out at one step stays below the
counter at every later step, from the published relation alone.

### Write-once cells and fields frozen after init

Configuration is loaded once and then only read, which Linux marks `__ro_after_init`, and a lazily
computed value is set once and then only read, as Rust's `OnceCell` is. Parameters that `init`
validates, such as a buffer size or a peer's address, are of this kind.

A `Once T` cell would be set only when empty, which is the relation in which the empty cell is
below every full one and two full cells are related only when equal. A field of the root declared
`frozen` would be written only by `init` and the functions it calls, which is the relation of
equality everywhere else.

The proof that `step` preserves the part of the invariant that mentions only frozen fields is then
immediate, and a fact that `init` validated holds in every step without being restated. The cost is
in the elaborator, with one complication. `init` and `step` may share callees, so a function would
publish in its declaration whether it writes a frozen field, as it publishes its effect set, and a
function called from `step` would be refused that right. Prior art is Linux's `__ro_after_init`,
Rust's `OnceCell` and the constants of Ada.

Status: built and proved, described under "Guarded places" in the manual. `mp guard S frozen [f]`
freezes fields, `FnDecl.writesFrozen` publishes whether a function writes one, and `mp program`
refuses a `step` that does. A write-once cell is an enum whose first constructor is empty, guarded
by `mp guard T once`, rather than a generic `Once T`. `config_frozen` and `server_preserves` of
`Millipede/Examples/ConnB.lean` prove that the configuration never changes and the program's
invariant from it.

### Sticky failure

A writer or builder can record its first error and turn every later operation into a no-op, so its
user checks for failure once, at the end. Go's `bufio.Writer` works this way, and so do the sticky
exception flags of IEEE 754. The pattern removes an error check after each write, which is where
code becomes verbose and where checks are missed.

A write cursor would carry a flag `ok` whose relation allows it only to fall from true to false.
Its `put` would need no bounds obligation, because a write past the end clears `ok` and writes
nothing, and `finish` would give a `Result`, which is linear and so cannot be ignored.

The fixed lemma is that when `ok` is still true at the end, the bytes written are the
concatenation of every `put`. A serialiser of many fields then has a body with no obligations and
one test at the end, and the bounds proof moves from every write to one `if`. This combines the
write cursor with a relation-preserving flag and adds nothing of its own. Prior art is Go's
`bufio.Writer` and the sticky flags of IEEE 754.

Status: built, described under "Writers" in the manual, as a second type over the writer's
representation, `Sticky T`, which is a writer and a flag `w_ok` and is lent to a writer parameter as
its writer. Its `put` is a call of the `inline` function `Millipede.Lib.Writer.stickyPut`, whose
contract `ok' → ok ∧ w'.written = w.written ++ [b]` is the fixed lemma, so a module that uses it
imports `Millipede/Lib/Writer.lean`. `w.finish` gives `ok w.pos` or `err ()`. The flag only falls
because nothing else writes it, which no type states. `answerSticky` of
`Millipede/Examples/WireB.lean` writes a header in the sticky style.

### Fields with a transition relation

A protocol's state often spans reactor steps, as the states of a TCP connection or of a USB device
do. `DECISIONS.md` keeps such a state in the root as an enum, recovered with `match` at each step,
and a type index cannot carry it across steps.

A field would be declared with a decidable relation `Step : S → S → Prop` on its enum, and
assigning `r.state := .established` would carry the obligation `Step r.state .established`, which
the elaborator decides when an arm of a `match` fixes the old state. The relation published for the
field is the reflexive and transitive closure of `Step`, which a small inductive defines.

Conformance to the state diagram then holds by construction. A set of states that `Step` never
leaves, such as a terminal `closed`, gives a stable fact, so a connection that has closed is known
never to reopen. `DECISIONS.md` asks for a protocol that spans steps to be stated as the refinement
of a machine, and this gives the half of that refinement that concerns the state's steps. The cost
is that of the mechanism. Prior art includes Liskov and Wing's history constraints, the actions of
TLA+ and the state machines of the P language.

Status: built and proved, described under "Guarded places" in the manual. `mp guard S step R`
declares the relation, an assignment becomes a `require` of it that `f.spec` carries, and the
published relation is `Guard.Reach R`. `Guard.Reach.terminal` proves that a state with no step out
stays, which `closed_stays` of `Millipede/Examples/ConnB.lean` applies to the table's connections
across steps.

### Permutation-only slices

An in-place sort, a heap operation, the partition step of quickselect and a shuffle each rearrange
the elements of a buffer. A proof of a sort has two halves, that the result is sorted and that it
is a permutation of the input, and the second is the tedious one.

A parameter of type `&perm [T]` would allow reading any element and writing only through
`s.swap i j`, and the function's declaration would gain `s'.toList.Perm s.toList`, using the `Perm`
of Lean's core library. A function that holds a `&perm` slice passes it on only as `&perm` or as a
shared slice.

The user then proves only sortedness, and the permutation also gives the length and the multiset
of elements, which a heap's proofs need. The cost is that of the mechanism plus a swap operation,
which reads two elements and writes both, so it needs no double borrow. Prior art is the `permut`
library of Why3's sorting proofs and the multisets of Dafny.

Status: open. A slice's final value is typed by the parameter's own value, which a guard's instance
search does not reach, so `&perm` needs its own path through the checks of slices.

## Resources, failure and the world

### Scoped acquisition

Acquire and release come in pairs, as lock and unlock, open and close, disabling and enabling
interrupts and entering and leaving a nesting level do. C kernels release through `goto out`, and
Linux has added scoped guards. Linear types already force a release on every path, but the
programmer writes the release before each early exit, and the proof that the trace brackets its
inner events is made again for each function.

A statement `with h := acquire x do body` would be elaborated with `release h` inserted before
every exit from the body, which is its end and every `return`, `break` or `continue` that leaves it.
A variant `onError` would release only on exits that return `err` and keep the resource otherwise,
as Zig's `errdefer` does.

A fixed lemma then says that the events of the block are the acquire, the body's events and the
release, in that order, and lock discipline within a call becomes structural. With typestate, the
handle has the acquired state throughout the body. The cost is a desugaring in the elaborator,
which copies the release at each exit, and the cost bound counts those copies as it counts any code.
Prior art is Go's `defer`, Zig's `defer` and `errdefer`, Linux's `cleanup.h` and Haskell's
`bracket`.

Status: open.

### Failure atomicity

Code that validates before it mutates leaves the state as it was when it fails. Kernels split
system calls into prepare and commit, C++ calls this the strong exception guarantee, and a reactor
whose `step` rejects a malformed request should leave the root untouched. The bug it prevents is a
half-updated table after an early error return.

A function that returns a `Result` and is marked `atomic` would be checked by the elaborator, so
that on every path no write to an `&mut` parameter precedes a point where `err` is returned. A call
of another atomic function counts as a write only on its `ok` path. The declaration then gains
`result = err e → p' = p` for each exclusive parameter.

The error half of every such contract comes free, a caller that composes several atomic operations
knows that a failure leaves the state alone, and the proof that `step` preserves the program's
invariant needs to look only at the paths that succeed. The cost is a dataflow check of modest size
in the elaborator, and the added postcondition is proved by `vcgen` with the check's result as a
hint. It forces some code into the shape of check then commit, which is the practice it encodes. A
shadow copy committed at the end would give the same guarantee without restructuring, but it would
copy the root at every step. Prior art is the strong guarantee of C++, Linux's prepare and commit,
and database transactions.

Status: built in `Millipede/Meta/Atomic.lean` as `mp def atomic f …`, described under "Failure
atomicity" in the manual. The check refuses a write followed by an `err`, naming both, and `mp def`
proves the clause `f.atomic` automatically and conjoins it into `f.Post`, or leaves it to `mp prove`
of the whole postcondition when the automation fails. An atomic function may be generic or
effectful, and on `err` an effectful one leaves its exclusive parameters unchanged while the world
may have advanced. It may lend a cut `&mut a[lo...<hi]` of an exclusive array or slice to an atomic
callee, as the record layer of `Examples/Record.lean` lends its receive buffer to `aeadOpen` of
`Examples/Aead.lean`. `Examples/SessionServer.lean` proves its handler's invariant from the `ok`
path alone, and `Tests/MetaAtomic.lean` and `Tests/MetaAtomicSlice.lean` hold the refusals. An
atomic function takes no cursor and a structure's field cannot be cut, and both limits are open.

### Event budgets

A step that turns one input byte into many system calls is an amplification attack on whatever
serves it. A bound on the events per step is a denial-of-service bound of the same kind as the
compiler's instruction bound.

Each declaration would publish, for each effect class, an upper bound on the events one call
appends, inferred as the cost is inferred, by summing over callees and multiplying a loop body's
bound by the loop's static limit. An optional clause such as `events [stdio.out ≤ 4]` would declare
one, refused if the inferred bound is larger.

The trace contract `events.length ≤ k` then comes free, the link derives a bound per step for the
program, and the headline theorem gives the machine exactly the source's traces, so the bound holds
of the machine with no proof about any pass. The inference reuses the cost machinery, and its
soundness is one lemma over Core's semantics in the manner of `Exp.eval_steps_le`. A call of a C
function is one event, so the count is exact even where the cost bound is unbounded. Prior art is
the resource bounds of RaML and the compiler's own instruction bounds.

Status: built and proved, described under "Event budgets" in the manual. `mp def … events [c ≤ n]`
declares a budget, and `declareEvents` in `Millipede/Meta/Events.lean` infers the others, refuses a
declared one below the inferred one, publishes them in `FnDecl.budgets?` and as `f.budgets`, and
proves `f.events_le` by the kernel's evaluation of `Events.Scope.check` of
`Millipede/Compile/Events.lean`. `Core.Exp.eval_count_le` of `Millipede/Core/Events.lean` is the
soundness lemma, `Events.fn_within` gives each class's trace contract, and
`Link.Headline.events_within` of `Millipede/Link/Events.lean` carries the bound per reactor step to
the machine. `Millipede/Examples/MeterLog.lean` and `Meter.lean` are a metrics writer whose step
keeps a budget declared across a module boundary, and `Millipede/Tests/MetaEvents.lean` tests the
inference and the refusals. Two declarations of one extern with different classes are not refused,
which leaves such a program outside the theorem.

### Typed register blocks

A device's registers each have an offset, a bitfield layout and an access mode, such as read-only,
write-only or write-one-to-clear, and some reads have side effects. Rust's `svd2rust` and
`tock-registers` and Linux's `regmap` give them types.

A command `mp device` would list a device's registers and generate a gated extern for each, of one
effect class per device, whose contract is stated in terms of the register's bitfield layout. A
write to a read-only register would be refused, and a write-one-to-clear field would have only a
`clear` operation.

Reserved bits could no longer be clobbered, an access of the wrong mode would be a type error, and
the device's protocol would be a trace contract over register events with typed payloads. The fit is
poor today, because every target is a hosted system and an extern takes only scalars, so registers
would be reached through C stubs. The description reuses bitfield layouts, and the rest waits for a
bare-metal target.

Status: left out by the triage of `EXTENSIONS_PLAN.md`.

## Ideas rejected

Some familiar disciplines add nothing to Millipede or fight its restrictions, and the following
were considered and set aside.

- Validated views, in the sense of "parse, don't validate", give a slice a refinement once its
  contents are checked. A contract already returns that fact to the caller, and a slice is never
  stored, so there is nowhere for a refined slice to live that a precondition does not already
  reach. Parsers derived from format descriptions cover the rest.
- Alignment types matter where code casts pointers, and Millipede has no pointer casts and fixes
  every layout itself, so alignment never reaches a proof about a source program.
- Tracking of partly initialised buffers, as Rust's `MaybeUninit` does, has nothing to track,
  because every local has an initialiser and the root starts as zero bytes. Whether a value is
  meaningful is the length of a `Vec`.
- Volatile memory and double-fetch checks guard memory shared with another party. A Millipede
  program shares no memory with the world, and each extern's answer is a value recorded in an
  event, so a fetch cannot happen twice.
- Buffer loans, by which a buffer is lent to a device for DMA or to an asynchronous I/O ring until
  a completion returns it, need a world that holds a reference between steps and writes memory
  asynchronously. Externs take only scalars and the semantics has no asynchronous writes, so this
  would change the footing of the trace theorem and is a redesign, not a type.
- Reference counting keeps a global invariant about every place that holds a key. Generational
  handles give the same sharing with a local check and a fixed lemma, and the language has no heap
  for counted objects to live in.
- Locks and atomics have no meaning in a sequential language, and an extern that locks something
  outside the program is served by scoped acquisition and typestate.

## Mechanisms behind the candidates

Most entries are a few mechanisms in several guises, and building a mechanism once carries its
guises cheaply.

- Relation-preserving places carry the cursor, monotone counters and budgets, write-once cells and
  frozen fields, sticky failure, fields with a transition relation, permutation-only slices, the
  generations of handles and deadlines that only tighten.
- Static brands, type indices that name a Lean constant and are erased before Core, carry
  arena-branded keys, points and differences, the width of sequence numbers, the scale of
  fixed-point numbers, byte orders and flag sets, as they already carry units, typestate and
  capability tokens.
- Layout descriptions carry bitfield layouts, byte-order fields, register blocks and derived
  serialisation.
- Libraries with an abstraction function to a Lean model carry the containers, index-linked lists,
  tables derived from specifications, and the written list of a write cursor and the consumed list
  of a folding cursor.
- Ghost values, fields that hold data for proofs only, would enable wrapping sequence numbers and
  would simplify generational handles and folds that are not tied to a cursor. They are the one
  enabling mechanism here that is not cheap, because the normal form would carry state that the
  Core term lacks, and `denote_eq` would have to hold up to forgetting that state.

## Shortlist

The report ranked the following six by payoff over cost for this language, and all six are built
and proved.

1. Relation-preserving places, with `Mono`, `Budget`, frozen fields, write-once cells and fields
   with a transition relation. Generic effectful functions publish no `keeps`, and preconditions
   after a join or inside a loop are lost in a `keeps` proof.
2. Containers with abstract models, which are `Vec`, `Ring`, `SortedVec`, `Map` and `Links`. `Map`'s
   keys are words, since generic functions take no hashing or equality.
3. Write cursors, with sticky failure on top.
4. Failure atomicity. An atomic function takes no cursor, and a caller cannot cut a structure's
   field to lend it.
5. Flag sets, bitfield layouts and byte-order fields, with `mp table`. `Table E T` is open.
6. Event budgets. Nothing checks that the modules of a program agree on the classes of an extern.

Of those that ranked close behind, index-linked lists are built as `Links`, and scoped acquisition,
disjoint splits, arena-branded keys and generational handles are open. Range types, fixed-point
numbers and typed register blocks ranked lowest and the triage of `EXTENSIONS_PLAN.md` left them
out. Folding cursors, branded indices, sequence numbers, points and differences, and
permutation-only slices are open, and sequence numbers wait for ghost values.
