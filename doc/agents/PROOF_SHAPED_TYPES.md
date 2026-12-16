# Proof-shaped types

This document tracks the twenty-one candidate types and disciplines proposed to discharge recurring
low-level proof obligations by construction or fixed lemmas. Full usage of built features lives in
`doc/REFERENCE.md`.

## Built candidates

- **Write cursors & `Sticky T`** (`Meta/Slice.lean`, `SliceOps.lean`, `Lib/Writer.lean`,
  `Tests/MetaWriter.lean`): field serialisers compose by list concatenation (`w.written`); `w_ok`
  monotonicity is by discipline rather than a type.
- **Byte-order fields** (`Lib/Bytes.lean`: `BE2`–`LE8`, `Examples/Net/Ipv4.lean`): type-indexed
  `Order` with `decodeBE_encodeBE` / `decodeLE_encodeLE` round trips.
- **Flag sets, bitfield layouts & `mp table`** (`Meta/Layout.lean`, `Meta/Bits.lean`,
  `Tests/MetaLayout.lean`): enum bitsets (`Flags E`), bitfield getters/setters with frame lemmas,
  and kernel-evaluated lookup tables (`Arr.ofFn`); `Table E T` indexed by enum `E` is open.
- **Containers with abstract models** (`Lib/Vec.lean`, `Ring.lean`, `SortedVec.lean`, `Map.lean`,
  `Links.lean`): fixed-capacity containers with `toList` / `get` models and ghost invariants;
  `Map` uses word keys because generic functions lack hashing/equality interfaces.
- **Relation-preserving places** (`Meta/Relation.lean`, `Meta/Keeps.lean`, `Meta/Guard.lean`,
  `Lib/Mono.lean`, `Tests/MetaRelation.lean`): `mp guard` (`Mono`, `Budget`, `frozen`, `once`,
  `step` with `Guard.Reach`) and `Steps.recall`/`Runs.recall`; generic effectful functions publish
  no `keeps`, and unannotated loops carry only the relation.
- **Failure atomicity** (`Meta/Atomic.lean`, `Tests/MetaAtomic.lean`, `Tests/MetaAtomicSlice.lean`):
  `mp def atomic` proves `err` leaves `&mut` parameters unchanged, including cut slices of `&mut`
  arrays/slices; atomic functions take no cursor, and structure fields cannot be cut.
- **Event budgets** (`Meta/Events.lean`, `Compile/Events.lean`, `Link/Events.lean`,
  `Tests/MetaEvents.lean`): `events [c <= n]` inferred and proved down to `Link.Headline.events_within`;
  matching extern classes across modules is not yet checked.

## Open candidates

- **Disjoint splits & `chunks` of `&mut` slices:** split `&mut a[lo...<mid]` and `&mut a[mid...<hi]`;
  reaches Core borrow checker (`Exp.borrow2`-style disjointness rule).
- **Folding cursors `FoldCursor f T`:** maintain `c.acc = List.foldl f init (consumed c)` on advance.
- **Branded slice indices `Ix s`:** dependent subtype `{k : Nat // k < s.len}` bound to a slice place.
- **Arena-branded keys `Key .brand`:** prevent cross-arena key mixups (`Pool` uses plain sizes).
- **Generational handles `Handle b`:** non-linear slot-generation handles; waits for `Slots`.
- **Wrapping sequence numbers `Seq w`:** modular `before`/`dist` over unwrapped history; waits for
  ghost value fields (expensive because `denote_eq` must forget ghost state).
- **Points and differences `At c u`:** affine clock timestamps (`At c u - At c u : Q u`).
- **Permutation-only slices `&perm [T]`:** `s.swap i j` with `Perm`; needs slice-value path in guard search.
- **Scoped acquisition `with h := acquire x do` / `onError`:** elaborator desugaring inserting `release h`
  on exits.
- **Saturating operators `+|` / `-|`:** total clamping arithmetic as new `Op`s.

## Left out by triage

- **Range types `Rng lo hi`:** subsumed by refinement subtypes and interval analysis; type-computing
  arithmetic fights `STYLE.md` Lean rule 2.
- **Fixed-point numbers `Fix q`:** rounding error bounds remain manual and rational models lack Mathlib.
- **Typed register blocks `mp device`:** waits for a bare-metal target (hosted externs take scalars).

## Ideas rejected

- **Validated views:** contracts and format parsers already cover slice contents.
- **Alignment types:** Millipede has no pointer casts and fixes layouts itself.
- **Partial initialization (`MaybeUninit`):** every local is initialized and the root starts zeroed.
- **Volatile memory / double-fetch:** no shared memory with the world; externs record scalar answers.
- **DMA / async buffer loans:** externs take scalars with synchronous steps.
- **Reference counting:** no heap; generational handles serve shared references.
- **Locks and atomics:** sequential execution model; external locks use scoped acquisition and typestate.
