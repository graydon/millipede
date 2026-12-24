# Reader/Writer codec and framing standard library

This plan replaces the former `Lib/Wire.lean`, `Lib/Scan.lean`, and raw-index parsing patterns with a unified `Reader`/`Writer` codec and framing standard library, and migrates existing examples to it.

## Background: `Window`, `Reader`, `Writer`, and `StickyWriter`

- **`Window lo₀ hi₀`:** a pair of `usize` bounds `(lo, hi)` carrying the ghost proof `lo₀ ≤ lo ≤ hi ≤ hi₀ ≤ sizeMax`. Because the type tracks those bounds, a window can only narrow (`lo` moves forward, `hi` moves backward), so loops and callees get monotonicity and bounds facts without boilerplate invariants.
- **`Reader T`:** a shared slice paired with a narrowing `Window` over the unread elements, constructed with `s.reader`. A parameter `(r : &mut Reader T)` expands internally in Lean normal forms to the backing slice `r_data : Slice T` and the window `r : Window 0 r_data.len` (with final window `r' : Window r.lo r.hi` in postconditions), while contracts and loop invariants use `r.bytes` and `r'.bytes` directly without naming `r_data`.
- **`Writer T`:** an exclusive (`&mut`) slice, array, or array field paired with a `Window` (constructed with `out.writer`) whose `w.pos` (`w.lo`) is the next write index, `w.end` (`w.hi`) is the capacity limit, and `w.len` (`w.end - w.pos`) is the remaining room. `w.put x` requires the caller to prove `w.pos < w.end` (ideal for fixed-size headers checked once up front). Contracts name the written prefix via `w.bytes` / `w'.bytes` at element type or `w.written` / `w'.written` coerced to `Nat`.
- **`StickyWriter T`:** a `Writer` paired with a sticky boolean flag `w.ok` (constructed with `out.stickyWriter`, initially `true`, cleared only by `w.put`). Unlike plain `Writer`, `w.put x` on a `StickyWriter` carries no bounds precondition: if there is room it writes and advances, otherwise it clears `w.ok` to `false`. `w.finish` returns `ok w.pos` if `w.ok` remained `true` or `err ()` on overflow. Its contract composes by concatenation over `w.bytes` or `w.written` without a proof branch per write, and a `StickyWriter` can also be lent to a plain `&mut Writer` after checking room once.

## Proof layers

1. **Pure format round-trip and well-formedness:** proved on algebraic `Data` types and `List UInt8` (`parse (encode m) = some m`, length and alignment invariants), with no `usize`, `Window`, `Slice`, or offset arithmetic.
2. **Imperative-to-spec refinement:** every executable `mp def` parser and encoder mirrors its pure `Parser`/`Format` combinator structure, proving `parseExec` succeeds iff `parseSpec` succeeds with the same fields and `encodeExec` appends `encodeSpec`.
3. **Protocol safety and secrecy:** protocol state machines, monitors, replay protection, and constant-time `Secret` checks operate over typed views rather than raw byte offsets.

## Current friction

- **Naming mismatch and asymmetry:** `Cursor` and `Sticky` do not match `Writer` (`Reader` and `StickyWriter` match `Writer`), and `Reader`'s slice-returning methods (`rest`, `take`) do not distinguish returning `&[T]` from returning a child `Reader T`.
- **Flat byte-index slicing:** `Window.rest` unfolds to `(data.toList.drop lo).take (hi - lo)`, forcing `take`/`drop`/`min`/`omega`/`ext_getElem` lemmas across callers like `Examples/Ssh/Transport.lean`.
- **Overlapping stdlib modules:** `Lib/Wire.lean` (`StickyWriter`s and `Reader`s), `Lib/Scan.lean` (non-sticky `Writer`s, raw-offset `copySlice`, slice scanners), and `Lib/Writer.lean` (`StickyWriter`) overlap, expose `Writer.written : List Nat` vs `Window.rest : List UInt8`, and lack `{ℓ : Secrecy}` (`Labeled ℓ UInt8`) polymorphism.
- **No zero-copy nested frames:** `Reader` only narrows `lo` (`let x := r.takeSlice n` returns an immutable slice `&[T]`), never yielding a bounded child `Reader` (`let mut sub := r.takeReader n`) for nested frames-within-frames.
- **Spec/implementation mismatch:** separate imperative scans and pure specs force hundreds of bridge lemmas (e.g., `Transport.lean`'s `parseBanner`).

## Target architecture

### Language and Meta enablers

- Standardize type and constructor names across `Meta/`, `Lib/`, `Examples/`, `Tests/`, `scripts/`, and `doc/`:
  - `Reader` (`.reader`), `Writer` (`.writer`), `StickyWriter` (`.stickyWriter`), `Lib/BitReader.lean`, and `Examples/Features/Reader{A,B}.lean`.
- Standardize `Reader` Slice/Reader method pairs:
  - `r.restSlice` (immutable `&[T]` view of unread window, formerly `r.rest`)
  - `let x := r.takeSlice n` (immutable `&[T]` prefix of `n` elements, advancing `r`, formerly `r.take n`)
  - `let mut sub := r.takeReader n` (zero-copy narrowed child `Reader T` over first `n` elements, advancing `r`, giving `r.bytes = sub.bytes ++ r'.bytes ∧ sub.bytes.length = n`)
  - `r.advance n` and `r.dropBack n`
- Add `r.bytes` / `r'.bytes` (`Window.rest r_data r : List α`) and `w.bytes` / `w'.bytes` (`written d.toList w.lo : List α`, preserving `UInt8` rather than coercing to `Nat`) to contracts and loop invariants in `Meta/Slice.lean`, `Meta/LoopClause.lean`, and `Meta/Statements.lean`, so user contracts never name `r_data`.
- Add algebraic `Window.rest` and `written` concatenation lemmas to `Meta/SliceOps.lean` and `mp_norm` (`Meta/VcNames.lean`).

### Pure combinator spec layer (`Millipede/Lib/Parser.lean`)

- Pure `Parser α := List UInt8 → Option (α × List UInt8)`, `Format α := α → List UInt8`, and `CharClass := UInt8 → Bool`.
- Deterministic PEG/combinator grammar primitives: `tag`, `u8`, `be2`/`be4`/`be8`, `le2`/`le4`/`le8`, `take`, `framed`, `within`, `takeWhile`, `splitByte`, `takeLine`, `allSat`, `sepBy`, `guard`, and `eof`, with generic round-trip theorems proved once.

### Unified secrecy-polymorphic stdlib (`Millipede/Lib/Codec.lean`)

- Consolidates `Lib/Wire.lean`, `Lib/Scan.lean`, and `Lib/Writer.lean` into one `{ℓ : Secrecy}`-polymorphic (`Labeled ℓ UInt8`) `Reader`/`Writer`/`StickyWriter` library over `Lib/Bytes.lean` and `Lib/Parser.lean`.
- Every `Reader` combinator states `p r.bytes = some (v, r'.bytes)` (or `none ∧ r' = r`), and every `Writer` combinator states `w'.bytes = w.bytes ++ fmt v`, plus constant-time `ctEq` and `CharClass` scanners.

### Typed view layers and future `mp codec`

- Layer 1 (framing) produces zero-copy narrowed `Reader`s; Layer 2 (parsing) produces algebraic `Data` values or token streams; Layer 3 (protocol logic) never touches byte offsets. A declarative `mp codec` macro can later generate matching `Parser`, `Format`, and `Reader`/`Writer` codecs from one schema.

## Staged milestones

1. **Stage 1 (`Meta/` & rename, landed at `fc1376de`):** Renamed `Cursor` → `Reader`, `Sticky` → `StickyWriter`, and `rest`/`take` → `restSlice`/`takeSlice`; added `r.bytes`/`w.bytes` views, `let mut sub := r.takeReader n`, and `mp_norm` algebraic list lemmas; tested in `Tests/MetaSlice.lean`.
2. **Stage 2 (`Lib/Parser.lean` & `Lib/Codec.lean`, landed at `b9294aa2`):** Built the pure combinator algebra and unified `{ℓ : Secrecy}`-polymorphic `Reader`/`Writer`/`StickyWriter` stdlib with `Tests/LibCodec.lean`.
3. **Stage 3 (`Examples/Ssh/`, landed at `6916cf68` and `fa948592`):** Migrated `Ssh/{Transport,Sftp,KexAuth}.lean` onto `Lib/Parser.lean` + `Lib/Codec.lean` and deleted `Lib/Wire.lean` and `Lib/Scan.lean` (`3A`–`3C`, `6916cf68`); built clean `Ssh/{Base64,Channel,Keys}.lean` and `Tests/SshKeys.lean` on `Lib/Parser.lean` + `Lib/Codec.lean` (`3D`, `fa948592`).
4. **Stage 4 (repo-wide cleanup, landed at `fa583ffa`–`38105d21`):**
   - `4A` (`fa583ffa`): eliminated `Lib/Codec.lean` warnings and exported public bridge lemmas.
   - `4B` (`38105d21`): migrated `Examples/Kv/{KvProto,KvServer,KvClient}.lean` onto `Lib.Parser` + `Lib.Codec` and updated `scripts/test-examples.sh`.
   - `4C` (`ff1019dd`): migrated `Examples/Lz4/{Lz4Frame,Lz4Encode,Lz4}.lean` onto `Lib.Parser` + `Lib.Codec` and wired `Lib.Codec` into `GzipTool.lean` and `scripts/test-examples.sh`.
   - `4D` (`df67f2fe`): deduplicated `Codec` bridge lemmas across `Ssh/{Transport,Sftp,KexAuth}.lean` and `Tests/LibCodec.lean`.
   - `4E` (`6c9850f0`): migrated `WgProto.lean` to reuse `Lib.Parser`; documented `LineProto`/`LineServer`/`WgText` exclusions; updated `doc/REFERENCE.md`, `doc/status.md`, and this plan.
