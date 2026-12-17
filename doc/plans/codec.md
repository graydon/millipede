# Reader/Writer codec and framing standard library

This plan replaces the overlapping `Lib/Wire.lean`, `Lib/Scan.lean`, and raw-index parsing patterns with a unified `Reader`/`Writer` codec and framing standard library, and migrates all existing examples to it.

## Proof layers

1. **Pure format round-trip and well-formedness:** proved on algebraic `Data` types and `List UInt8` (`parse (encode m) = some m`, length and alignment invariants), with no `usize`, `Window`, `Slice`, or offset arithmetic.
2. **Imperative-to-spec refinement:** every executable `mp def` parser and encoder mirrors its pure `Parser`/`Format` combinator structure, proving `parseExec` succeeds iff `parseSpec` succeeds with the same fields and `encodeExec` appends `encodeSpec`.
3. **Protocol safety and secrecy:** protocol state machines, monitors, replay protection, and constant-time `Secret` checks operate over typed views rather than raw byte offsets.

## Current friction

- **Naming mismatch:** `Cursor` pairs asymmetrically with `Writer` (`Reader` matches `Writer`).
- **Flat byte-index slicing:** `Window.rest` unfolds to `(data.toList.drop lo).take (hi - lo)`, forcing `take`/`drop`/`min`/`omega`/`ext_getElem` lemmas across callers like `Examples/Ssh/Transport.lean`.
- **Overlapping stdlib modules:** `Lib/Wire.lean` (sticky `Writer`s and `Cursor` readers), `Lib/Scan.lean` (non-sticky `Writer`s, raw-offset `copySlice`, slice scanners), and `Lib/Writer.lean` (`Sticky`) overlap, expose `Writer.written : List Nat` vs `Window.rest : List UInt8`, and lack `{ℓ : Secrecy}` (`Labeled ℓ UInt8`) polymorphism.
- **No zero-copy nested frames:** `Reader` only narrows `lo` (`take` returns a `Slice`), never yielding a bounded child `Reader` (`let mut sub := r.frame n`) for nested frames-within-frames.
- **Spec/implementation mismatch:** separate imperative scans and pure specs force hundreds of bridge lemmas (e.g., `Transport.lean`'s `parseBanner`).

## Target architecture

### Language and Meta enablers

- Rename `Millipede.Cursor` to `Millipede.Reader`, `.cursor` to `.reader`, `Lib/BitCursor.lean` to `Lib/BitReader.lean`, and `Examples/Features/Cursor{A,B}.lean` to `Reader{A,B}.lean`.
- Add `r.bytes` / `r'.bytes` (`Window.rest r_data r : List α`) and `w.bytes` / `w'.bytes` (`written d.toList w.lo : List α`, preserving `UInt8` rather than coercing to `Nat`) to contracts and loop invariants in `Meta/Slice.lean`, `Meta/LoopClause.lean`, and `Meta/Statements.lean`.
- Add zero-copy nested framing `let mut sub := r.frame n` in `Meta/Slice.lean`, binding `sub_data := &r_data[r.lo...<r.lo+n]` and `sub := Window 0 sub_data.len` while advancing `r` to `r.lo + n...<r.hi`, so `r_old.bytes = sub.bytes ++ r_new.bytes ∧ sub.bytes.length = n`.
- Add algebraic `Window.rest` and `written` concatenation lemmas to `Meta/SliceOps.lean` and `mp_norm` (`Meta/VcNames.lean`).

### Pure combinator spec layer (`Millipede/Lib/Parser.lean`)

- Pure `Parser α := List UInt8 → Option (α × List UInt8)`, `Format α := α → List UInt8`, and `CharClass := UInt8 → Bool`.
- Deterministic PEG/combinator primitives: `tag`, `u8`, `be2`/`be4`/`be8`, `le2`/`le4`/`le8`, `take`, `framed`, `within`, `takeWhile`, `splitByte`, `takeLine`, `allSat`, `sepBy`, `guard`, and `eof`, with generic round-trip theorems proved once.

### Unified secrecy-polymorphic stdlib (`Millipede/Lib/Codec.lean`)

- Consolidates `Lib/Wire.lean`, `Lib/Scan.lean`, and `Lib/Writer.lean` into one `{ℓ : Secrecy}`-polymorphic (`Labeled ℓ UInt8`) `Reader`/`Writer`/`Sticky` library over `Lib/Bytes.lean` and `Lib/Parser.lean`.
- Every `Reader` combinator states `p r.bytes = some (v, r'.bytes)` (or `none ∧ r' = r`), and every `Writer` combinator states `w'.bytes = w.bytes ++ fmt v`, plus constant-time `ctEq` and `CharClass` scanners.

### Typed view layers and future `mp codec`

- Layer 1 (framing) produces zero-copy narrowed `Reader`s; Layer 2 (parsing) produces algebraic `Data` values or token streams; Layer 3 (protocol logic) never touches byte offsets. A declarative `mp codec` macro can later generate matching `Parser`, `Format`, and `Reader`/`Writer` codecs from one schema.

## Staged milestones

1. **Stage 1 (`Meta/` & rename):** Rename `Cursor` → `Reader` across `Meta/`, `Lib/`, `Examples/`, `Tests/`, `scripts/`, and `doc/`; add `r.bytes`/`w.bytes` views, `let mut sub := r.frame n`, and `mp_norm` algebraic list lemmas; test in `Tests/MetaSlice.lean`.
2. **Stage 2 (`Lib/Parser.lean` & `Lib/Codec.lean`):** Build the pure combinator algebra and unified `{ℓ : Secrecy}`-polymorphic `Reader`/`Writer`/`Sticky` stdlib with `Tests/LibCodec.lean`.
3. **Stage 3 (`Examples/Ssh/`):** Aggressively migrate `Ssh/{Transport,Sftp,KexAuth}.lean` onto `Lib/Parser.lean` + `Lib/Codec.lean`, and build clean `Ssh/{Base64,Channel,Keys}.lean` (retiring `archive/p3-10-keys-v1`).
4. **Stage 4 (repo-wide cleanup):** Migrate remaining callers (`Kv`, `Lz4`, `Net`, `Wg`, `Servers`, `Gzip`) off `Lib/Wire.lean`, `Lib/Scan.lean`, and raw-index parsing; delete `Lib/Wire.lean` and `Lib/Scan.lean`; update `doc/REFERENCE.md` and `doc/status.md`.
