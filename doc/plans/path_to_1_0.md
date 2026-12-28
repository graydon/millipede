# Path to 1.0: Maturity Assessment and Architectural Plan

**Snapshot (`main` at `8769a73b`):** `141,666` compiler LOC, `29,198` stdlib LOC, `72,026` examples LOC, `17,072` tests LOC. Zero `sorry`, zero custom axioms, zero unproved open claims across all 6 targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`, `x86_64-windows`).

## Bottom-line verdict

**Keep the verified compiler core; rework the front/user/proof-ergonomics layer.**

Throwing out the codebase to start over would waste 6–12 months of verified compiler infrastructure (`Core -> Flat -> Lin -> Opt -> RegAlloc -> SelKit -> Object -> Link -> Headline`) that already enforces strict separate compilation (`CompiledUnit`, `checkSealed`, `test-modularity`, `test-meta-audit`, `test-ref-guard`) and proves machine-code soundness across 6 targets. What is still immature is everything around **usability at scale**: elaboration latency, proof readability/fragility, TCB isolation, end-to-end constant-time, codegen optimization, OS/stdlib breadth, and developer UX.

---

## What is solid vs. PoC

| Area | Current state | Verdict |
|---|---|---|
| Core -> Machine compiler & `Headline` | Zero `sorry`/axioms, 6 targets, modular, tested | **Solid foundation — keep** |
| Separate compilation & modularity guards | Enforced by kernel + CI + git hooks | **Solid — keep** |
| `Lib/Crypto` + `Codec`/`Parser` + `try?` | Clean surface, real RFC/FIPS refinements | **Solid core, needs consolidation** |
| SSH / WireGuard examples | Real protocols & security trace proofs | **Strong validation, heavy to maintain** |
| `Meta/` elaborator speed & proof ergonomics | `~12m` large files, fragile proofs, `24.4k` raw lines (`52` files) | **Immature / biggest bottleneck** |
| Backend codegen & cost bounds | `~gcc -O0.5` (ChaCha20: 407 vs. 305 instrs), loose step bounds, no SIMD | **Functional PoC — needs real optimizer** |
| End-to-end constant-time | Proved in Core (`CtSound`), `NEXT-CT-Lower` in flight for Flat | **Half-built** |
| TCB isolation & ISA validation | Mixed across `141.7k` LOC, hand-tested `Sem.lean` | **Needs structural cleanup for 1.0** |
| OS runtime (`sys.c`), stdlib breadth, CLI/UX | Bash glue + C shims + raw Lean errors | **PoC — needs productization** |

---

## Serious flaws and missing pieces for 1.0

1. **Elaboration speed and scaling on large stateful programs:** Even after `#1–#6`, `SshServer.lean` (~2,000 lines) takes `~12` minutes and produces a `~97 MiB` `.olean.private` (`Wg.lean` `~13m`). Root cause: `Meta/` symbolically pushes huge CPS normal forms over giant flat state structs (`50–60` fields) through `dsimp` and `grind`.
2. **Proof readability and fragility under edits:** `mp def` code now reads cleanly, but proofs do not (`Lib/Crypto/MlDsa.lean` `+2,760` lines for verify; `WgResponder.lean` `+1,700` lines). Protocol proofs rely on long `simp only [...]` lists, manual loop invariants, and `Scalar`/`Vector` arithmetic choreography that breaks when business logic changes.
3. **TCB auditability and ISA model validation:** Trusted definitions (`Core/Sem`, `Target/*/Sem`, `Object/Loader`, `Backend/SyscallAbi`, `Headline.Statement`, `Meta/`) are interleaved across `141.7k` LOC instead of isolated in a reviewable `5–8k` LOC `Tcb/` layer. `Sem.lean` is validated by execution/ABI tests rather than cross-checked against Sail or heavy random differential fuzzing.
4. **Constant-time stops at Core:** `Compile/CtSound.lean` proves leakage-trace noninterference in Core (`NEXT-CT-Lower` is extending to Flat), not yet through `Lin`, `Opt`, `RegAlloc`, and `SelKit`.
5. **Generated code quality and loose cost bounds:** Roughly `gcc -O0.5` / weak `-O1` (excess 32-bit masking, spill/reload traffic, no loop-carried regalloc/copyprop, single-pass inlining, no SIMD). Headline step bounds remain generous (`span * 2 * maxInstrLen` per tick) and separate from `mp def`'s `cost` clause (`doc/agents/NEXT.md`).
6. **Language, stdlib, and OS-boundary gaps:** Missing surface `Exp.borrow2` (`split_at_mut`), RAII / scoped cleanup (`with` / linear drop), traits or generic `inline`, `Ty.slots`, concurrency beyond single-threaded `init`/`step` reactors, and `mp build` C-link syntax; thin non-crypto stdlib (`Utf8`/`Fmt`, `Fs`/`Path`, `Net`/`Poll`, `Cli`); unverified `scripts/examples/sys.c` shims and missing Windows `CHeadline`.
7. **Developer UX and packaging:** No standalone `millipede` CLI, package/build UX, or domain-level diagnostics for borrow/label/`grind` failures.

---

## Deep dive 1: Frame-rule reasoning vs. `O(N^2)` field-preservation lemmas

### What `#5a` and `#5b` do — and don't do
- **`#5a` (`Perf-OpaqueSetters`, landed):** `Millipede/Meta/Derive.lean` (`structSetters`, lines 55–88) stopped inline constructor updates on structs with `>= 20` fields from duplicating the entire record term on every field write, emitting opaque `T.set_<f>` setters plus `setterProj` (`dsimproc` in `Meta/Proofs.lean`). However, `structSetters` **still emits `N^2` `@[grind =]` projection theorems** (`3,481` for 59-field `ServerRoot`, `2,500` for 50-field `ClientRoot`), and callers still reason over monolithic `ServerRoot -> ServerRoot` specs that explicitly mention untouched fields (`s'.hostSk = s.hostSk ∧ ...`).
- **`#5b` (sub-structing in `Track 2S Pass S1`, running):** Splitting `ServerRoot`/`ClientRoot` into `< 18`-field sub-structs mitigates the constant factor ($59^2 \to 4 \times 15^2$), but is still an $O(N^2)$ mitigation, not an architectural fix.

### What real frame-rule reasoning looks like
1. **Lens / footprint-framed callee specs:** Instead of passing whole `ServerRoot` and asserting every untouched field equals its old value, give callees a small footprint/lens `(get, set)` over only the state they mutate (e.g. `SftpState` or `TransportState`) and prove one generic **`O(1)` frame theorem** once in the library:
   > If `f` mutates only lens `L` and predicate `I` depends only on fields disjoint from `L` (`Independent I L`), then `⦃ P ∧ I ⦄ f ⦃ Q ∧ I ⦄` follows automatically without `grind` or the caller ever inspecting `I` or untouched fields.
2. **Replace `N^2` `@[grind =]` lemmas with a simproc + disjoint-lens algebra:** `setterProj` already reduces `(T.set_f s v).g` without theorems when `g` is syntactic. For symbolic reasoning over `s' = ...`, a small `DisjointLens` / `Modifies` predicate + one `simproc` replaces all `N^2` per-field lemmas with $O(1)$ library theorems.

---

## Deep dive 2: Building a tuned Millipede tactic library

`Millipede/Meta/ProofTactics.lean` is currently **79 lines** containing only three compiler-internal macros (`grows`, `sites_within`, `core_eval`). User programs have no domain-specific tactic library, so every crypto/protocol file falls back to raw `simp only [...]`, `grind`, and manual `Nat`/`BitVec` arithmetic.

Under `doc/decisions.md`, syntax and macros belong strictly in `Millipede/Meta/` (so user modules stay macro-free and modular). A 1.0 tactic library should live in `Millipede/Meta/ProofTactics.lean` (or `Millipede/Meta/Tactics/*.lean`) and provide:

1. **Curated `@[mp_*]` simp/grind sets** (`mp_slice`, `mp_scalar`, `mp_state`) instead of forcing users to repeat 20-lemma `simp only [Slice.len, Vector.getElem_set_self, Scalar.toNat_usize, ...]` lists.
2. **Five composable domain tactics:**
   - `mp_step` / `mp_vc`: deterministic VC/WP normalization + frame splitting before touching `grind`.
   - **Upgraded `mp_loop`**: invariant template synthesis for index/cursor/accumulator loops (`for i in 0...<n`) that preserves untouched slices/fields automatically.
   - `mp_bytes`: canonical encode/decode, endianness (`u32BE`/`u64BE`), and slice-split/bounds discharge.
   - `mp_bv` / `mp_arith`: bounded `UInt64`/`USize` arithmetic normalization + targeted `omega`/`bv_decide` fallback.
   - `mp_frame`: automated footprint/independence discharge for calls and loops.
3. **Stability discipline:** Never match on generated binder names or goal numbering; gate every change against a benchmark measuring **proof LOC** and **elaboration time** on `Codec`, `Sha256`, `MlKem`, `Wg`, and `Ssh`.

---

## Deep dive 3: Abstraction boundaries between functional specs and implementations

To keep proofs readable and resilient to edits across **libraries, examples, and compiler proofs**, raise abstraction barriers to two explicit levels:
- **Level 1 — Layout abstraction (`Arr UInt8 N` + `len` -> `List UInt8` / `Nat` / `Option`):** hides scratch arrays, fixed capacities, and struct splits behind `LowState.model`.
- **Level 2 — Semantic / domain abstraction (`List UInt8` -> typed domain objects):** where bytes or indices represent structured entities, lift further into domain types (`SshMsg`, `KexInit`, `RelPath`, `AccessMode`, `IpAddr`, `CidrPrefix`, `WgWireMsg`, or internal `List Token` in `Gzip`/`Lz4`) so top-level theorems read like the RFC/security spec without mentioning raw bytes.

Four concrete boundaries carry this through the stack:

1. **State View / Representation Abstraction (`LowState.model : LowState -> AbstractModel`):** Every low-level root/sub-struct exposes a pure mathematical projection (partially done in `WgProto`, e.g., peer tables -> `Option SessionKeys`, byte arrays -> `List UInt8`). Protocol invariants are stated over `AbstractModel`; changing low-level array packing or struct layout only breaks the local `model` refinement lemma, not downstream trace proofs.
2. **Codec / Wire-Format Round-Trip Boundary (`WireCodec T`):** Bundle `parse`, `serialize`, `serialize_parse` round-trip, and `parse_canonical` (non-malleability) behind one structure per packet/message family. State-machine proofs operate purely on typed messages (`KexInit`, `SftpOpen`, `WgInit`), never raw byte offsets.
3. **Effect / Trace Refinement Boundary:** Low-level I/O wrappers refine raw syscalls (`mp_open_beneath`, `fdPwrite`, `mp_send`) to typed domain events (`FsEvent`, `NetEvent`, `AuthEvent`) once at the I/O boundary. Security theorems (`A1`–`A4`, `C2`–`C5`) are proved over typed event traces and lifted to `Headline.Holds` via one reusable bridge theorem.
4. **Pure Algorithm & Compiler-Proof Algebraic Boundaries:** Already proven in `Lib/Crypto/` (`Sha256`, `Rfc8439`, `MlKem`, `MlDsa`); extend to `Gzip`/`Lz4` (`List Token` between LZ77 and Huffman/bitstream) and **inside the compiler itself** (`Compile/`, `Backend/`, `Object/`, `Target/`, `Link/`), isolating concrete list/index/byte/cell-offset encodings behind algebraic store, frame, register-map, and relocation-view lemmas.

---

## Deep dive 4: Simplifying `Millipede/Meta/` (start from scratch?)

`Millipede/Meta/` is currently **52 files, `24,357` raw lines (`17,645` code LOC)**. Nearly half (`46%`) sits in just 7 files:
- `Program.lean` (`2,315`), `Translate.lean` (`1,901`), `Unit.lean` (`1,685`), `Proofs.lean` (`1,667`), `Check.lean` (`1,544`), `Label.lean` (`1,200`), `Statements.lean` (`968`), plus `~20` DSL feature micro-modules (`TwoParty`, `MonitorStep`, `Guard`, `Units`, `Quantity`, `Capability`, `Relation`, etc.).

**Verdict: Do NOT rewrite `Meta/` from scratch.** Keep the modularity/TCB core (`Sealed.lean`, `Unit.lean`, `Registry.lean`, `Foreign.lean`, and all of `Core`/`Compile`/`Backend`/`Target`/`Link`), and execute a **targeted 2-layer split + surgical v2 of the `mp def` front half**:

1. **Split `MetaCore/` (small, auditable TCB-facing kernel interface) from `MetaSugar/` + library code:** Move high-level DSL/protocol/units machinery (`TwoParty`, `MonitorStep`, `Guard`, `Units`, `Quantity`, `Capability`, `Relation`, `Codec`) out of `Program.lean` and core `mp def` elaboration into library-level definitions or an optional sugar layer. That cuts `Program.lean` by >60% and isolates what an auditor must trust.
2. **Eliminate duplicate Meta-level checking (`Check.lean` + `Label.lean` = `2,744` lines):** Right now `Meta/` re-implements type, borrow, and label checks before `Core` checks them again. Elaborating directly to span-annotated `Core` and mapping verified `Compile/{Check,Borrow,LabelCheck}` diagnostics back to source spans removes thousands of duplicated lines.
3. **Unify pure and effectful WP/Hoare judgments and retire legacy `keeps` paths** (`Statements.lean` / `Proofs.lean` / `Keeps.lean` / `Effect.lean`), keeping one clean `Post` + footprint judgment.
4. **Keep `Typed.Exp.denote` + `partialEval` + `Eq.refl` `denote_eq` intact:** As documented in `doc/decisions/elaborator.md`, `Typed.Exp.agrees` in `Millipede/Translate/Sound.lean` derives `f.denote_eq` from a single kernel-checked `Eq.refl` equating `f` to `dsimp`-normalized `Typed.Exp.denote`, reusing the typed interpreter semantics directly. Replacing `partialEval` with direct monadic emission would break definitional `Eq.refl` equality (monad laws hold only propositionally), so `Translate.lean`'s verified `partialEval` architecture stays.

---

## Phased roadmap to 1.0

1. **Phase 1 — Edit-verify loop & proof ergonomics (highest ROI):** Sub-structing + frame-rule reasoning (`O(1)` frame lemmas), `ProofTactics` library, `MetaCore/` vs. `MetaSugar/` split, `Exp.borrow2` + scoped `with`/cleanup syntax, and actionable `mp def` error messages.
2. **Phase 2 — TCB & end-to-end security:** Extend `CtSound` from Flat through `Lin`/`Opt`/`RegAlloc`/`SelKit` to machine code; isolate `5–8k` LOC `Tcb/` directory; fuzz/cross-check `Target/*/Sem.lean` against QEMU/Sail; shrink `sys.c` and close Windows `CHeadline`.
3. **Phase 3 — Codegen, stdlib & tooling:** Loop-aware `Backend/Pipeline/` copyprop/regalloc + unified `sizeCost` bounds; expand `Millipede/Lib/` (`Crypto`, `Fs`/`Path`, `Net`/`Poll`, `Utf8`/`Fmt`, `Cli`, `Ty.slots` `Handle`); ship a standalone `millipede` CLI and user manual.

---

## Scheduled 1.0 subagent plans

1. **`Track 1.0-Tactics` (`taskset -c 0-5`, running):**
   - *Scope:* Expand `Millipede/Meta/ProofTactics.lean` (keeping all syntax/macros strictly inside `Millipede/Meta/` per `doc/decisions.md`) + add `Millipede/Lib/Proof.lean` with curated lemma sets (`mp_slice`, `mp_scalar`, `mp_state`) and composable user tactics (`mp_step`/`mp_vc`, `mp_bytes`, `mp_arith`, `mp_frame`). Add `Millipede/Tests/ProofTactics.lean` and migrate `Millipede/Examples/Lz4/{Lz4DecodeProof,Lz4EncodeProof}.lean` as a dogfood benchmark measuring proof LOC reduction.
   - *Gate:* `lake build Millipede Millipede.Tests.ProofTactics Millipede.Examples.Lz4`, `test-modularity.sh`, `test-meta-audit.sh`, `audit.sh`.

2. **`Track 1.0-Boundaries` (`research`, running):**
   - *Scope:* Survey `Millipede/Examples/{Ssh,Wg,Gzip,Lz4}` and `Millipede/Lib/` and produce a concrete module-by-module Abstraction Boundaries Design Proposal (`doc/plans/abstraction_boundaries.md`) specifying exact `model`, `WireCodec`, and `DomainEvent` types, before/after theorem signatures, and payoff estimates for user review.

3. **`Track 1.0-MetaProgram` (Stage D1, `taskset -c 30-35`, running):**
   - *Scope:* Simplify `Millipede/Meta/Program.lean` (`2,315` lines) by extracting non-meta Core/Link bridge lemmas out of `Meta/` into `Millipede/Link/ProgramBridge.lean` (or `Millipede/Meta/ProgramProofs.lean`), decomposing 696-line `buildProgramBridge` into `<= 120`-line helpers, and auditing `TwoParty`/`MonitorStep`/`GuardCommand`/`Units`/`Quantity` for clean separation from core `Meta/`.
   - *Gate:* `lake build Millipede Millipede.Tests.Meta Millipede.Examples.Features.MultiUnit`, `test-modularity.sh`, `test-meta-audit.sh`, `test-elab-lib.sh`, `audit.sh`.

4. **`Track 1.0-FrameRule` (`taskset -c 6-11`, queued immediately after `Hygiene-MetaAndLock` lands):**
   - *Scope:* Replace $O(N^2)$ `@[grind =]` setter lemmas in `Millipede/Meta/Derive.lean` (`structSetters`) with $O(N)$ `T.set_<f>` + `simproc` / disjoint-lens algebra, add generic `Lens` + `Independent` + $O(1)$ frame theorem (`Millipede/Meta/Frame.lean`), wire footprint framing into `Keeps.lean`/`Proofs.lean`, and add `Millipede/Tests/MetaFrame.lean` benchmarking 40-field struct elaboration and proof scaling.
   - *Gate:* `lake build Millipede Millipede.Tests.MetaFrame Millipede.Tests.Meta`, `test-elab-time.sh`, `test-modularity.sh`, `test-meta-audit.sh`, `audit.sh`.

5. **`Track 1.0-MetaUnify` (Stage D2, queued after `1.0-FrameRule`):**
   - *Scope:* Unify pure and effectful WP/Hoare plumbing across `Statements.lean`, `Proofs.lean`, `Keeps.lean`, and `Effect.lean`, retiring legacy `keeps` paths.

6. **`Track 1.0-MetaCheckDedup` (Stage D3, queued after `1.0-MetaUnify`):**
   - *Scope:* Reduce duplicate checking in `Meta/Check.lean` (`1,544` lines) + `Meta/Label.lean` (`1,200` lines) by delegating to span-annotated verified `Compile/{Check,Borrow,LabelCheck}`.
