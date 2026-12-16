# Plan for the extensions round

This document records the triage decisions and the owner's verdicts from the extensions round
and subsequent post-round work. See `WORKLIST.md` for active and queued phases.

## Triage summary

Built at scale: generic structures and nested generic calls, write cursors with sticky failure,
byte-order fields, bitfields, flag sets, `mp table`, extern contracts, trace invariants, protocol
monitors, relation-preserving places (`Mono`, `Budget`, `once`, `frozen`, `step`), failure
atomicity, event budgets, and constant-time information-flow labels.

Deferred or cut: generators (deferred; index loops cover iteration), derived serialisation of Core's
padded layout (cut; byte-order fields/bitfields/cursors fit real formats), >2-party session types
(cut in favor of two-party monitor projection), and range types, fixed-point, and register blocks
(left out). Scoped acquisition, disjoint splits, folding cursors, branded indices/keys,
generational handles, sequence numbers, points/differences, and `&perm` slices remain open.

## Results for the owner

The extensions round closed on 2026-12-14 with all agents merged (`79,561` library lines at close,
under the `100,000` ceiling). Two obsolete guard files, `scripts/lib/meta-files.txt` and
`scripts/lib/lakefile-roots.pl`, are no longer read by any script; whether to delete them is the
owner's call.

- **Lin optimiser passes (`OF`, `CP`, `BX`, `BX2`, `SR`, `LICM`, `Unroll`):** keep. Seven passes run
  in `Backend/Pipeline/` (five validator-checked with soundness proofs, two proved directly).
  `kindOf` and `capped` halved runtime under unrolling; `Licm*` and `Unroll*` total 3,055 lines
  elaborating in 16 s.
- **`SL2` (public slice lengths over Core):** keep (`-175` lines). `TypeSound.fn_typed` exposes
  slice lengths so `Blake2s`, `Hkdf`, and `Wg*` take slices directly.
- **`PM` and `AutoInline`:** keep. Unadorned `mp def` is private by default, blanket `public section`
  is forbidden in modules with `mp def`, and small private concrete functions (`<= 32` Core nodes)
  inline within their module without leaking bodies.
- **RV64 C-ABI 32-bit sign extension:** keep. `Flat.Stmt.call` / `Lin.Instr.call` carry `cCall`,
  78-case `test-abi.sh` passes (1,653 checks, 14/14 seeded bugs caught).
- **`Gaps A` & `Gaps B`:** keep. Pre-Core constant folding, checked constant ops, `Nat` scalar
  conversions, `Char` constants, `&⟨…⟩` places, slicing static array fields, `Data.Fits` on
  `Result`/pairs (`mp_split_admits`), slice-loop symbolic cost, and atomic field lending all work.
- **`Gzip` (RFC 1951/1952):** proved (`Deflate.*`, `GzipTool.gzip_encodes` -> `GzipTraceOk`,
  `Huffman.*`, `InflateProof.inflate_runSliding_*`) with the 3 standard axioms; `Gzip.readMember`
  proved safe.
- **Move Examples & cycle-time janitors:** keep. 116 example modules organized into 11 project
  subdirectories (`Millipede/Examples/`); `gate.sh` 3.5–4.5 min, `wg.lean` 9.7 s, `test-examples.sh`
  56.4 s, zero compiler warnings (`91,078` LOC before Batch 1a).
- **`F7` (event budgets):** keep (~540 lines). Proved to the machine; extern classes are not yet
  checked to agree across modules.
- **`F8`, `G3`, `L1` (labels & constant time):** keep. Label polymorphism and Core noninterference
  (`LabelSound.Statement`) proved with public slice-parameter lengths; `AEAD` checked except two
  one-line release helpers. Open: `declassify`/`endorse` functions are trusted, secret local array
  slices keep secret length over Core, and constant time has no theorem.
- **`F6`, `H1` (failure atomicity):** keep. Proved for pure, generic, effectful, and cut-slice
  callees; atomic functions take no cursor, and structure fields cannot be cut.
- **`F4`, `F9`, `F10`, `S1` (monitors, trace contracts, two-party protocols):** keep. Line server
  and KV server (`kvGlobal` projected via `Monitor.project_coupled`) proved on the machine;
  `grind` runs `monitor_step` across joins/loops, though large `events` clauses in loops are
  dropped from `keeps` as a heuristic.
- **`N2`, `N3`, `G1`, `H4` (C headline & AAPCS64):** proved across x86-64, AArch64, and RISC-V 64,
  including `x8` hidden-result convention (62-case ABI harness).
- **`F1`, `G4`, `H2` (generics):** keep. Generic structs, nested generic calls, lent views
  (slices/writers/cursors), and headline composition for generic-only or concrete-only modules
  work. Open: `usize` prohibited in type arguments, mixed generic+concrete module headline gap, and
  generic leaf cost estimates are 100–1,600x loose without interfaces or inline generics.
- **`F3` (byte-order, bitfields, flag sets, `mp table`):** keep. Ones'-complement sums remain
  tactic-heavy (~35 s); `Table E T` left open.
- **`F5`, `G2` (relation-preserving places):** keep (`Mono`, `Budget`, `frozen`, `once`, `step`).
  Open: generic effectful functions publish no `keeps`, and unannotated loops carry only the
  relation.
- **`N1`, `N5`, `H5` (cost bounds):** proved (additive across calls; linear in argument sizes for
  `H5`). Open: `Driver.chargedCost` coefficient is `2 * length` per Lin step, `mp def` `cost`
  clause is separate from `Core.Decl.sizeCost`, and `crcTab.make` dominates `Udp` bounds.
- **`F2`, `C1`, `C2`, `E3` (writers, containers, LRU):** keep. `Sticky` writers (>32 writes need
  splitting for `grind`), `Vec`/`Ring`/`SortedVec`/`Map`/`Links` proved; `LruRefine` refines an
  LRU list model in 314 lines.
- **`G5` (test library imports):** fixed via non-precompiled test library.
- **`I1` (inliner):** keep (1,478 lines). Passes `&mut` slices and warns on non-inlined `inline`
  functions; nested inlining not done.
- **`N4` (cleanups):** `-663` lines; x86-64 reactor and selection use generic interfaces.
- **`V1`, `V2`, `V3` (vcgen ergonomics):** keep. Loop invariants at loops, branch-path goal names,
  and source-named hypotheses; loop values and match binders remain positional.
- **`H3` (`usize` = `Nat`):** keep. `omega` reads size comparisons directly; `mp def` still adds
  `x < 2^32` preconditions and ghost bounds in structs pending an `Exp.sound` fit invariant.
- **`E1`, `L2` (LZ4):** proved (`decodeBlock` vs spec, round-trip, encoder within liblz4 bound);
  frame format and GF(2) CRC-32 trailer unproved.
- **`E2` (AEAD RFC 8439):** proved (`aeadSeal`/`aeadOpen` and round-trip), ~750 lines of plumbing.
- **`D1`, `G1` (DEFLATE / gzip):** `gunzip`/`gzip` safe and interoperating on up to 1.9 MB corpus;
  early `G1` partial RFC proofs superseded by `Gzip` above.
- **`E4` (KV server model refinement):** proved (~1,030 example lines); multi-connection and crash
  states outside trace model.
- **`C3` (WireGuard primitives):** BLAKE2s compression and X25519 field ops proved in constant-time
  mode; block loops, inversion, and ladder tested only; SHA-256 not needed.
- **`X1` (bulk I/O & sockets):** keep (`Lib.Sys`, `Lib.Io`, `Lib.Args`, x86-64 4–6 arg syscalls).
  Bulk externs carry no contracts.
- **`E5`, `B1` (build & elaboration speed):** keep (clean build ~590 s > 5 min budget; `decodeBlock`
  ~250 s and whole-library plugin load ~245 s remain the main bottlenecks).
- **`W1`, `W2`, `W3`, `WR`, `WI` (WireGuard):** keep as example (`wg` initiator/responder, 16 peers,
  `AllowedIPs` longest-prefix proved, roaming, cookies, rekeying, boringtun + kernel TUN tested).
  Open: Noise key schedule tested only, monitor checks type byte not payload validity, keys sit in
  root as public bytes, per-packet TUN/UDP CPU 20–50x boringtun.
- **`O1`, `O2`, `CG1` (codegen & performance):** keep. `mulHi` cut X25519 gap to 5.2x OpenSSL;
  `aeadSeal` at 43 MB/s (8.8x slower than scalar OpenSSL); ChaCha20 double round 407 insns vs 305
  `gcc -O1`.
- **`LIT`, `INT` (literals, `Int64`/`UInt32`):** keep (`"..."`, `#b"..."`, `#x"..."`, `&"..."`,
  signed/32-bit lowering); `Int32` and remaining signed intervals went to `INT2`.
- **Idiom cleanup:** keep. Exposed gaps in scalar `match` (`MS` -> `if` chains; `St.switch` dead),
  `abbrev` expansion in `omega`/`vcgen` (`NC`), enum fields in lent records, slice `for`-loop
  costs, `atomic` on cursors/struct fields, constant folding, and secret local array slice lengths.
- **`P1`, `P2`, `P3` (scale pilots: KV, AEAD, LZ4):** proved/interoperating; showed label
  polymorphism need (`P2`), atomic slice need (`P2`), linear-cost loop shape (`P3`), and
  single-call `keeps`/monitor proof friction (`P1`, later improved by `F9`/`F10`).
