# Proof Abstraction Roadmap

With all eight compiler directories (`Millipede/{Backend,Compile,Core,Link,Meta,Object,Target,Translate}`)
ratcheted into `ENFORCED_DIRS` at 0 readability findings and 100% `lean-fmt`, compiler LOC stands at
210,139 (`32,566` `Struct/Ifc`, `42,345` `Defs/Code`, `32,481` `ThmStmts`, `102,613` `Proofs`).

The next phase raises the mathematical abstraction level of the proofs themselves so proofs read as
compositional algebra, Hoare logic, and parametric instantiations rather than low-level operational
stepping and per-lemma wrapper plumbing. A compiler-wide survey identified 18 high-leverage
abstractions estimated to remove **~39,000–54,000 LOC** (including hundreds of ad-hoc single-use
private structures) while strengthening legibility and maintainability.

## Guiding Rules

- **Upstream abstraction first, then consumers:** land each reusable abstraction in its own clean
  module or section before migrating leaf files.
- **Keep 8/8 enforcement green:** every commit passes `lean-fmt`, `lean-readability.py --enforced`
  (0 findings, 0 new `-- readability-allow` escapes), `scripts/test-elab-lib.sh`, and independent
  cold-reader soundness review before merge.
- **Preserve theorem strength and modularity:** zero weakening of public theorems, zero whole-program
  operations, zero new axioms (`sorry`/`axiom`/`native_decide`/`bv_decide`).

## Wave 1: Zero-Conflict Leaf & Self-Contained Abstractions (est. -4,100 to -5,900 LOC)

| Track | Abstraction | Primary Files | Est. LOC Saved |
|---|---|---|---:|
| `Abs-1a-SelOverlay` | `SelTarget.Overlay` step-override functor (`laws`, `patterns`, `runsIn_iff`, `selectCorrectWithin`) | `Backend/SelOverlay.lean`, `Target/A64/MacosProofs.lean`, `Target/X64/WindowsTarget.lean` | 1,300–1,600 |
| `Abs-1b-ObjectWire` | Declarative `Wire.Record` readback codec + generic `placeAligned` / `PartList` layout algebra | `Object/{Bytes,Wire,*ReadProofs,*LoadProofs,Dwarf}.lean` | 1,800–2,800 |
| `Abs-1c-TranslateCpsWP` | CPS weakest-precondition `CpsWP` + composable `CpsLens` optic + `SimStep` | `Translate/Sound.lean` | 1,000–1,500 |

## Wave 2: Core Math, Hoare Backbones & Duplicate Elimination (est. -10,100 to -14,200 LOC)

| Track | Abstraction | Primary Files | Est. LOC Saved |
|---|---|---|---:|
| `Abs-2a-LowerSimLimb64` | `BitVec 32 × BitVec 32 ≃ BitVec 64` homomorphism (`lo32`, `hi32`, `pair64`) + `LowerScalar.binWord_correct` reuse | `Compile/LowerSimLimb64.lean`, `LowerSimWide*.lean`, `LowerSimChecked.lean`, `LowerSimLoop.lean`, `LowerSimFnEntry.lean` | 2,200–3,200 |
| `Abs-2b-LowerSimHoare` | `FlatSpec` Hoare triples with explicit write-footprints (`FramePreserved`, `FlatSpec.frame`, `of_pure`, `loopCount`) | `Compile/LowerSimHoare.lean`, `LowerSimWide*.lean`, `LowerSimChecked.lean`, `LowerSimValueProofs.lean` | 3,500–5,000 |
| `Abs-2c-LabelCheckUnify` | Delete duplicate `VisitRun`/`VisitsOk` (use `TypeSound.Typed`), unify `check`/`checkLens` into `checkMode`, add `lock_branch` / `lock_iterate_rel` | `Compile/LabelCheck.lean`, `LabelSound{Run,Lock,Fn}.lean`, `CtSound.lean` | 1,100–1,600 |
| `Abs-2d-CoreFoundations` | `Core/MonadInv` (`invert_ok`/`invert_some`), `Core/SemHoare` (`ExpList.Forall`, `IterateInv`, `EvalHoare`), `Core/CallBoundary` (`passArgs_iff_forall₂`, `writeBack_rel`), and `Facts ↪ FieldFacts` Galois collapse in `Core/CostSizedProofs` | `Core/{MonadInv,SemProofs,CallBoundary,CostSizedProofs,CostCalls}.lean` + pass consumers | 3,300–4,400 |

## Wave 3: Backend Unification & Parametric Linking (est. -13,700 to -18,800 LOC)

| Track | Abstraction | Primary Files | Est. LOC Saved |
|---|---|---|---:|
| `Abs-3a-OptCfgSim` | `Opt.CfgSim`, `Opt.DataflowSim`, `Opt.LiveRelSim`, and `Opt.CodeSlice` algebra | `Backend/Pipeline/{Opt,Peephole,ConstFold,CopyProp,StrengthSound,LicmSound,UnrollStep}.lean`, `Backend/AllocCheck.lean` | 1,500–2,200 |
| `Abs-3b-SelEffectEnvelope` | Unified `CallMode` (`.direct` / `.hidden`) + `ExternalStepEnvelope` across direct calls, hidden-return calls, and syscalls | `Backend/SelCall.lean`, `Backend/SelSyscall.lean` | 1,200–1,600 |
| `Abs-3c-ParametricLink` | Format- & OS-parametric `LinkTarget` + `LinkFormat`/`LoadedImage` + `ServiceCallsSpec` eliminating duplicate macOS and Windows link/reactor/headline stacks | `Link/{Target,Service,Placed,UnitBuilt,Realise,Reactor,Headline,CHeadline}.lean`, `Target/A64/MacosProofs.lean`, `Target/X64/Windows{PeLink,Flat,Program,Headline}.lean` | 7,500–9,500 |
| `Abs-3d-MachRunAndFixedIsa` | Hoare machine-step/frame-effect algebra `MachRun` (`forRange`, `loadOperands`, `mach_frame`), shared `FixedIsa` law builder (`A64`/`RV`), and shared `ReactorMem` | `Backend/FixedAsmRuns.lean`, `Target/X64/WindowsProofs.lean`, `Target/*/Sel*.lean`, `Target/*/ReactorRun.lean` | 3,500–5,500 |

## Wave 4: Lowering Phase Algebra & Relational CT Calculus (est. -11,600 to -15,900 LOC)

| Track | Abstraction | Primary Files | Est. LOC Saved |
|---|---|---|---:|
| `Abs-4a-MemSpanAndRep` | Public `Bytes.overlay` / `WritesOnly` / `Inv.writeOnly` + parametric `CounterRep` (narrow/wide loop unification) & `CheckedPayloadRep` | `Compile/LowerSim{Bytes,Scope,Store,Build,Checked,Loop}.lean` | 3,200–4,300 |
| `Abs-4b-FreshPhase` | Composable `FreshPhase` monadic simulation combinator + `unpack_m` tactic in `Meta/ProofTactics.lean` | `Compile/LowerSim{Fresh,Place,CallArgs,Call,FnEntry,Fn,Build,Let,Assign,Switch,Match}.lean`, `Meta/ProofTactics.lean` | 4,500–6,500 |
| `Abs-4c-CtStepCalculus` | Export `*Parts` syntactic views from `LowerSim*` + relational `CtStep` Hoare calculus (`of_safeFlat`, `of_subExp`, `of_publicBranchList`, `withTick`) | `Compile/LowerCt{Base,Expr}.lean` | 3,900–5,100 |

## Round 2: Cross-Layer Conceptual & Algebraic Abstractions (est. -13,700 to -20,500 additional LOC)

A compiler-wide post-Wave-3 survey (at 201k LOC, 1,770 private structures) identified ten deeper
second-order conceptual abstractions outside Waves 1–4:

| Track | Abstraction | Primary Files | `MillipedeElab`? | Est. LOC Saved |
|---|---|---|:---:|---:|
| `R2-1-IFlowRelProduct` | Relational Hoare product calculus (`Rel ∩ LensInv`, `Rel ∧ traceEq`) + `Core/SemProofs` call-boundary unification + `PlaceView` optic | `Compile/LabelSound{State,Run,Lock,Fn}.lean`, `Compile/CtSound.lean` | Proof-only | 3,200–4,600 |
| `R2-2-PipelineBlockAndRegion` | Straight-line `Opt.BlockDomain` + `FactMap` kill/lookup functor (6 forward passes) + 3-region `Opt.RegionSlice` CFG relocation (`Licm`/`Unroll`) | `Backend/Pipeline/{Opt,CodeSlice,Peephole,FrameMem,Rotate,ConstFold,CopyProp,IndexAddr,LicmSound,Unroll*}.lean` | Yes | 1,600–2,400 |
| `R2-3-SelLoadStoreRisc` | Shared load-store RISC selection-pattern algebra (`toReg_two`, `finish_runs`, `bin`/`load`/`store`/`jnz`/`jcmp`) across AArch64 and RISC-V | `Backend/SelLoadStore.lean`, `Target/{A64,RV}/Sel*.lean` | Yes | 1,600–2,400 |
| `R2-4-PathLensAndInlineMorph` | Lawful `Core/PathLens` value/store path optics + partial `FrameMorph` homomorphism & `Runs.bindList` combinators | `Core/PathLens.lean`, `Compile/Inline{Frame,Call,Proofs}.lean` | Proof-only | 1,400–2,000 |
| `R2-5-ImportLinkAndWireReloc` | Format-agnostic `Link.ImportLoadedLink` (`linkImports` → `LoadedImage` across macOS+Windows) + `Wire.RelocRoundTrip` across ELF/Mach-O/COFF readers | `Link/Placed.lean`, `Target/{A64/MacosProofs,X64/Windows*}`, `Object/{WireProofs,*ReadProofs,*LoadProofs}.lean` | Proof-only | 1,400–2,200 |
| `R2-6-BorrowGhostMorph` | 4-morphism `Ghost.Inv.of_morph` calculus + span/path-reachability algebra + `Core/SemProofs` control-flow lift | `Compile/BorrowSound*.lean` (16 files) | Mixed | 1,400–2,100 |
| `R2-7-TranslateDenAlg` | Parametric CPS invariant algebra `DenAlg` unifying `Exp.sound` and `Exp.den_fits` | `Translate/Sound.lean`, `Translate/SoundScalar.lean` | Yes | 1,200–1,700 |
| `R2-8-SelStepAndSpotTransfer` | 3-class `SelStep` effect combinators + unified `SpotTransfer` Hoare triple for `SelEntry`/`SelReturn`/`SelCall` | `Backend/Sel{Step,Moves,Entry,Return,Call,Fixed}.lean` | Yes | 1,100–1,700 |
| `R2-9-CoreJointCostHoare` | Writer-monoid joint `(FieldFacts, RefInfos, Δsteps)` Hoare schema in `CostSizedProofs` + `SemProofs` lift in `Interval` | `Core/{CostSizedProofs,Interval,CostCalls}.lean` | Yes | 1,000–1,500 |
| `R2-10-SpanOverlayAndTypeSound` | Unify `CCallProof` (`Laid`) and `Link/Determined` (`SpanWrite`) onto `MemSpan`/`Bytes.overlay` + single-pass `TypeSound` | `Compile/CCallProof.lean`, `Link/Determined.lean`, `Compile/TypeSound*.lean` | Proof-only | 700–1,100 |

## Round 3: Deep Lowering, Symbolic Evaluator, Loader, & Link Abstractions (est. -19,800 to -29,900 additional LOC)

A post-`merge-b27` architectural survey (at `0e9f371b`, `186,431` breakdown / `186,566` total LOC,
excluding in-flight `R2-6`/`R2-8`/`R2-9`) identified ten strictly file-disjoint tracks covering 71
files (`92,318` raw LOC, `830` private boilerplate structures), 9 of 10 proof-only:

| Track | Abstraction | Primary Files | `MillipedeElab`? | Est. LOC Saved |
|---|---|---|:---:|---:|
| `R3-1-LowerSimPlaceOptic` | Unified `FreshEval`/`PlaceStep` monadic phase + `LocAt` algebraic optic + shared `found_index_mem` across arrays/slices | `Compile/LowerSim{Place,Assign,Path}.lean` | Proof-only | 1,600–2,400 |
| `R3-2-LowerSimAbiAlgebra` | Parametric `ParamZip`/`AbiListStep` lockstep functor over `ParamClass` + unified `ResultCodec` + canonical `CallBoundaryState` (replacing 244 priv structs) | `Compile/LowerSim{CallArgs,FnEntry,Fn,Call,Syscall,CallResult}.lean` | Proof-only | 3,500–5,200 |
| `R3-3-LowerSimValueCalculus` | `ValueSpec`/`DestCommit` Hoare combinator + unified narrow/wide `CheckedArithSpec` + `SrcAt`/`CopyStored` normalization | `Compile/LowerSim{ValueProofs,Copy,Checked,WideBin,Build,Wide}.lean` | Proof-only | 2,500–3,800 |
| `R3-4-LowerSimScopeAndTagChain` | `ScopeBracket` combinator (`letIn`/`matchEnum`/`loop`) + unified `TagChain` (`Switch`+`Match`) + clearing 11 legacy `readability-allow` escapes | `Compile/LowerSim{Loop,Let,Match,Switch,Scope,ControlProofs}.lean` | Proof-only | 1,800–2,700 |
| `R3-5-LowerCtPairedFunctor` | `PairedBefore`/`CtPhase` symmetric functor lifting `Lower.Sim` to `PairRuns` + unified `CtTagChain` + compositional `SafeFlat` | `Compile/LowerCt{Expr,Base,Step,Atoms}.lean`, `Compile/LowerCt.lean` | Proof-only | 2,600–3,900 |
| `R3-6-X64StubExecAndOverlay` | Total symbolic x86-64 straight-line stub evaluator `X64.StubExec` (collapsing `WindowsProofs` 28-instr hand-stepping) + `SelTarget.Overlay.reactorLift` | `Target/X64/Windows{Proofs,Target,PeLink,Headline,Program}.lean`, `Target/A64/MacosProofs.lean` | Proof-only | 1,800–2,600 |
| `R3-7-X64SelOkStraightExec` | `X64.StraightExec` pure-reg/flags straight-line evaluator + `CiscAluSpec` + `RegStackLoop` + unified `CallArgSetup` | `Target/X64/SelOk*.lean` (10 files), `Target/X64/CallEntry.lean` | Proof-only | 1,300–2,000 |
| `R3-8-PipelineDataflowAndLoopSim` | `Opt.ValidatedDataflow` (`CfgFactDomain`) for `ConstFold`/`StrengthSound`/`Peephole`/`AllocCheck` + `Opt.LoopTransformSim` (`LicmSound`/`Unroll*`) | `Backend/Pipeline/{Opt,LicmSound,Peephole,FrameMem,Unroll*,ConstFold,StrengthSound}.lean`, `Backend/AllocCheck.lean` | Yes | 1,400–2,200 |
| `R3-9-ObjectLoaderKitAndDwarf` | `Elf.nonAllocAppend_load_eq` & `readRelocatable_eq` (collapsing 500L in `Dwarf.lean`) + `Dwarf.DieWire` + `Wire.LoaderProofKit` across ELF/Mach-O/PE | `Object/{Dwarf,ElfReadProofs,MachOLoadProofs,PeLoadProofs,WireProofs,ElfLoadProofs}.lean` | Proof-only | 1,300–2,000 |
| `R3-10-LinkReactorAndMappedStage` | Generic `Link.ReactorRunSpec` (unifying `A64`/`X64`/`RV` `ReactorRun.lean`) + `Link.MappedStage` list-morphism + unified `MemAgree`/`WidthIso` | `Link/{Placed,Realise,Reactor,ReactorCall,UnitBuilt,CoreChain,Compiled,Steps,StepFacts}.lean`, `Target/{A64,X64,RV}/ReactorRun.lean` | Proof-only | 2,000–3,100 |

Execution waves:
- **Wave 3A (proof-only, file-disjoint):** `R3-2`, `R3-3`, `R3-6`, `R3-7`, `R3-9`
- **Wave 3B:** `R3-1`, `R3-4`, `R3-10` (proof-only) + `R3-8` (`MillipedeElab`)
- **Wave 3C (capstone):** `R3-5` (`LowerCt` `PairedBefore` + final `LowerSim` `readability-allow` sweep)

## Lib & Examples Abstraction Roadmap (`L1`–`L8`, est. -8,000 to -11,500 LOC, 100% `MillipedeElab`-free)

A survey of `Millipede/Lib/` (`43,496` code LOC) and non-SSH `Millipede/Examples/` (`91,895` raw
lines across 107 files) at `1dd270b0` identified eight strictly file-disjoint abstraction tracks
removing two duplicated crypto primitives (Keccak/SHAKE in `MlDsa` and SHA-512 in `Ed25519`),
compressing `Codec`/`Io`/`Gzip`/`Wg`/`Lz4` proofs, eliminating `1.2M`-heartbeat spikes in `MlKem`,
and clearing 92% of `Lib`/`Examples` readability findings:

| Track | Abstraction | Primary Files | Est. LOC Saved |
|---|---|---|---:|
| `L1-Sha3StreamingAndMlDsa` | Incremental verified `Sha3.ShakeState` + delete ~1,150L duplicate Keccak/SHAKE in `MlDsa` + `Poly256` loop kit | `Lib/Crypto/{Sha3,MlDsa}.lean` | 1,200–1,500 |
| `L2-Sha512StreamingAndEd25519` | Incremental verified `Sha512.Hasher` + delete ~700L duplicate SHA-512 in `Ed25519` + `Field25519` limb kit | `Lib/Crypto/{Sha512,Ed25519,Field25519}.lean` | 700–950 |
| `L3-CodecStickyAndTextCodecs` | Named `StickyAppend`/`ReaderWord`/`WriterAppend`/`SliceSub` kit across `Codec`/`Proof`/`Fmt`/`Utf8`/`Path` | `Lib/{Codec,Proof,Fmt,Utf8,Path}.lean` | 1,400–1,900 |
| `L4-IoStdioLoopAndLz4` | Parametric `Io.extern_u64_triple` + `Io.StdioLoop` + unify `Lz4.emitPacked`/`emitRaw` into `emitSlice` | `Lib/{Io,BufIo}.lean`, `Examples/Lz4/*.lean` | 550–850 |
| `L5-GzipBitStreamAndGunzipSplit` | `TookAt`/`DecodedAt` bit-stream combinators + phase-factored `headerStep_sound` + split 760L `gunzipStep` | `Examples/Gzip/*.lean` | 2,200–3,200 |
| `L6-WgNoiseStepAndPeerMon` | `NoiseStep` (`dhMixKdf_step`, `aeadOpenSlice`/`SealSlice`) + `SliceFrame` + `PeerMonStep` trace kit | `Examples/Wg/*.lean` | 900–1,400 |
| `L7-MlKemLoopSplitAndNttCrt` | Split multi-loop `kpke*`/`mlKem*` (removing 1.2M-heartbeat overrides) + CRT factoring in `MlKemNtt` | `Lib/Crypto/{MlKemNtt,MlKemSpec,MlKem}.lean` | 550–900 |
| `L8-CryptoBlockLoopAndHygiene` | Split 5-loop `Hkdf.hmacInto` + block-XOR/counter loop lemmas for `Aes`/`Sha256`/`Blake2s`/`Poly1305`/`Aead*` | `Lib/Crypto/{Aes,Sha256,Blake2s,Hkdf,Poly1305,Aead*,CtA}.lean` | 450–750 |

Waves: **Wave L-A** (`L1`, `L2`, `L3`, `L5`) → **Wave L-B** (`L4`, `L6`, `L7`, `L8`), followed by `L9-LibContainersAndSys` (the remaining 11 `Millipede/Lib/` files toward ratcheting `Millipede/Lib/` into `ENFORCED_DIRS`).

## Round 4: Deep Compiler Abstractions & Legacy Escape Reduction (est. -14,500 to -22,600 LOC, -65 to -78 escapes)

A post-Round-3 survey across all eight compiler directories (`ed4442b8`, `174,838` breakdown LOC,
`102` `-- readability-allow` escapes, excluding `LowerCt*.lean`) identified ten strictly pairwise
file-disjoint tracks covering 90 files (`91,772` code LOC, `577` private structures, `99` of `102`
escapes):

| Track | Wave | `MillipedeElab`? | Abstraction | Primary Files | Est. LOC Saved | Est. Escapes Cleared |
|---|---|---:|---|---|---:|---:|
| `R4-1-IFlowRelHoareProduct` | 4A | Proof-only | Parametric `IFlowRelHoare` + `LeakageEq` product functor over `Core.Exp.eval_hoare` & `CallBoundary` | `Compile/{LabelSound*,CtSound}.lean` (5) | 2,400–3,600 | 0 |
| `R4-2-LowerSimFlatBytesAndCopy` | 4A | Proof-only | Layer `FlatSpec` directly on `Flat.Stmt` + parametric `TiledByteTransfer` + unified `CopySrc` | `Compile/LowerSim{Bytes,Hoare,Copy,Store,Layout}.lean` (5) | 1,500–2,300 | 0 |
| `R4-5-InlineCCallTypeSoundUnify` | 4A | Proof-only | Lift `InlineProofs`/`TypeSoundExp` to `Core.Exp.eval_hoare` + `CArgCursor` in `CCallProof` + `FlatToLinSim` | `Compile/{Inline*,CCallProof,TypeSound*,LinearizeCorrect}.lean` (11) | 1,500–2,300 | 0 |
| `R4-6-X64StubFrameExecAndSelOk` | 4A | Proof-only | Symbolic register/stack evaluator `StubFrameExec` + Win64 `evalKernel32Call` + shared `X64.SpFrameStep` | `Target/X64/{WindowsProofs,StubExec,WindowsTarget,SelOk*}.lean` (9) | 1,100–1,800 | 0 |
| `R4-3-LowerSimScopeValueAndEscapes` | 4B | Proof-only | Canonical `SimCtx`/`StateInv`/`EvalCommit` + `CheckedTail`, clearing 18–20 `Compile` escapes | `Compile/LowerSim{Scope,Place,ValueProofs,Checked,WideBin,Build,Loop,Let,ControlProofs,Path}.lean` (10) | 1,800–2,800 | 18–20 |
| `R4-4-LowerSimAbiCursorAndCallBoundary` | 4B | Proof-only | Unified `AbiFrameCursor` + `CallBoundaryStep` dissolving 94 single-use private structs | `Compile/LowerSim{CallArgs,FnEntry,Call,Fn,Syscall,CallResult}.lean` (6) | 1,400–2,200 | 1 |
| `R4-7-TranslateWriteBackAndLoopDenAlg` | 4C | Yes | Unify `WriteBackAlg`, `LoopDenSpec`, `ScalarOpAlg`, and `Place.*Alg` across `sound` vs `fits` | `Translate/{Sound,SoundScalar}.lean` (2) | 1,100–1,700 | 0–3 |
| `R4-8-BackendFootprintSpRangeAndFixedAsm` | 4C | Yes | `Footprint t` + `SpRange` + `RealisesWithin` (`Backend` escapes `6 -> 0`) + `CallAbiFrame` + `FixedAsmRuns` | `Backend/{Sel*,FixedAsmRuns,Pipeline/Opt}.lean` (12) | 1,600–2,500 | 6 |
| `R4-9-MetaIrFoldAndBridgeBuilder` | 4C | Yes | Generic `Ir.Fold`/`Ir.Traverse` replacing 7 AST walkers + declarative `Meta.ProofBuilder` / bundled `ProgramBridge` (`14 -> 0`) | `Meta/{Ir,Capability,Linear,Atomic,Label,Relation,Translate,Proofs,Unit,ProgramObligations,VcNames,Keeps}.lean`, `Link/ProgramBridge.lean`, `Core/Contract.lean` (14) | 1,500–2,300 | 14 |
| `R4-10-MetaLogicAndLinkSurfaceEscapes` | 4C | Yes | Unify `Frame.frame_triple_gen`, bundle `ReactorChain`/`CallTripleCtx`/`MatchedPair` (preserving 12 `vcgen` rules) | `Meta/{Effect,Frame,Guard,Carry,Ops,Data,SliceOps,Loop*,TwoParty,Trace}.lean`, `Link/{Simulation,Headline,Traces,Events,Reactor}.lean` (16) | 600–1,100 | 26–34 |

Execution waves: **Wave 4A** (`R4-1`, `R4-2`, `R4-5`, `R4-6`, proof-only, zero cross-track seams) →
**Wave 4B** (`R4-3`, `R4-4`, proof-only after `R3-5` & `R4-2`) → **Wave 4C** (`R4-7`, `R4-8`,
`R4-9`, `R4-10`, `MillipedeElab`).

## Examples-to-Lib Promotion Roadmap (`P1`–`P3`)

A cross-tree survey of `Millipede/Examples/{Ssh,Wg,Gzip,Lz4}/` against `Millipede/Lib/` identified
eleven genuinely multi-program runtime and proof building blocks ready for promotion into
`Millipede/Lib/` once active Wave L and `Ssh-Stage6` tracks land:

| Wave | Candidate | Target `Millipede/Lib/` Home | Current Source(s) | Kind |
|---|---|---|---|---|
| `P1` | Composable `WireCodec` & `Parser`/`Window` transport kit | `Lib/WireCodec.lean` | `Examples/Ssh/WireCodec.lean` | Proof-only |
| `P1` | `Effect.Exact` arity combinators & `slice_copy_step` lemmas | `Lib/Proof.lean` | `Wg/*`, `Lz4`, `GzipTool`, `Ssh/Crypto`, `Lib/Crypto/MlKemSpec` | Proof-only |
| `P1` | Whole-trace `Headline.Holds` `PhaseSplit2`/`GatedPhaseSplit3` & `HeadlineCtx` | `Lib/Reactor.lean` | `Ssh/Theorems`, `GzipTool`, `Wg/Wg` | Proof-only |
| `P1` | Composable `BitOut` `BitAppends` monoid | `Lib/BitReader.lean` | `Examples/Gzip/DeflateWriteProof.lean` | Proof-only |
| `P2` | Constant-time `zeroize32`/`zeroizeSlice` & AEAD byte-key/nonce helpers | `Lib/Crypto/{CtA,Aead}.lean` | `Wg/WgNoise`, `Ssh/{AeadCipher,Crypto,SshWire}` | Runtime CT + proofs |
| `P2` | RFC 6479 2048-slot sliding replay window | `Lib/Crypto/ReplayWindow.lean` | `Examples/Wg/WgReplay.lean` | Runtime CT + proofs |
| `P2` | RFC 4648 strict Base64 codec | `Lib/Base64.lean` | `Examples/Ssh/Base64.lean` (+ `WgText` dedup) | Runtime + proofs |
| `P3` | CLI flags (`hasFlag`/`findFlagValue`/`readFileToBuf`), `tcpListen`/`tcpConnect`, `Io.readExact`, `JailedPathOk` | `Lib/{Args,Sys,Io,Path}.lean` | `Ssh/{Session,SshWire,Sftp,ServerSftpCodec}` | Runtime + proofs |
| `P3` | Verified Linux `getdents64` record parser | `Lib/Dirent.lean` | `Ssh/{Sftp,ServerSftpCodec}` | Runtime + proofs |
| `P3` | IPv4/IPv6 parsing & CT longest-prefix CIDR table | `Lib/Net/{Ip,Route}.lean` | `Wg/{WgText,WgRoute}` | Runtime CT + proofs |
| `P3` | Label-polymorphic CT `copySliceRange` | `Lib/BufIo.lean` | `Ssh/{Crypto,Session}` | Runtime CT + proofs |
