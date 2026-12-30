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
