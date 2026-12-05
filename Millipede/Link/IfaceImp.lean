module

public import Millipede.Link.IfaceExport
public import Millipede.Link.LinkPlacedI
public import Millipede.Core.StackSig
public import Millipede.Core.FEnvExtends
public import Millipede.Link.ImpShapeI

@[expose] public section

/-!
# What compiling one module by interface gives, at every meaning of its imports

A module compiled from a `ModSrcI` knows each import by its interface, so what its compile gives
must hold at every meaning of its imports that meets their postconditions and only appends events
(`FEnv.Extends`), with machine-level imports that meet the interfaces at those meanings (`ImpsIface`)
and have the shapes of the signatures the module recorded for them (`ImpsShaped`). `ModuleSimI` says
what that is: a module without the entry function meets its contracts wherever a link places it
(`ModulePlaced`), each export whose
member meets its obligations meets its published interface at the module's own meaning
(`ExportRealizes`), and the root, if the module holds one and its obligations hold
(`LibRootI.Safe`), runs as every program does whose events are the root's at that meaning and
whose step and stack bounds cover the root's (`RootRuns`). The imports meet their interfaces within the charge and stack bytes that
the interfaces declare, so the root's step bound charges each call of an import its declared
charge's ceiling, and its stack bound counts the import's declared bytes (`ModSrcI.costs`,
`ModSrcI.stacks`). An export realizes its meaning within its own declared bounds when its body runs
within them, which `ExportIfaceOk` proves at the source.

`BuildISim.Statement o build` is the claim that every part of a module (`ModSrcI.IsPart`) without
C functions that `build` accepts gives a compiled part with `ModuleSimI`. Link/BuildISim.lean
reduces it for `Mod.buildPart` to three open pieces, one per conjunct of `ModuleSimI` and kind of
part. The safety of the module's own bodies is not the build's to decide, so `ModuleSimI` takes it
as a premise (`OwnSafe`).

## Theorem map

- `ExportRealizes.iface`: an export that realizes the exporter's interface gives the importer's
  interface that the exporter's implies, at the meaning read across and within the importer's
  declared bounds (`ImpIface.transport`, `IfaceDecl.Implies.charge`).
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The machine-level imports `imps` of a module whose frames start at slot `k` meet the interfaces
`xs` at the meanings `calleeSems`, within the bounds the interfaces declare: for each interface there
is an import of its name that meets it within its declared charge (`IfaceDecl.callCost`) and stack
bytes (`IfaceDecl.stackCeil`). This is proof-only. -/
def ImpsIface (k : Nat) (imps : List Export) :
    (xs : List IfaceConv) → (Oracle → FEnv (IfaceConv.sigs xs)) → Prop
  | [], _ => True
  | x :: xs, sems =>
    (∃ e ∈ imps, e.name = x.decl.name ∧
      ImpIface k x (fun oracle => match sems oracle with | .cons f _ => f) x.decl.callCost x.decl.stackCeil (e.imp k)) ∧
    ImpsIface k imps xs (fun oracle => match sems oracle with | .cons _ fs => fs)

/-- The export of a compiled module with interface `x` realizes the meaning `sem`: among the module's
machine exports with imports `imps` there is one of the interface's name which, as an import of
any module whose frames start at slot `k`, meets the interface at `sem` within the charge and stack
bytes the interface declares, and has the shape of a signature of that name that the module
exports, with frames starting at the module's own first slot `P.k`. Since that slot is fixed by the
options, the export can stand for an import that another module compiled against that signature
under the same options. This is proof-only. -/
def ExportRealizes (P : Part) (imps : List Export) (x : IfaceConv)
    (sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) : Prop :=
  ∃ e ∈ (moduleOf P imps).exps, e.name = x.decl.name ∧
    (∀ k, ImpIface k x sem x.decl.callCost x.decl.stackCeil (e.imp k)) ∧
    ∃ sg ∈ P.out.exports, sg.name = x.decl.name ∧ ImpShapeI P.k (Compile.x64C P.o) sg e

/-- An export that realizes the exporter's interface `x` gives every importer's interface `d` that
`x` implies, at the meaning read across the equal types: the exporter's declared charge is within
`d`'s (`IfaceDecl.Implies.charge`) and its stack ceiling at most `d`'s. -/
theorem ExportRealizes.iface {P : Part} {imps : List Export} {x : IfaceConv}
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World}
    (h : ExportRealizes P imps x sem) {d : IfaceDecl} (hI : x.decl.Implies d) :
    ∃ e ∈ (moduleOf P imps).exps, e.name = d.name ∧
      (∀ k, ImpIface k (x.transport d hI) (x.transportSem hI sem) d.callCost d.stackCeil (e.imp k)) ∧
      ∃ sg ∈ P.out.exports, sg.name = d.name ∧ ImpShapeI P.k (Compile.x64C P.o) sg e := by
  obtain ⟨e, he, hn, hk, sg, hsg, hsn, hs⟩ := h
  exact ⟨e, he, hn.trans hI.name, fun k => (hk k).transport hI hI.charge hI.stackCeil,
    sg, hsg, hsn.trans hI.name, hs⟩

/-- The static step bound of reactor step `k` of a root, where step 0 is `init`, with each call of a
library member charged its bound in `calleeCosts`. -/
def _root_.Millipede.LibRootI.stepCost {ownSigs : List FSig} (r : LibRootI ownSigs) (costModel : CostModel)
    (calleeCosts : CostEnv ownSigs) : Nat → Nat
  | 0 => r.init.cost costModel calleeCosts .copy
  | _ + 1 => r.step.cost costModel calleeCosts (if r.step.tailVar 0 then .whole 0 else .copy)

/-- The bytes of the entry function's own block, as `Program.mainData` counts them: the root, and the
larger of `init`'s own data and `step`'s own data above a temporary of the root's size. -/
def _root_.Millipede.LibRootI.mainData {ownSigs : List FSig} (r : LibRootI ownSigs) : Nat :=
  r.State.size + max r.init.ownData (r.State.size + r.step.ownData)

/-- The static stack bound of a root whose library members use the stack bytes `stacks` per call,
as `Program.stackOwn` counts a program's: the frame of `init` or a step, the entry function's own
block rounded up to whole words, and the calls inside `init` or a step with their frames and own
blocks. -/
def _root_.Millipede.LibRootI.stackBound {ownSigs : List FSig} (r : LibRootI ownSigs) (frameModel : FrameModel)
    (stacks : StackEnv ownSigs) : Nat :=
  frameModel.frame (frameWords (max r.init.slotWords r.step.slotWords)) + 8 * ((r.mainData + 7) / 8) +
    max (r.init.ownStackBytesSig frameModel stacks) (r.step.ownStackBytesSig frameModel stacks)

/-- The obligations of root `r` hold under oracle `oracle` with every call read from `sems`: those
of `init` from the initial world, and those of each step from the root and world after the steps
before it, as `Program.Safe` asks of a program. This is proof-only. -/
def _root_.Millipede.LibRootI.Safe {ownSigs : List FSig} (r : LibRootI ownSigs) (oracle : Oracle)
    (sems : FEnv ownSigs) : Prop :=
  r.init.safe oracle sems .nil World.init ∧
    ∀ n, r.step.safe oracle sems (.cons (r.run oracle sems n).root .nil) (r.run oracle sems n).world

/-- Program `p` is the root `r` at the meaning `sems` of the library, with the library's step bounds
`costs` and stack bytes per call `stacks`: it has the root's events under every oracle, each of its
reactor steps has a bound at least the root's, and its stack bound is at least the root's. This is
proof-only. -/
structure RootIs {ownSigs : List FSig} (r : LibRootI ownSigs) (sems : Oracle → FEnv ownSigs)
    (costs : CostEnv ownSigs) (stacks : StackEnv ownSigs) (p : Program) : Prop where
  /-- the program's events are the root's -/
  events : ∀ oracle, p.events oracle = r.events oracle (sems oracle)
  /-- the program's bound of each reactor step covers the root's -/
  cost : ∀ k oracle, r.stepCost Millipede.X64.costModel costs k ≤ p.stepCost k oracle Millipede.X64.costModel
  /-- the program's stack bound covers the root's -/
  stack : r.stackBound x64Linux.frameModel stacks ≤ p.stackOwn x64Linux.frameModel

/-- The root module `P`, with machine-level imports `imps`, runs every program that is its root `r`
at the meaning `sems` with bounds `costs` and `stacks`, in every link that places it with the entry
symbol its entry function carries and a stack that holds its open bound. This is proof-only. -/
def RootRuns (P : Part) (imps : List Export) {ownSigs : List FSig} (r : LibRootI ownSigs)
    (sems : Oracle → FEnv ownSigs) (costs : CostEnv ownSigs) (stacks : StackEnv ownSigs) : Prop :=
  ∀ (p : Program) (entry : String) (sz : Nat), RootIs r sems costs stacks p →
    P.name P.s.fns.length = entry →
    openBound P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (viewP P.out P.passes).main ≤ sz →
    EntryPlacedSound p P imps entry sz

/-- The machine-level imports `imps` of the compiled part `P` of module `m` stand for the module's
imports at their meaning `calleeSems` (proof-only evidence). The meaning meets the imports'
postconditions and only appends events under every oracle, and the machine imports, one for each
signature `P` was compiled against and of its name, meet the imports' interfaces at it within their
declared bounds, have the shapes of those signatures, references included, and only append events
when called on their preconditions. -/
structure ImpsAt (m : ModSrcI) (P : Part) (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports))
    (imps : List Export) : Prop where
  /-- the imports' meaning meets their postconditions -/
  meets : ∀ oracle, (calleeSems oracle).Meets m.posts
  /-- the imports' meaning only appends events -/
  grows : ∀ oracle, (calleeSems oracle).Extends
  /-- the machine imports carry the names of the signatures the part was compiled against -/
  names : imps.map (·.name) = P.out.imports.map (·.name)
  /-- the machine imports meet the imports' interfaces within their declared bounds -/
  iface : ImpsIface P.k imps m.imports calleeSems
  /-- the machine imports have the shapes of the signatures the part was compiled against -/
  shaped : ImpsShaped P imps
  /-- the machine imports only append events -/
  extend : ImpsExtend (imps.map (Export.imp P.k) : ImpMap)

/-- When every member of module `m` meets its obligations at the imports' meaning `calleeSems`
(`OwnSafe`), each export of the compiled part `P`, with machine imports `imps`, whose member runs
within its declared bounds realizes its member's meaning within them. This is proof-only. -/
def ExportsRealize (m : ModSrcI) (P : Part) (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports))
    (imps : List Export) : Prop :=
  OwnSafe m calleeSems → ∀ e ∈ m.exports, ExportCostOk m e → m.stacks.get e.mem ≤ e.conv.decl.stackCeil →
    ExportRealizes P imps e.conv fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem

/-- The root of module `m`, if any, runs in its compiled part `P` with machine imports `imps` as its
programs do when its obligations and every member's hold at the imports' meaning `calleeSems`, with
each import charged its declared charge and stack and each own member its body's (`ModSrcI.costs`,
`ModSrcI.stacks`). This is proof-only. -/
def RootRealizes (m : ModSrcI) (P : Part) (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports))
    (imps : List Export) : Prop :=
  ∀ r, m.root = some r → OwnSafe m calleeSems → (∀ oracle, r.Safe oracle (m.own.sem oracle (calleeSems oracle))) →
    RootRuns P imps r (fun oracle => m.own.sem oracle (calleeSems oracle)) m.costs m.stacks

/-- What the compiled part `P` of module `m` gives at every meaning `calleeSems` of its imports and
machine imports `imps` that stand for them (`ImpsAt`): the part, when it does not hold the entry
function, meets its contracts wherever it is placed; its exports realize their members' meanings
(`ExportsRealize`); and its root runs as its programs do (`RootRealizes`). This is proof-only. -/
def ModuleSimI (m : ModSrcI) (P : Part) : Prop :=
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    ImpsAt m P calleeSems imps →
    (P.s.top = none → ModulePlaced P imps) ∧ ExportsRealize m P calleeSems imps ∧
      RootRealizes m P calleeSems imps

/-- Module `m` is one of the parts (`ModSrcI.parts`) of a module that passed `Mod.checkModule`, which
are the only modules `Mod.build` compiles: a module whose one member calls only imports, or a module
that holds a root and no member. -/
def _root_.Millipede.ModSrcI.IsPart (m : ModSrcI) : Prop :=
  ∃ src : ModSrcI, Mod.checkModule src = .ok () ∧ m ∈ src.parts

/-- What a successful compile of module `m` against the signatures `sigMap` to the output `output`
under the options `o` ran, read as the compiled part `P` (proof-only evidence). -/
structure PartBuilt (o : Compile.Options) (m : ModSrcI) (sigMap : String → Option Mod.Sig)
    (output : Mod.Out) (P : Part) : Prop where
  /-- the part's output is the build's -/
  out : P.out = output
  /-- the part was compiled under `o` -/
  opts : P.o = o
  /-- the part's unit is the front's -/
  front : Mod.front o m = .ok P.s
  /-- each import's recorded signature has its interface's convention and stack ceiling -/
  sigOff : m.firstSigOff sigMap = none
  /-- the part is compiled, its library exports possibly taking references -/
  compiled : P.CompiledI
  /-- the part holds the entry function exactly when the module holds a root -/
  top : P.s.top.isSome = m.root.isSome
  /-- each import of the module is a signature the part was compiled against -/
  names : ∀ x ∈ m.imports, ∃ sg ∈ output.imports, sg.name = x.decl.name
  /-- each signature the part was compiled against is the signature of an import of the module -/
  ifaced : ∀ sg ∈ output.imports, ∃ x ∈ m.imports, x.decl.name = sg.name
  /-- each signature the part was compiled against is the one `sigMap` gives its name -/
  sigs : ∀ sg ∈ output.imports, sigMap sg.name = some sg
  /-- each export of the module is a signature of the output of its name that another module may call -/
  exported : ∀ e ∈ m.exports, ∃ sg ∈ output.exports, sg.name = e.conv.decl.name ∧ Mod.exportCallable m sg = true

/-- The compiled part `P` of module `m` with what it gives at every meaning of its imports
(proof-only evidence). -/
structure BuiltPartI (o : Compile.Options) (m : ModSrcI) (sigMap : String → Option Mod.Sig)
    (output : Mod.Out) (P : Part) : Prop extends PartBuilt o m sigMap output P where
  /-- what the part gives at every meaning of the module's imports -/
  sim : ModuleSimI m P

/-- Every part `m` of a module (`ModSrcI.IsPart`) without C functions that `build` accepts against
signatures `sigs` gives a compiled part of its output under the options `o`, with `ModuleSimI`
(`BuiltPartI`). A module that calls C functions is compiled for another target, which this claim
does not cover. It is open for `Mod.buildPart`; Link/BuildISim.lean reduces it to its pieces. -/
def BuildISim.Statement (o : Compile.Options)
    (build : ModSrcI → (String → Option Mod.Sig) → Except String Mod.Out) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out), m.IsPart → m.cImports = [] →
    build m sigs = .ok out → ∃ P : Part, BuiltPartI o m sigs out P

end Millipede.Comp.X64
