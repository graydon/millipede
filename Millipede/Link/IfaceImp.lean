module

public import Millipede.Link.IfaceExport
public import Millipede.Link.LinkCompiled
public import Millipede.Link.BuildIStub

@[expose] public section

/-!
# What compiling one module by interface gives, at every meaning of its imports

A module compiled from a `ModSrcI` knows each import by its interface, so what its compile gives
must hold at every meaning of its imports that meets their postconditions, with machine-level
imports that meet the interfaces at those meanings (`ImpsIface`). `ModuleSimI` says what that is:
the module meets its machine contract, each export meets its published interface at the module's
own meaning (`ExportRealizes`), and the root program, when the module holds one, runs as every
program does whose events are the root's at that meaning and whose bounds cover it (`RootRuns`).

`BuildISim.Statement build` is the claim that every module that `build` accepts gives a compiled
part with `ModuleSimI`. It is open. It needs the lowering of a call by signature to simulate the
call at every meaning of the callee that its hook realizes, the body-free build to give a compiled
part (`BuildI.Compiled.Statement`), and each own body to be safe at every meaning of its imports that
meets their postconditions (`MpDef.LSafe.Statement`).

## Theorem map

- `BuildISim.compiled`: the compiled part of `BuildISim.Statement` is `BuildI.Compiled.Statement`.
- `ExportRealizes.iface`: an export that realizes the exporter's interface gives the importer's
  interface that the exporter's implies, at the meaning read across (`ImpIface.transport`).
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The machine-level imports `imps` of a module whose frames start at slot `k` meet the interfaces
`xs`, at the meanings `calleeSems`, within the cost bounds `costs` and stack bounds `stacks`: for each
interface there is an import of its name that meets it within the ceilings of its charges, and its
cost charge at every argument is its ceiling. This is proof-only. -/
def ImpsIface (k : Nat) (imps : List Export) :
    (xs : List IfaceConv) → (Oracle → FEnv (IfaceConv.sigs xs)) → CostEnv (IfaceConv.sigs xs) →
      CostEnv (IfaceConv.sigs xs) → Prop
  | [], _, _, _ => True
  | x :: xs, sems, .cons c cs, .cons st sts =>
    (∃ e ∈ imps, e.name = x.decl.name ∧
      ImpIface k x (fun oracle => match sems oracle with | .cons f _ => f) c.ceil st.ceil (e.imp k)) ∧
    (∀ env, c.ceil ≤ c.atArgs env) ∧ ImpsIface k imps xs (fun oracle => match sems oracle with | .cons _ fs => fs) cs sts

/-- The export of a compiled module with interface `x` realizes the meaning `sem`: among the module's
machine exports with imports `imps` there is one of the interface's name which, as an import of
any module whose frames start at slot `k`, meets the interface at `sem` within some cost and stack.
This is proof-only. -/
def ExportRealizes (P : Part) (imps : List Export) (x : IfaceConv)
    (sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) : Prop :=
  ∃ e ∈ (moduleOf P imps).exps, e.name = x.decl.name ∧
    ∃ cost stack, ∀ k, ImpIface k x sem cost stack (e.imp k)

/-- An export that realizes the exporter's interface `x` gives every importer's interface that `x`
implies, at the meaning read across the equal types. -/
theorem ExportRealizes.iface {P : Part} {imps : List Export} {x : IfaceConv}
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World}
    (h : ExportRealizes P imps x sem) {d : IfaceDecl} (hI : x.decl.Implies d) :
    ∃ e ∈ (moduleOf P imps).exps, e.name = d.name ∧
      ∃ cost stack, ∀ k, ImpIface k (x.transport d hI) (x.transportSem hI sem) cost stack (e.imp k) := by
  obtain ⟨e, he, hn, cost, stack, hk⟩ := h
  exact ⟨e, he, hn.trans hI.name, cost, stack, fun k => (hk k).transport hI⟩

/-- The static step bound of reactor step `k` of a root, where step 0 is `init`, with each call of a
library member charged its bound in `calleeCosts`. -/
def LibRootI.stepCost {ownSigs : List FSig} (r : LibRootI ownSigs) (costModel : CostModel)
    (calleeCosts : CostEnv ownSigs) : Nat → Nat
  | 0 => r.init.cost costModel calleeCosts .copy
  | _ + 1 => r.step.cost costModel calleeCosts (if r.step.tailVar 0 then .whole 0 else .copy)

/-- Program `p` is the root `r` at the meaning `sems` of the library and with the library's step
bounds `costs`: it has the root's events under every oracle, and each of its reactor steps has a
bound at least the root's. This is proof-only. -/
structure RootIs {ownSigs : List FSig} (r : LibRootI ownSigs) (sems : Oracle → FEnv ownSigs)
    (costs : CostEnv ownSigs) (p : Program) : Prop where
  /-- the program's events are the root's -/
  events : ∀ oracle, p.events oracle = r.events oracle (sems oracle)
  /-- the program's bound of each reactor step covers the root's -/
  cost : ∀ k oracle, r.stepCost Millipede.X64.costModel costs k ≤ p.stepCost k oracle Millipede.X64.costModel

/-- The root module `P`, with machine-level imports `imps`, runs every program that is its root `r`
at the meaning `sems` with bounds `costs` and whose stack bound covers the module's open bound, in
every link that places it with an entry symbol and a stack that holds the open bound. This is
proof-only. -/
def RootRuns (P : Part) (imps : List Export) {ownSigs : List FSig} (r : LibRootI ownSigs)
    (sems : Oracle → FEnv ownSigs) (costs : CostEnv ownSigs) : Prop :=
  ∀ (p : Program) (entry : String) (sz : Nat), RootIs r sems costs p →
    openBound P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (viewP P.out P.passes).main ≤
      p.stackOwn x64Linux.frameModel →
    openBound P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (viewP P.out P.passes).main ≤ sz →
    EntryPlacedSound p P imps entry sz

/-- What the compiled part `P` of module `m` gives at every meaning of its imports. For every meaning
`calleeSems` of the imports that meets their postconditions under every oracle, with bounds `costs`
and `stacks`, and every list `imps` of machine-level imports that meet the imports' interfaces at it:
the module meets its machine contract, each export realizes its member's meaning, and the root, if
any, runs as its programs do, with each own member's step bound its body's (`FLib.cost`). This is
proof-only. -/
def ModuleSimI (m : ModSrcI) (P : Part) : Prop :=
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (costs stacks : CostEnv (IfaceConv.sigs m.imports))
    (imps : List Export),
    (∀ oracle, (calleeSems oracle).Meets m.posts) → ImpsIface P.k imps m.imports calleeSems costs stacks →
    ModuleSound (moduleOf P imps) ∧
    (∀ e ∈ m.exports, ExportRealizes P imps e.conv fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem) ∧
    (∀ r, m.root = some r → RootRuns P imps r (fun oracle => m.own.sem oracle (calleeSems oracle))
      (m.own.cost Millipede.X64.costModel costs))

/-- Every module that `build` accepts against signatures `sigs` gives a compiled part of its
output, with the module options `o`, that has `ModuleSimI`. This is the claim `Mod.buildI_sim`
of the body-free build; it is open. -/
def BuildISim.Statement (o : Compile.Options)
    (build : ModSrcI → (String → Option Mod.Sig) → Except String Mod.Out) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out), build m sigs = .ok out →
    ∃ P : Part, P.out = out ∧ P.o = o ∧ P.Compiled ∧ ModuleSimI m P

/-- The compiled part that `BuildISim.Statement` gives is `BuildI.Compiled.Statement` at each
signature map. -/
theorem BuildISim.compiled {o : Compile.Options}
    {build : ModSrcI → (String → Option Mod.Sig) → Except String Mod.Out} (h : BuildISim.Statement o build)
    (sigs : String → Option Mod.Sig) : BuildI.Compiled.Statement (build · sigs) :=
  fun m out hb => let ⟨P, hP, _, C, _⟩ := h m sigs out hb; ⟨P, hP, C⟩

end Millipede.Comp.X64
