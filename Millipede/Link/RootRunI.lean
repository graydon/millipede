module

public import Millipede.Link.OpenRunsAt
public import Millipede.Link.ExportRealize
public import Millipede.Link.StackI
public import Millipede.Link.SrcLock

@[expose] public section

/-!
# The root of a module compiled by interface runs its programs

A module compiled by the body-free build that holds a root lowers the root's `init` and `step`
into its entry function, which calls the module's own members as code and its imports as hooks.
Every program whose events are the root's and whose bounds cover the root's static bounds
(`RootIs`) is then run by the module in every link that places it. The machine runs along the open
run of the entry function (`EntryCtx.soundAt`), so the claim reduces to that open run, which
reaches a reactor-step boundary after each of the root's reactor steps within the root's static
bound `LibRootI.stepCost`, and to the open bound of the entry function, which the stack facts of
the build bound by the root's `LibRootI.stackBound`.

`RootOpenRuns.Statement` is the claim about the open run before register allocation. Its proof
runs the lowered reactor of the root as the driver path's `entryOpenProg` does, with each own call
answered by the member's code (`OwnRealizes.Statement`) and each import call by its hook
(`ImpsSigHook`); it is open, because the facts of the build (`BuildIFacts`) do not yet describe
the entry function.

## Theorem map

- `ImpsExtend.beforeI`: imports that extend the events still do when moved back before
  allocation.
- `rootViewRuns`: the open run of the entry function after the passes runs the root's events within
  `LibRootI.stepCost`, from `RootOpenRuns.Statement` carried through the passes by
  `PassBoundary.chain`, with the apartness guard carried back by `Part.apartPre`.
- `rootRunsNamed`: the root module runs every program that is its root, when the entry symbol names
  its entry function, from `rootViewRuns`, `EntryCtx.soundAt` and
  `BuildIStackFacts.root_openBound_le`. It is the conclusion of `RootRuns` with that premise added.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- Imports that extend the events still do so when each is moved back from an entry map
(`impsBefore`), since the moved import reads the same arguments for its meaning and its
precondition. -/
theorem ImpsExtend.beforeI {I : List Imp} (maps : Array (Array RegAlloc.LocMap))
    (hE : ImpsExtend (I : ImpMap)) : ImpsExtend (impsBefore maps I : ImpMap) := by
  intro g im hg oracle vs h w hw hpre
  simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hg
  obtain ⟨im₀, h₀, rfl⟩ := hg
  exact hE g im₀ (by simpa using h₀) oracle _ h w hw hpre

/-- In a module built by the body-free build that holds the root `r`, whose imports before
allocation `Ib` realize the imports' meanings `calleeSems` (`ImpsSigHook`) and extend the events,
whose library is safe at those meanings and whose root's obligations hold, the open run of the
entry function before register allocation runs the root. From the entry of the entry function
with a zero frame, the heap and blocks of a start whose root block holds the entry function's data,
and the initial world, when the run keeps its blocks apart while its calls of imports meet their
preconditions, it calls each import on its precondition, never gets stuck, stays within the
root's events and reaches a reactor-step boundary with the events of each reactor step of the
root within the root's static bound for it (`ORuns`). This is the claim `rootOpenRuns`; it is
open. -/
def RootOpenRuns.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (L : BuildILayout m.ownSigs), BuildIFacts o m sigs out P L → P.s.top.isSome = true →
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (Ib : List Imp),
    (∀ oracle, (calleeSems oracle).Meets m.posts) → ImpsSigHook m.imports calleeSems Ib →
    ImpsExtend (Ib : ImpMap) → OwnSafe m calleeSems →
  ∀ (r : LibRootI m.ownSigs), m.root = some r →
    (∀ oracle, r.Safe oracle (m.own.sem oracle (calleeSems oracle))) →
  ∀ (oracle : Oracle) (st : Millipede.Start), st.root.size = (viewP P.out P.passes).mainData →
    OApartWhile Millipede.X64.costModel P.viewPre Ib oracle
      (linEntry (P.base + P.s.fns.length) Frame.zero st.heap World.init (Blocks.start st)) →
    ORuns Millipede.X64.costModel P.viewPre Ib oracle
      (linEntry (P.base + P.s.fns.length) Frame.zero st.heap World.init (Blocks.start st))
      (r.events oracle (m.own.sem oracle (calleeSems oracle)))
      (r.stepCost Millipede.X64.costModel m.costs)

/-- What the root part of the body-free build gives the proof of its run, beyond the build's facts
(proof-only evidence): the part is compiled, holds the entry function, and its machine imports
`imps` stand for its signatures by name, meet the module's interfaces at `calleeSems`, have the
word shape that the entry's start reads and extend the events. -/
structure RootPartFacts (m : ModSrcI) (P : Part) (imps : List Export)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) : Prop where
  /-- the part is compiled, its exports possibly taking references -/
  compiled : P.CompiledI
  /-- the part holds the entry function -/
  top : P.s.top.isSome = true
  /-- the machine imports carry the names of the signatures the part was compiled against -/
  names : imps.map (·.name) = P.out.imports.map (·.name)
  /-- the machine imports meet the module's interfaces within their declared bounds -/
  iface : ImpsIface P.k imps m.imports calleeSems
  /-- each machine import stands for the signature at its number, lending no memory -/
  shape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e
  /-- each machine import, called from a running world on its precondition, extends the events -/
  extend : ImpsExtend (imps.map (Export.imp P.k) : ImpMap)

/-- A compiled part that holds the entry function is a compiled part as the entry's proofs read
it, since only a part without the entry function must take words. -/
theorem Part.CompiledI.ofTop {P : Part} (C : P.CompiledI) (htop : P.s.top.isSome = true) :
    P.Compiled :=
  ⟨C.run, C.sel, C.live, C.ar, C.cg, C.conv, fun h => by simp [h] at htop⟩

/-- The open run of the entry function of the root part `P` after the passes, from every start
whose root block holds the entry function's data and whose run keeps its blocks apart while its
calls of imports meet their preconditions, runs the root's events within `LibRootI.stepCost`
(`ORuns`). `RootOpenRuns.Statement` gives the run before the passes at the hooks the machine imports
realize (`ImpSigHook.Statement`), with the apartness guard carried back by `Part.apartPre`, and
`PassBoundary.chain` carries it through the passes. -/
theorem rootViewRuns (hroot : RootOpenRuns.Statement) (hhook : ImpSigHook.Statement)
    {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Mod.Sig} {out : Mod.Out} {P : Part}
    {L : BuildILayout m.ownSigs} (F : BuildIFacts o m sigs out P L) {imps : List Export}
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} (R : RootPartFacts m P imps calleeSems)
    (hmeet : ∀ oracle, (calleeSems oracle).Meets m.posts) (hown : OwnSafe m calleeSems)
    {r : LibRootI m.ownSigs} (hr : m.root = some r)
    (hsafe : ∀ oracle, r.Safe oracle (m.own.sem oracle (calleeSems oracle)))
    (oracle : Oracle) (st : Millipede.Start) (hd : st.root.size = (viewP P.out P.passes).mainData)
    (hA : OApartWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k))
      oracle ((viewP P.out P.passes).init st)) :
    ORuns Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
      ((viewP P.out P.passes).init st) (r.events oracle (m.own.sem oracle (calleeSems oracle)))
      (r.stepCost Millipede.X64.costModel m.costs) := by
  have hC := R.compiled.ofTop R.top
  -- the imports before allocation, moved back from the entry maps
  have hlen : (imps.map (Export.imp P.k)).length = P.base := by
    simpa using congrArg List.length R.names
  obtain ⟨fnT, hfnT⟩ := Part.top_fn hC.run R.top
  have hp : P.passes.p ≠ [] := by intro h; rw [h] at hfnT; simp at hfnT
  have hmoved := Part.impsBefore_moved hC.run hlen (impsReadSig_of R.shape)
  have hlenB : (impsBefore P.passes.maps (imps.map (Export.imp P.k))).length = P.base := by
    simp [impsBefore, hlen]
  rw [Part.view_init hC.run R.top st] at hA ⊢
  -- the guard before the passes, and the open run there
  have hA' := Part.apartPre hC.run hp hlenB hmoved
    (fun _ _ _ h₁ h₂ => by
      simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at h₁
      obtain ⟨_, h, rfl⟩ := h₁; rw [Imp.ofList_apply, h] at h₂; cases h₂; exact Nat.le_refl _)
    (fun _ _ => rfl) (fun _ _ => rfl) hA
  have OV := hroot o m sigs out P L F R.top calleeSems _ hmeet
    (hhook o m sigs out P L F calleeSems imps R.names R.iface) (R.extend.beforeI P.passes.maps) hown
    r hr hsafe oracle st hd hA'
  -- the passes carry it to the allocated view
  exact PassBoundary.chain (f' := Frame.zero) hC hp hlenB hmoved (R.extend.beforeI P.passes.maps)
    R.extend (fun _ _ => rfl) (fun _ _ => rfl) OV

/-- The root part `P` of a module built by the body-free build, with machine imports `imps` that meet
the module's interfaces at `calleeSems` (`RootPartFacts`), runs every program `p` that is its root
`r` at the module's meaning and bounds (`RootIs`), in every link that places it with the entry symbol
naming its entry function and a stack that holds its open bound, when the library and the root
meet their obligations. This is `RootRuns` with the premise that the entry symbol names the entry
function, from the open claim `RootOpenRuns.Statement` and the bridge `ImpSigHook.Statement`.

The loader's start and the link's facts make an `EntryCtx`, whose calls of imports meet their
preconditions because the open run after the passes does (`rootViewRuns`). `EntryCtx.soundAt`
concludes from that run's trace and marks within `LibRootI.stepCost`, which `RootIs.cost` bounds by
`p`'s step cost, and from the open bound of the entry function, which
`BuildIStackFacts.root_openBound_le` bounds by `LibRootI.stackBound` and `RootIs.stack` by `p`'s
stack. -/
theorem rootRunsNamed (hroot : RootOpenRuns.Statement) (hhook : ImpSigHook.Statement)
    {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Mod.Sig} {out : Mod.Out} {P : Part}
    {L : BuildILayout m.ownSigs} (F : BuildIFacts o m sigs out P L) (SF : BuildIStackFacts m P)
    {imps : List Export} {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    (R : RootPartFacts m P imps calleeSems)
    (hmeet : ∀ oracle, (calleeSems oracle).Meets m.posts) (hown : OwnSafe m calleeSems)
    {r : LibRootI m.ownSigs} (hr : m.root = some r)
    (hsafe : ∀ oracle, r.Safe oracle (m.own.sem oracle (calleeSems oracle))) :
    ∀ (p : Program) (entry : String) (sz : Nat),
      RootIs r (fun oracle => m.own.sem oracle (calleeSems oracle)) m.costs m.stacks p →
      P.name P.s.fns.length = entry →
      openBound P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (viewP P.out P.passes).main ≤ sz →
      EntryPlacedSound p P imps entry sz := by
  intro p entry sz hp hname hroom symTab Ctx hst hld hh hpl s₀ hctx hstart oracle
  have hC := R.compiled.ofTop R.top
  have hlen : imps.length = P.base := by simpa using congrArg List.length R.names
  -- the loader's start, whose calls of imports meet their preconditions by the open run
  have E : EntryCtx P imps symTab Ctx entry sz s₀ :=
    { compiled := hC, top := R.top, len := hlen, shape := R.shape, stable := hst, loaded := hld,
      holds := hh, ctx := hctx, start := hstart, name := hname, room := hroom, placed := hpl
      calls := fun oracle st hd hA =>
        (rootViewRuns hroot hhook F R hmeet hown hr hsafe oracle st hd hA).meet }
  -- the machine runs the open run, within the root's step bounds and stack
  have hstack := Nat.le_trans (SF.root_openBound_le hC.run R.top hlen R.names R.iface hr) hp.stack
  have H := E.soundAt oracle
    (fun _ _ _ hA => (rootViewRuns hroot hhook F R hmeet hown hr hsafe oracle _
      (Sel.calleeFn_main_data _) hA).openRunsAt) (fun k => hp.cost k oracle) hstack
  rw [← hp.events oracle] at H
  exact H

end Millipede.Comp.X64
