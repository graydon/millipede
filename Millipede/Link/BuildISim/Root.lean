module

public import Millipede.Link.BuildISim.Member
public import Millipede.Link.BuildISim.Stack
public import Millipede.Link.BuildISim.RootRun

@[expose] public section

/-!
# The compiled part of a module's root runs its programs

The root's part holds one function, the entry function, into which the front lowers the root's
`init` and `step` as a reactor loop that calls the module's imports by signature. From the loader's
start the machine runs along the open run of that function in the allocated view (`EntryCtx.sound`),
so the part runs a program that is its root (`RootRuns`) when that open run reaches a reactor-step
boundary after each of the root's reactor steps, with the root's events and within the root's
static step bound, and when the function's open stack bound is within the root's static stack
bound, which the build checks (`PartBuilt.rootStack`).

The open run splits along the passes as a member's call does. `RootPre.Statement` is the run of the
view before the passes, where each import reads the words that the allocation moves into its
registers (`Part.impsPre`); its proof runs the lowered `init` and `step` by the body simulation that
a member's call uses. `RootPass.Statement` carries the marks of such a run through the passes, and
`RootPlace.Statement` holds the facts of the allocated view that the passes do not carry: the guard
that the machine's placement gives implies the plain guard, and each call of an import lends bytes
of the run's blocks. All three are open.

## Theorem map

- `ImpsExtend.before`: imports that extend the events still do when moved back from the entry maps.
- `rootOpen_of_pieces`: the open run of a root part's entry function in the allocated view runs the
  root (`ORuns`) and lends in its blocks, from the three pieces, `Part.impsPre_moved` and
  `Part.apartPre`.
- `rootPart_of_pieces`: `RootPart.Statement` from the three pieces, by `EntryCtx.sound` with
  `rootOpen_of_pieces`, `RootIs` and `PartBuilt.rootStack`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- The entry state of a root part's entry function before the passes: the entry with a zero frame,
the start's heap and blocks and the initial world. -/
abbrev Part.rootEntry (P : Part) (st : Millipede.Start) : Lin.State :=
  linEntry (P.base + P.s.fns.length) Frame.zero st.heap World.init (Blocks.start st)

/-! ## The pieces -/

/-- Piece P3a-pre: in the root part that the build accepts, when every member and the root meet
their obligations, the open run of the entry function before the passes runs the root. From every
start whose root block holds the entry function's data, at every placement of the blocks whose run
before the passes keeps them apart while its calls meet their preconditions, the run with the
imports `Part.impsPre` calls each import on its precondition, never gets stuck, stays within the
root's events and reaches a reactor-step boundary after each reactor step of the root within the
root's static bound for it (`ORuns`). It is open. -/
def RootPre.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ r, m.root = some r → (∀ oracle, r.Safe oracle (m.own.sem oracle (calleeSems oracle))) →
    ∀ (oracle : Oracle) (st : Millipede.Start), st.root.size = (viewP P.out P.passes).mainData →
      OApartWhile Millipede.X64.costModel P.viewPre (P.impsPre imps) oracle (P.rootEntry st) →
      ORuns Millipede.X64.costModel P.viewPre (P.impsPre imps) oracle (P.rootEntry st)
        (r.events oracle (m.own.sem oracle (calleeSems oracle))) (r.stepCost Millipede.X64.costModel m.costs)

/-- Piece P3a-pass: the passes carry the marks of an open run. When the open run of function `g`
of a compiled part's view before the passes, from frame `f`, runs `events` within `bound` per
reactor step (`ORuns`), then so does the open run of `g` in the allocated view from every frame
`f'` that agrees with `f` under `g`'s entry map, when the imports before and after allocation
extend the events, allocation moves the first to the second, and `f` is zero in each slot that `g`
zeroes at its entry. Each pass is an open refinement that keeps reactor-step boundaries, and the
entry copies are a quiet prefix that does not tick. It is open. -/
def RootPass.Statement : Prop :=
  ∀ (costModel : CostModel) (P : Part) (I I' : List Imp) (g : Nat) (oracle : Oracle) (f f' : Frame)
    (h : Heap) (w : World) (b : Blocks) (events : Nat → List Event) (bound : Nat → Nat),
    ModRun (x64Tgt P.o) P.o P.s P.out P.passes → P.passes.p ≠ [] → I.length = P.base →
    Alloc.ImpsMoved P.viewPre P.passes.maps I I' → ImpsExtend (I : ImpMap) → ImpsExtend (I' : ImpMap) →
    RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) f f' → (∀ y ∈ P.zerosAt.getD g [], f y = 0) →
    ORuns costModel P.viewPre I oracle (linEntry g f h w b) events bound →
    ORuns costModel (viewP P.out P.passes) I' oracle (linEntry g f' h w b) events bound

/-- Piece P3a-place: in the root part that the build accepts, the open run of the entry function in
the allocated view, from every start whose root block holds the entry function's data, meets the
guard `OApartWhile` and lends bytes of its blocks at each call of an import (`CallsLend`) when it
meets the guard that the machine's placement gives (`OApartSafeWhile`, nothing lent read-only). It
is open. -/
def RootPlace.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ r, m.root = some r → (∀ oracle, r.Safe oracle (m.own.sem oracle (calleeSems oracle))) →
    ∀ (oracle : Oracle) (st : Millipede.Start), st.root.size = (viewP P.out P.passes).mainData →
      OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        ((viewP P.out P.passes).init st) [] →
      OApartWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
          ((viewP P.out P.passes).init st) ∧
        CallsLend Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
          ((viewP P.out P.passes).init st)

/-! ## The root part from its pieces -/

/-- Imports that extend the events still do so when each is moved back from an entry map
(`impsBefore`), since the moved import reads the same arguments for its meaning and its
precondition. -/
theorem ImpsExtend.before {I : List Imp} (maps : Array (Array RegAlloc.LocMap))
    (hE : ImpsExtend (I : ImpMap)) : ImpsExtend (impsBefore maps I : ImpMap) := by
  intro g im hg oracle vs h w hw hpre
  simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hg
  obtain ⟨im₀, h₀, rfl⟩ := hg
  exact hE g im₀ (by simpa using h₀) oracle _ h w hw hpre

/-- In the root part that the build accepts, when every member and the root meet their obligations,
the open run of the entry function in the allocated view from every start whose root block holds
the entry function's data and whose run meets the machine's guard runs the root (`ORuns`) and lends
bytes of its blocks at each call of an import. `RootPlace.Statement` gives the plain guard and the
lending, `Part.apartPre` carries the guard to the view before the passes, where
`RootPre.Statement` runs the root, and `RootPass.Statement` carries the run back. -/
theorem rootOpen_of_pieces {o : Compile.Options} (hpre : RootPre.Statement o) (hpass : RootPass.Statement)
    (hpl : RootPlace.Statement o) {m : ModSrcI} {sigs : String → Option Mod.Sig} {out : Mod.Out}
    {P : Part} {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} {imps : List Export}
    (hpart : m.IsPart) (hc : m.cImports = []) (B : PartBuilt o m sigs out P) (hI : ImpsAt m P calleeSems imps)
    (hown : OwnSafe m calleeSems) {r : LibRootI m.ownSigs} (hr : m.root = some r)
    (hsafe : ∀ oracle, r.Safe oracle (m.own.sem oracle (calleeSems oracle)))
    (oracle : Oracle) (st : Millipede.Start) (hd : st.root.size = (viewP P.out P.passes).mainData)
    (hG : OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k))
      oracle ((viewP P.out P.passes).init st) []) :
    ORuns Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        ((viewP P.out P.passes).init st) (r.events oracle (m.own.sem oracle (calleeSems oracle)))
        (r.stepCost Millipede.X64.costModel m.costs) ∧
      CallsLend Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        ((viewP P.out P.passes).init st) := by
  have MR := B.compiled.run
  have htop : P.s.top.isSome = true := by rw [B.top, hr]; rfl
  obtain ⟨fnT, hfnT⟩ := Part.top_fn MR htop
  have hne : P.passes.p ≠ [] := by intro h; rw [h] at hfnT; simp at hfnT
  obtain ⟨hmov, hlen, hS⟩ := Part.impsPre_moved B hI
  obtain ⟨hA, hL⟩ := hpl m sigs out P calleeSems imps hpart hc B hI hown r hr hsafe oracle st hd hG
  rw [Part.view_init MR htop st] at hA hL ⊢
  -- the guard before the passes, the run there, and the run carried back through the passes
  have OV := hpre m sigs out P calleeSems imps hpart hc B hI hown r hr hsafe oracle st hd
    (Part.apartPre MR hne hlen hmov hS (fun _ _ => rfl) (fun _ _ => rfl) hA)
  exact ⟨hpass _ P _ _ _ oracle _ _ _ _ _ _ _ MR hne hlen hmov (hI.extend.before P.passes.maps) hI.extend
    (fun _ _ => rfl) (fun _ _ => rfl) OV, hL⟩

/-- `RootPart.Statement` follows from the three pieces of the root's open run. The loader's start
and the link's facts make an `EntryCtx`, whose calls of imports meet their preconditions and lend
bytes of the run's blocks by `rootOpen_of_pieces`. `EntryCtx.sound` concludes from that run's trace
and marks within `LibRootI.stepCost`, which `RootIs.cost` bounds by the program's step cost, and
from the entry function's open stack bound, which `PartBuilt.rootStack` bounds by
`LibRootI.stackBound` and `RootIs.stack` by the program's stack. -/
theorem rootPart_of_pieces {o : Compile.Options} (hpre : RootPre.Statement o) (hpass : RootPass.Statement)
    (hpl : RootPlace.Statement o) : RootPart.Statement o := by
  intro m sigs out P calleeSems imps hpart hc _ B hI r hr hown hsafe p entry sz hp hname hroom symTab Ctx
    hst hld hh hplaced s₀ hctx hstart oracle
  have htop : P.s.top.isSome = true := by rw [B.top, hr]; rfl
  have hopen := rootOpen_of_pieces hpre hpass hpl hpart hc B hI hown hr hsafe
  have E : EntryCtx P imps symTab Ctx entry sz s₀ :=
    { compiled := B.compiled, top := htop, len := by simpa using congrArg List.length hI.names
      shape := hI.shapes, stable := hst, loaded := hld, holds := hh, ctx := hctx, start := hstart
      name := hname, room := hroom, placed := hplaced
      calls := fun oracle st hd hG => ⟨(hopen oracle st hd hG).1.meet, (hopen oracle st hd hG).2⟩ }
  have H := E.sound oracle (fun st hd hG => (hopen oracle st hd hG).1) (fun k => hp.cost k oracle)
    (Nat.le_trans (B.rootStack hr hI) hp.stack)
  rw [← hp.events oracle] at H
  exact H

end Millipede.Comp.X64
