module

public import Millipede.Link.SrcOpenRefProg
public import Millipede.Link.SrcAnswer
public import Millipede.Link.SrcLock

@[expose] public section

/-!
# The open call of a reference export in the allocated view

A module's reference export is compiled in place from its reference view, and its open call in
the view before the passes ends with the Core result (`exportRunRef_split`). The register
allocation then moves the call to the view the machine runs, where the caller's C argument words
arrive in registers. This file carries the call across the passes.

Theorem map:
- `exportAnswerRef`: the open call of a reference export in the allocated view, from a frame that
  agrees with the frame of slots at the export's entry map and from a placement of its blocks
  that stays apart, ends within the Core body's steps with every import call meeting its
  precondition and the Core result in place (`RefEnd`). The guard goes back to the view before
  the passes (`Part.apartPre`), `exportRunRef_split` ends the call there and `Part.allocCall`
  carries the end forward.
-/

namespace Millipede.Comp.X64

open Millipede.Flat
open Millipede.Mod (viewP ModRun x64Tgt)

/-- The open call of a reference export `d` of a compiled module of the driver's split, in the
allocated view, ends within the steps of the Core body with the Core result (`RefEnd`), and each of
its calls of an import meets the import's precondition. The call starts from a frame `f` that agrees
with the frame of slots `G` at the export's entry map, where `G` holds zero in each slot that the
export zeroes at entry, from the root and lent blocks of `start`, when the reference function's
entry facts hold at `G` (`RefRootEntry`) in the open run of the module's imports before the
passes, when its exit stores can run (`PadExitOk`), and when the placement stays apart in the allocated view. -/
theorem exportAnswerRef {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {parts : List Part} {P : Part}
    {f : FnDef} {d : RefDef} {j : Nat} {sg : Mod.Sig} {l : Compile.Lowered} {I : List Imp}
    (hsplit : Mod.driverSplitRef o modOf top extras refs p x64Linux = .ok (parts.map (·.s)))
    (hP : P ∈ parts) (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (A : RefExportAdded extras refs f d)
    (hexp : P.out.exports[j]? = some sg) (hsrc : sg.name = d.name)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l)
    (hlen : I.length = P.base) (hread : ImpsReadSig P.out.imports I)
    (hdata : ∀ g im gf, openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I)) g = some im →
      (openProgRef modOf extras refs l).funs[g]? = some gf → gf.data ≤ im.stack)
    {oracle : Oracle} {start : Millipede.Start} {lent : List Block} {ext : Nat → Option Nat}
    {env : Env d.params} {G f' : Frame} {w : World}
    (hAg : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0) G f')
    (hz : ∀ y ∈ P.zerosAt.getD (P.base + j) [], G y = 0)
    (R : RefRootEntry (openRun Millipede.X64.costModel oracle
      (openCalleeImps (openFunsRef modOf extras refs l)
        (openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length
          (Imp.ofList (impsBefore P.passes.maps I))))) d start lent ext env G w)
    (hpad : PadExitOk d ext)
    (hA : OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
      (linEntry (P.base + j) f' start.heap w (Blocks.lending start lent))) :
    ∃ (s : Flat.State) (clk : Nat),
      OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f' start.heap w
        (Blocks.lending start lent) ⟨(refKey d).ret.map (·.eval s.frame), s.mem, s.world⟩ clk ∧
      CallsMeet Millipede.X64.costModel (viewP P.out P.passes) I oracle
        (linEntry (P.base + j) f' start.heap w (Blocks.lending start lent)) ∧
      clk ≤ (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w).steps ∧
      RefEnd d start lent ext G
        (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w) s := by
  -- the passes' facts: the imports before the passes and their stacks
  have hp : P.passes.p ≠ [] := Part.exports_ne hC hexp
  have hmoved := Part.impsBefore_moved hC (by simpa [impsBefore] using hlen) hread
  have hlenPre : (impsBefore P.passes.maps I).length = P.base := by simp [impsBefore, hlen]
  have hS := fun g im im' (a : Imp.ofList (impsBefore P.passes.maps I) g = some im)
    (b : Imp.ofList I g = some im') => impsBefore_stack a b
  -- the guard before the passes, the open call there, and the call carried forward
  have hApre := Part.apartPre hC hp hlenPre hmoved hS hAg hz hA
  obtain ⟨s, hO, hM, hclk, hE⟩ := exportRunRef_split hsplit hP hC A hexp hsrc hl hlen hdata R hpad hApre
  obtain ⟨clk', hle, hO', hM'⟩ := Part.allocCall hC hp hlenPre hmoved hS hAg hz hO hM
  exact ⟨s, clk', hO', hM', Nat.le_trans hle hclk, hE⟩

end Millipede.Comp.X64
