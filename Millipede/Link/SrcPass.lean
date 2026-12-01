module

public import Millipede.Link.LinkShape
public import Millipede.Link.SrcStub
public import Millipede.Link.ModuleView
public import Millipede.Object.ModuleAlloc

@[expose] public section

/-!
# The passes of a compiled module on its views

A module runs its linearized functions through four passes before selection: the identity
operations, the branch pass, the entry copies and register allocation. Each pass is checked one
function at a time while the module compiles, and this module turns those checks into facts about
the module's views, the programs whose first functions are its imports' stubs and whose other
functions are its own after a given pass. The open simulations of the passes read these facts.

Theorem map:
- `Part.viewAt_f1`: the view after the identity operations is the view before the passes, or the
  pass applied to it, from `PassFacts.f1`.
- `Part.branch_check`: with the branch pass on, the branch checker accepts the view after the
  identity operations against the view after the branch pass, from `PassFacts.front`.
- `Part.viewAt_q`: the view after the entry copies is `EntryCopy.insert` of the view after the
  branch pass, with the slots `Part.copiesAt` and no zeroed slots, from `PassFacts.qc`.
- `Part.alloc_check`: the allocation checker accepts the view after the entry copies against the
  allocated view `Part.viewM`, from `PassFacts.alloc` and `ModRun.viewCheck`.
- `view_all2` and `view_wfCheck` carry a check of each stub and each own function to a check of a
  whole view, and feed the last three.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## Checks of a whole view -/

theorem stubAt_opsBelow (sigs : Nat → Option Mod.Sig) (fr : Mod.Sig → Nat) (g : Nat) :
    RegAlloc.opsBelow (stubAt sigs fr g).ret (stubAt sigs fr g).frame = true := by
  unfold stubAt; split <;> simp [stubOf, RegAlloc.opsBelow]

theorem idOpsFn_stubAt (sigs : Nat → Option Mod.Sig) (fr : Mod.Sig → Nat) (g : Nat) :
    RegAlloc.idOpsFn (stubAt sigs fr g) = stubAt sigs fr g := by
  unfold stubAt; split <;> rfl

/-- A check of each pair of functions of two views holds of the views when it holds of each pair
of stubs and of each pair of own functions. -/
theorem view_all2 {F : Nat → Lin.Fn → Lin.Fn → Bool} {base : Nat} {stub stub' : Nat → Lin.Fn}
    {own own' : List Lin.Fn} (hl : own'.length = own.length)
    (hs : ∀ g, g < base → F g (stub g) (stub' g) = true)
    (ho : ∀ j a b, own[j]? = some a → own'[j]? = some b → F (base + j) a b = true) :
    RegAlloc.all2 F 0 (view base stub own).funs (view base stub' own').funs = true := by
  refine all2_of_get (by simp [view, hl]) fun g a b ha hb => ?_
  rw [Nat.zero_add]
  rw [view_get] at ha hb
  split at ha
  · rename_i hg
    simp only [hg, ite_true] at hb; cases ha; cases hb; exact hs g hg
  · rename_i hg
    simp only [hg, ite_false] at hb
    have := ho _ a b ha hb
    rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt hg)] at this

/-- A view with a function of its own is well formed when its stubs have no code and each own
function passes the module's check of one function in the view. -/
theorem view_wfCheck {base : Nat} {stub : Nat → Lin.Fn} {own : List Lin.Fn} (M : Nat)
    (hne : own ≠ [])
    (hs : ∀ g, g < base → (stub g).code = [] ∧ RegAlloc.opsBelow (stub g).ret (stub g).frame = true)
    (ho : ∀ j a, own[j]? = some a → wfFn ((view base stub own).funs.toArray[·]?) (base + j) a = true) :
    RegAlloc.wfCheck { view base stub own with mem := M } = true := by
  simp only [RegAlloc.wfCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, all2_of_get rfl fun g a b ha hb => ?_⟩
  · have : 0 < own.length := List.length_pos_iff.2 hne
    simp [view]; omega
  · cases ha.symm.trans hb
    have ha' : (view base stub own).funs[g]? = some a := ha
    rw [view_get] at ha'
    split at ha'
    · rename_i hg
      cases ha'
      obtain ⟨hc, hb'⟩ := hs g hg
      simp [hc, hb']
    · rename_i hg
      have := ho _ a ha'
      rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hg)] at this
      simpa [wfFn] using this

/-! ## The views of a compiled module -/

/-- A compiled module's view before the passes, with a data region of `m` bytes: its linearized
functions after the imports' stubs, which have the frames of the imports before allocation. This
is data. -/
def Part.viewPre (P : Part) (m : Nat) : Lin.Prog :=
  { Mod.view P.base (Mod.stubAt (P.out.imports.toArray[·]?) (·.frame0)) P.s.lin with mem := m }

/-- The view of a module with the functions `fs` before allocation, whose stubs have the imports'
frames before allocation, with a data region of `M` bytes. This is data. -/
def Part.viewAt (P : Part) (M : Nat) (fs : List Lin.Fn) : Lin.Prog :=
  { view P.base (stubAt (P.out.imports.toArray[·]?) (·.frame0)) fs with mem := M }

theorem Part.viewPre_eq (P : Part) (M : Nat) : P.viewPre M = P.viewAt M P.s.lin := rfl

/-- The facts of a compiled module's passes. -/
theorem Part.Compiled.facts {P : Part} (hC : P.Compiled) :
    PassFacts (x64Tgt P.o) P.o (P.out.imports.toArray[·]?) P.base P.s.lin P.passes :=
  PassFacts.of hC.run.passes

/-- The view after the identity operations is the view before the passes with the identity
operations as moves when the option is on, and the view before the passes otherwise. -/
theorem Part.viewAt_f1 {P : Part} (hC : P.Compiled) (M : Nat) :
    P.viewAt M P.passes.f1 =
      if P.o.idOps then RegAlloc.idOps (P.viewAt M P.s.lin) else P.viewAt M P.s.lin := by
  rw [hC.facts.f1]
  cases P.o.idOps <;> simp [Part.viewAt, RegAlloc.idOps, view, idOpsFn_stubAt]

/-- The facts of the branch pass hold nothing at the imports' stubs. -/
theorem Part.fs_stub {P : Part} (hC : P.Compiled) {g : Nat} (hg : g < P.base) :
    P.passes.fs.getD g #[] = #[] := by
  have h := congrArg Prod.snd hC.facts.qf
  simp only at h
  rw [h]
  unfold branchStep branchOwn
  split
  · dsimp only; split
    · simp only [Array.getD]; split <;> simp_all
    · simp only [Array.getD]; split <;> simp
  · simp only [Array.getD]; split <;> simp

/-- With the branch pass on, the branch checker accepts the view after the identity operations
against the view after the branch pass, with the module's facts. -/
theorem Part.branch_check {P : Part} (hC : P.Compiled) (hb : branchesOn P.o = true)
    (hne : P.s.lin ≠ []) (M : Nat) :
    RegAlloc.Branch.check (P.viewAt M P.passes.f1) (P.viewAt M P.passes.qb) P.passes.fs = true := by
  have F := hC.facts
  obtain ⟨h1, -, -, -, hqb⟩ := F.lengths
  simp only [RegAlloc.Branch.check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨by simp [Part.viewAt, view, h1, hqb], rfl⟩,
    view_all2 (by rw [h1, hqb]) (fun g hg => ?_) (fun j a b ha hb' => ?_)⟩, ?_⟩
  · simp [RegAlloc.Branch.fnOk, RegAlloc.Branch.factsOf, Part.fs_stub hC hg, stubAt_code,
      RegAlloc.all2]
  · have h := all2_get F.front j a b ha hb'
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.zero_add] at h
    exact h.1
  · refine view_wfCheck M (fun h => hne (List.eq_nil_of_length_eq_zero (by
      rw [← hqb, h]; rfl))) (fun g _ => ⟨stubAt_code _ _ g, stubAt_opsBelow _ _ g⟩)
      (fun j a ha => ?_)
    obtain ⟨a0, ha0⟩ : ∃ a0, P.passes.f1[j]? = some a0 := ⟨_, List.getElem?_eq_getElem (by
      have := (List.getElem?_eq_some_iff.1 ha).1; omega)⟩
    have h := all2_get F.front j a0 a ha0 ha
    simp only [Bool.and_eq_true, Nat.zero_add] at h
    exact h.2

/-- The slots copied at the entry of function `g` of a module's view: none for an import or for a
function that starts with a conditional jump, and the module's copies otherwise. This is data. -/
def Part.copiesAt (P : Part) (g : Nat) : List Nat :=
  if g < P.base then []
  else if (P.passes.qb[g - P.base]?).any startsJz then [] else P.passes.cs.getD g []

/-- The view after the entry copies is the entry-copy pass `EntryCopy.insert` on the view after the
branch pass, with the slots `Part.copiesAt` and no zeroed slots. -/
theorem Part.viewAt_q {P : Part} (hC : P.Compiled) (M : Nat) :
    P.viewAt M P.passes.q = RegAlloc.EntryCopy.insert P.copiesAt [] (P.viewAt M P.passes.qb) := by
  rw [hC.facts.qc]
  simp only [RegAlloc.EntryCopy.insert, Part.viewAt, view, withCopies_length]
  congr 1
  apply List.ext_getElem?
  intro g
  have hv := view_get P.base (stubAt (P.out.imports.toArray[·]?) (·.frame0))
    (withCopies P.base P.passes.cs P.passes.qb) g
  have hv' := view_get P.base (stubAt (P.out.imports.toArray[·]?) (·.frame0)) P.passes.qb g
  simp only [view] at hv hv'
  rw [hv, List.getElem?_mapIdx, hv']
  split
  · rename_i hg
    have hc := stubAt_code (fun x => P.out.imports.toArray[x]?) (fun x => x.frame0) g
    simp only [RegAlloc.EntryCopy.preOf, RegAlloc.EntryCopy.copyPre, Part.copiesAt, hg, ite_true,
      List.filter_nil, List.map_nil, RegAlloc.EntryCopy.zeroPre_nil, List.nil_append, ite_self,
      Option.map_some, Option.some.injEq]
    revert hc
    generalize stubAt (fun x => P.out.imports.toArray[x]?) (fun x => x.frame0) g = sfn
    intro hc; cases sfn; simp_all [RegAlloc.EntryCopy.fnWith]
  · rename_i hg
    rw [withCopies_get]
    cases hq : P.passes.qb[g - P.base]? with
    | none => rfl
    | some fn =>
      simp only [Option.map_some, Option.some.injEq]
      have hgb : P.base + (g - P.base) = g := by omega
      unfold RegAlloc.EntryCopy.preOf
      simp only [RegAlloc.EntryCopy.zeroPre_nil, List.nil_append, Part.copiesAt, hg, ite_false, hq,
        Option.any_some, hgb]
      by_cases hm : g = P.base + P.passes.qb.length - 1
      · simp only [eq_true hm, ite_true]
        rw [mainJumps_of (fn := fn) (by
          show (_ ++ _)[P.base + P.passes.qb.length - 1]? = some fn
          rw [← hm, hv']; simp only [hg, ite_false, hq])]
        cases startsJz fn <;> simp [RegAlloc.EntryCopy.copyPre]
      · simp only [eq_false hm, ite_false]
        cases startsJz fn <;> simp [RegAlloc.EntryCopy.copyPre]

/-- The allocation checker accepts the view after the entry copies against the allocated view,
with the module's maps, when the module has a function of its own. -/
theorem Part.alloc_check {P : Part} (hC : P.Compiled) (hne : P.passes.p ≠ []) (M : Nat) :
    RegAlloc.check (P.viewAt M P.passes.q) (P.viewM M) P.passes.maps = true := by
  have F := hC.facts
  obtain ⟨-, hq, hp, -, -⟩ := F.lengths
  have hv := hC.run.viewCheck hne M
  simp only [RegAlloc.check, Bool.and_eq_true, beq_iff_eq] at hv ⊢
  refine ⟨⟨⟨by simp [Part.viewAt, viewP, view, hq, hp], rfl⟩,
    view_all2 (by rw [hq, hp]) (fun g _ => ?_) (fun j a b ha hb => ?_)⟩, hv.2⟩
  · unfold stubAt; split <;> simp [RegAlloc.fnOk, stubOf, RegAlloc.all2]
  · have h := all2_get F.alloc j a b ha hb
    simp only [Bool.and_eq_true, Nat.zero_add] at h
    have h3 := h.1.1.1.1.1.2
    rw [RegAlloc.natAt_retLens_eq] at h3
    exact h3

end Millipede.Comp.X64
