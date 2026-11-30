module

public import Millipede.Link.ModuleLoad
public import Millipede.Link.OpenRun
public import Millipede.Object.ModuleShape

@[expose] public section

/-!
# Facts of a compiled module's view

A module's compile checks its allocated functions in its view, the program whose first functions
are code-less stubs of its imports. The facts here carry those checks to the whole view, with any
data region, in the form the module's open run reads them. Each own function passes the
well-formedness check in the view, so the view is well formed and each own function calls only
functions before it. The compile's budget check of each own function, with the module's
potentials, is the local budget check of the whole view, because a stub has no code to check.
In a module without the entry function every own function contains `ret` and no `base`
instruction, as its compile's passes keep them.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The view's function `g` is a stub of an import below the module's own functions, and an own
function from there. -/
theorem viewP_get (out : Mod.Out) (ps : Mod.Passes) (g : Nat) :
    (viewP out ps).funs[g]? = if g < out.imports.length then
      some (stubAt (out.imports.toArray[·]?) (·.frame) g) else ps.p[g - out.imports.length]? := by
  simp only [viewP, view]
  split
  · rename_i hg
    rw [List.getElem?_append_left (by simpa using hg)]
    simp [hg]
  · rename_i hg
    rw [List.getElem?_append_right (by simp; omega)]
    simp

/-- A stub of the view has no code. -/
theorem stubAt_code (sigs : Nat → Option Mod.Sig) (fr : Mod.Sig → Nat) (g : Nat) :
    (stubAt sigs fr g).code = [] := by
  unfold stubAt; split <;> rfl

/-- Each own function of a compiled module passes the well-formedness check of its view at its
number, as the allocation check of its compile ran it. -/
theorem Part.wfFn_own {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) {j : Nat} {fn : Lin.Fn}
    (hj : P.ps.p[j]? = some fn) : wfFn ((viewP P.out P.ps).funs[·]?) (P.base + j) fn = true := by
  have F := PassFacts.of M.passes
  obtain ⟨b, hb⟩ : ∃ b, P.ps.q[j]? = some b := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hj).1; have := F.lengths; omega)⟩
  have h := all2_get F.alloc j b fn hb hj
  simp only [Bool.and_eq_true, Nat.zero_add] at h
  simpa only [viewP, List.getElem?_toArray] using h.1.1.2

/-- The own functions of a compiled module's view call only functions before them, with any data
region and any imports of the module's number. -/
theorem Part.callsDown {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) {I : List Imp}
    (hI : I.length = P.base) (mm : Nat) : CallsDownOpen (P.viewM mm) I := by
  intro i fn hi hf g args d hc
  rw [hI] at hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hj : P.ps.p[j]? = some fn := by rw [← viewP_own]; exact hf
  exact wfFn_call (Part.wfFn_own M hj) hc

/-- A compiled module's view with any data region is well formed, when the module has a function of
its own. -/
theorem Part.viewWf {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) (hne : P.ps.p ≠ [])
    (mm : Nat) : (P.viewM mm).Wf :=
  RegAlloc.check_wf (M.viewCheck hne mm)

/-- x64's instruction count of a Lin step does not read the program's data region. -/
theorem instrs_mem (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (V : Lin.Prog)
    (m i pc : Nat) (fn : Lin.Fn) (ins : Lin.Instr) :
    Millipede.X64.instrs k c mb lvo { V with mem := m } i pc fn ins =
      Millipede.X64.instrs k c mb lvo V i pc fn ins := by
  rfl

/-- Every certified position of a compiled module's view, with any data region, passes its local
budget check under the module's potentials, because the module's compile checked each of its own
functions and a stub has no code. -/
theorem Part.budget {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) (mm : Nat) :
    Sel.funsOk ((Millipede.X64.counts P.k (Compile.x64C P.o) P.o.selX64 (some P.ps.lv)).ins
      (P.viewM mm)) (RegAlloc.retLen (P.viewM mm)) Millipede.X64.κ P.ps.pot.get 0 (P.viewM mm).funs
      = true := by
  have hb := (emit_budget M.emit).1
  have hag := Millipede.X64.instrsArr_agree P.k (Compile.x64C P.o) P.o.selX64 (some P.ps.lv)
    (viewP P.out P.ps)
  refine funsOk_of_codeOk 0 _ fun g fn hg => ?_
  rw [Nat.zero_add]
  change (viewP P.out P.ps).funs[g]? = some fn at hg
  have hg' := hg
  rw [viewP_get] at hg'
  split at hg'
  · cases hg'; rw [stubAt_code]; rfl
  · rename_i hlt
    have hc := codeOk_of_funsOk _ _ hb (g - P.base) fn hg'
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)] at hc
    have hcg : ∀ pc ins, (Millipede.X64.counts P.k (Compile.x64C P.o) P.o.selX64 (some P.ps.lv)).ins
        (P.viewM mm) g pc fn ins = Millipede.X64.instrsArr P.k (Compile.x64C P.o) P.o.selX64
          (some P.ps.lv) (Sel.ticksOf (viewP P.out P.ps)) (viewP P.out P.ps).frames
          (viewP P.out P.ps).retLens (viewP P.out P.ps) g pc fn ins := fun pc ins => by
      have := hag g fn hg pc ins
      simp only [Nat.zero_add] at this
      exact (instrs_mem _ _ _ _ _ _ _ _ _ _).trans this.symm
    rw [Sel.codeOk_congr (ins' := fun i pc fn x => Millipede.X64.instrsArr P.k (Compile.x64C P.o)
      P.o.selX64 (some P.ps.lv) (Sel.ticksOf (viewP P.out P.ps)) (viewP P.out P.ps).frames
      (viewP P.out P.ps).retLens (viewP P.out P.ps) i pc fn x) hcg, show RegAlloc.retLen (P.viewM mm) = RegAlloc.retLen (viewP P.out P.ps)
      from rfl, ← RegAlloc.natAt_retLens_eq]
    exact hc

/-- Each own function of a compiled module without the entry function contains `ret` and no
`base` instruction. -/
theorem Part.shape {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) (ht : P.s.top = none)
    {j : Nat} {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn) : HasRet fn ∧ NoBaseFn fn := by
  refine M.shape hj ?_
  have F := PassFacts.of M.passes
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [F.lengths.2.2.1, Src.lin_length_none ht] at this
  exact this

/-- A function of a compiled module's view that makes a call is an own function, which contains
`ret` when the module has no entry function. -/
theorem Part.returns_of_calls {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps)
    (ht : P.s.top = none) (mm g : Nat) (hc : Millipede.X64.Calls (Sel.calleeFn (P.viewM mm) g)) :
    Millipede.X64.returns (Sel.calleeFn (P.viewM mm) g) = true := by
  obtain ⟨pc, g', args, d, hpc⟩ := hc
  unfold Sel.calleeFn at hpc ⊢
  change ((viewP P.out P.ps).funs[g]?.getD default).code[pc]? = _ at hpc
  change Millipede.X64.returns ((viewP P.out P.ps).funs[g]?.getD default) = true
  rw [viewP_get] at hpc ⊢
  split
  · rename_i hlt
    simp only [hlt, ↓reduceIte] at hpc
    simp [stubAt_code] at hpc
  · rename_i hlt
    simp only [hlt, ↓reduceIte] at hpc
    cases hf : P.ps.p[g - P.out.imports.length]? with
    | none =>
      rw [hf] at hpc
      have : (default : Lin.Fn).code = [] := rfl
      simp [this] at hpc
    | some fn =>
      simpa [Millipede.X64.returns, HasRet] using (Part.shape M ht hf).1

/-- In the view of a compiled module without the entry function, every callee that makes a call
returns. -/
theorem Part.calleesReturn {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps)
    (ht : P.s.top = none) (mm : Nat) : Millipede.X64.CalleesReturn (P.viewM mm) :=
  fun _ _ _ g _ _ _ _ hc => Part.returns_of_calls M ht mm g hc

/-- Each own function of a compiled module without the entry function returns. -/
theorem Part.ownReturns {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps)
    (ht : P.s.top = none) {j : Nat} {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn) (mm : Nat) :
    Millipede.X64.returns (Sel.calleeFn (P.viewM mm) (P.base + j)) = true := by
  unfold Sel.calleeFn
  rw [show (P.viewM mm).funs[P.base + j]? = some fn from (viewP_own P.out P.ps j).trans hj]
  simpa [Millipede.X64.returns, HasRet] using (Part.shape M ht hj).1

/-- No own function of a compiled module without the entry function has a `base` instruction. -/
theorem Part.noBase {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps)
    (ht : P.s.top = none) : P.NoBase :=
  fun _ _ x hj => (Part.shape M ht hj).2 x

end Millipede.Comp.X64
