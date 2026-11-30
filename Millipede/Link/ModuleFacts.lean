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
theorem Part.wfFn_own {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) {j : Nat} {fn : Lin.Fn}
    (hj : P.passes.p[j]? = some fn) : wfFn ((viewP P.out P.passes).funs[·]?) (P.base + j) fn = true := by
  have F := PassFacts.of M.passes
  obtain ⟨b, hb⟩ : ∃ b, P.passes.q[j]? = some b := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hj).1; have := F.lengths; omega)⟩
  have h := all2_get F.alloc j b fn hb hj
  simp only [Bool.and_eq_true, Nat.zero_add] at h
  simpa only [viewP, List.getElem?_toArray] using h.1.1.2

/-- The own functions of a compiled module's view call only functions before them, with any data
region and any imports of the module's number. -/
theorem Part.callsDown {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) {I : List Imp}
    (hI : I.length = P.base) (mm : Nat) : CallsDownOpen (P.viewM mm) I := by
  intro i fn hi hf g args d hc
  rw [hI] at hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hj : P.passes.p[j]? = some fn := by rw [← viewP_own]; exact hf
  exact wfFn_call (Part.wfFn_own M hj) hc

/-- A compiled module's view with any data region is well formed, when the module has a function of
its own. -/
theorem Part.viewWf {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hne : P.passes.p ≠ [])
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
theorem Part.budget {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (mm : Nat) :
    Sel.funsOk ((Millipede.X64.counts P.k (Compile.x64C P.o) P.o.selX64 (some P.passes.lv)).ins
      (P.viewM mm)) (RegAlloc.retLen (P.viewM mm)) Millipede.X64.costModel P.passes.pot.get 0 (P.viewM mm).funs
      = true := by
  have hb := (emit_budget M.emit).1
  have hag := Millipede.X64.instrsArr_agree P.k (Compile.x64C P.o) P.o.selX64 (some P.passes.lv)
    (viewP P.out P.passes)
  refine funsOk_of_codeOk 0 _ fun g fn hg => ?_
  rw [Nat.zero_add]
  change (viewP P.out P.passes).funs[g]? = some fn at hg
  have hg' := hg
  rw [viewP_get] at hg'
  split at hg'
  · cases hg'; rw [stubAt_code]; rfl
  · rename_i hlt
    have hc := codeOk_of_funsOk _ _ hb (g - P.base) fn hg'
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)] at hc
    have hcg : ∀ pc ins, (Millipede.X64.counts P.k (Compile.x64C P.o) P.o.selX64 (some P.passes.lv)).ins
        (P.viewM mm) g pc fn ins = Millipede.X64.instrsArr P.k (Compile.x64C P.o) P.o.selX64
          (some P.passes.lv) (Sel.ticksOf (viewP P.out P.passes)) (viewP P.out P.passes).frames
          (viewP P.out P.passes).retLens (viewP P.out P.passes) g pc fn ins := fun pc ins => by
      have := hag g fn hg pc ins
      simp only [Nat.zero_add] at this
      exact (instrs_mem _ _ _ _ _ _ _ _ _ _).trans this.symm
    rw [Sel.codeOk_congr (ins' := fun i pc fn x => Millipede.X64.instrsArr P.k (Compile.x64C P.o)
      P.o.selX64 (some P.passes.lv) (Sel.ticksOf (viewP P.out P.passes)) (viewP P.out P.passes).frames
      (viewP P.out P.passes).retLens (viewP P.out P.passes) i pc fn x) hcg, show RegAlloc.retLen (P.viewM mm) = RegAlloc.retLen (viewP P.out P.passes)
      from rfl, ← RegAlloc.natAt_retLens_eq]
    exact hc

/-- Each own function of a compiled module without the entry function contains `ret` and no
`base` instruction. -/
theorem Part.shape {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (ht : P.s.top = none)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) : HasRet fn ∧ NoBaseFn fn := by
  refine M.shape hj ?_
  have F := PassFacts.of M.passes
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [F.lengths.2.2.1, Src.lin_length_none ht] at this
  exact this

/-- A function of a compiled module's view that makes a call and comes before the entry function
is a function of the module's table, which contains `ret`. -/
theorem Part.returns_of_calls {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (mm g : Nat) (hlt : g < P.base + P.s.fns.length)
    (hc : Millipede.X64.Calls (Sel.calleeFn (P.viewM mm) g)) :
    Millipede.X64.returns (Sel.calleeFn (P.viewM mm) g) = true := by
  obtain ⟨pc, g', args, d, hpc⟩ := hc
  unfold Sel.calleeFn at hpc ⊢
  change ((viewP P.out P.passes).funs[g]?.getD default).code[pc]? = _ at hpc
  change Millipede.X64.returns ((viewP P.out P.passes).funs[g]?.getD default) = true
  rw [viewP_get] at hpc ⊢
  split
  · rename_i hlt
    simp only [hlt, ↓reduceIte] at hpc
    simp [stubAt_code] at hpc
  · rename_i hlt'
    simp only [hlt', ↓reduceIte] at hpc
    cases hf : P.passes.p[g - P.out.imports.length]? with
    | none =>
      rw [hf] at hpc
      have : (default : Lin.Fn).code = [] := rfl
      simp [this] at hpc
    | some fn =>
      have hj : g - P.out.imports.length < P.s.fns.length := by
        have : P.out.imports.length = P.base := rfl
        omega
      simpa [Millipede.X64.returns, HasRet] using (M.shape hf hj).1

/-- In the view of a compiled module, every callee that makes a call returns: a call names a
function before its caller, so never the entry function, which comes last. -/
theorem Part.calleesReturn {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (mm : Nat) :
    Millipede.X64.CalleesReturn (P.viewM mm) := by
  intro i fi pc g args d hi hpc hc
  have hstub : P.base ≤ i := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have h := (viewP_get P.out P.passes i)
    change (P.viewM mm).funs[i]? = _ at h
    rw [hi, if_pos hlt] at h
    cases h
    simp [stubAt_code] at hpc
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hstub
  have hj : P.passes.p[j]? = some fi := by rw [← viewP_own]; exact hi
  have hlt := wfFn_call (Part.wfFn_own M hj) (List.mem_of_getElem? hpc)
  have hlen : P.base + j < P.base + P.s.fns.length + 1 := by
    have h1 := (List.getElem?_eq_some_iff.1 hi).1
    have F := PassFacts.of M.passes
    have h2 := F.lengths.2.2.1
    have h3 : P.s.lin.length ≤ P.s.fns.length + 1 := by
      simp only [Src.lin, List.length_append, List.length_map]; split <;> simp
    simp only [viewP, view, List.length_append, List.length_map, List.length_range] at h1
    have : P.out.imports.length = P.base := rfl
    omega
  exact Part.returns_of_calls M mm g (by omega) hc

/-- Each own function of a compiled module without the entry function returns. -/
theorem Part.ownReturns {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (ht : P.s.top = none) {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) (mm : Nat) :
    Millipede.X64.returns (Sel.calleeFn (P.viewM mm) (P.base + j)) = true := by
  unfold Sel.calleeFn
  rw [show (P.viewM mm).funs[P.base + j]? = some fn from (viewP_own P.out P.passes j).trans hj]
  simpa [Millipede.X64.returns, HasRet] using (Part.shape M ht hj).1

/-- No own function of a compiled module without the entry function has a `base` instruction. -/
theorem Part.noBase {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (ht : P.s.top = none) : P.NoBase :=
  fun _ _ x hj => (Part.shape M ht hj).2 x

end Millipede.Comp.X64
