module

public import Millipede.Target.RV64.BrLaws
public import Millipede.Target.SelCases
public import Millipede.Target.SelOps

@[expose] public section

/-!
# The cases of the RV64 selector

`cases` assembles the cases of one Lin step, `Sel.Cases`, for the RV64 selector at the convention
`conv k c`. The moves, operations, loads and stores follow from the operation laws, and the jumps
and branches from the branch laws. The selector refuses every extern call, so the extern cases
never arise in a selected program. The cases of `call` and `ret` are arguments of `cases`, because
the shared proofs of these cases take the system-call laws, which RV64 does not yet have.
-/

namespace Millipede.RV64.Select

open Flat (Operand BinOp)
open Millipede.RegAlloc

theorem select_ok {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    (h : select k c P mb = .ok A) : Sel.select (selector k c mb (Live.of P)) P = .ok A := by
  unfold select at h; split at h
  · exact h
  · cases h

/-- An accepted selection with caller-saved locations passed the clobber check. -/
theorem clob_of_select {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    (h : select k c P mb = .ok A) : Sel.ClobOk (conv k c) P := by
  unfold select at h; split at h
  · rename_i hc
    rcases hc with rfl | hc
    · exact Or.inr fun ins y => by
        simp only [conv, Alloc.Classes.across, cls, Nat.add_zero, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]; omega
    · exact Or.inl hc
  · cases h

section Cases
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {σ : String → Option UInt64}
  {lo N : Nat}

/-- No extern call is selected, so no extern call is reached in a selected program. -/
theorem sim_ext (hsel : select k c P mb = .ok A) (hwf : P.Wf) {pred : Lin.Instr → Prop}
    (hp : ∀ ins, pred ins → ∃ sym nr x args, ins = .ext sym nr x args) :
    Sel.StepOkAt (A := arch) linux (conv k c) P A σ lo N (Live.flex P)
      ((counts k c mb (Live.of P)).ins P) pred := by
  intro ω κ s s' m cy fn f a j ins hM hi hpi hs
  obtain ⟨sym, nr, x, args, rfl⟩ := hp ins hpi
  obtain ⟨b, hC⟩ := Sel.ctx_of asm_laws (select_ok hsel) hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  simp [selector, selInstr] at hsi

/-- The cases of the RV64 selector at the convention `conv k c`, given its cases of `call` and
`ret`. -/
theorem cases (hk : k ≤ 12 ∧ c ≤ 10) (hsel : select k c P mb = .ok A) (hwf : P.Wf)
    (call : Sel.StepOkAt (A := arch) linux (conv k c) P A σ lo N (Live.flex P)
      ((counts k c mb (Live.of P)).ins P) fun i => ∃ g args d, i = .call g args d)
    (ret : Sel.StepOkAt (A := arch) linux (conv k c) P A σ lo N (Live.flex P)
      ((counts k c mb (Live.of P)).ins P) fun i => i = .ret) :
    Sel.Cases (A := arch) linux (conv k c) P A σ lo N (Live.flex P)
      ((counts k c mb (Live.of P)).ins P) (selector k c mb (Live.of P)) where
  mov := ((Sel.Ops.sim_mov (selOps_laws (mb := mb) (lvo := Live.of P) hk) asm_laws laws
    (select_ok hsel) hwf).at _).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  bin := ((Sel.Ops.sim_bin (selOps_laws (mb := mb) (lvo := Live.of P) hk) asm_laws laws
    (select_ok hsel) hwf (clob_of_select hsel)).stepAt).of_eq
    fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  load := ((Sel.Ops.sim_load (selOps_laws (mb := mb) (lvo := Live.of P) hk)
    (selOps_memLaws (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf).step.at _).of_eq
    fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  store := ((Sel.Ops.sim_store (selOps_laws (mb := mb) (lvo := Live.of P) hk)
    (selOps_memLaws (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf).step.at _).of_eq
    fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  jmp := (brOps_laws (lvo := Live.of P)).sim_jmp (selOps_laws (lvo := Live.of P) hk) asm_laws
    laws (select_ok hsel) hwf _
  jz := (brOps_laws (lvo := Live.of P)).sim_cmp (selOps_laws (lvo := Live.of P) hk) asm_laws
    laws (select_ok hsel) hwf _
    fun _ ⟨o, l, h⟩ => ⟨_, l, h ▸ Sel.Ops.cmpAs_jz (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩
  jcmp := (brOps_laws (lvo := Live.of P)).sim_jcmp (selOps_laws (lvo := Live.of P) hk) asm_laws
    laws (select_ok hsel) hwf _
  call := call
  ret := ret
  exit := sim_ext hsel hwf fun _ ⟨_, _, h⟩ => ⟨_, _, _, _, h⟩
  write := sim_ext hsel hwf fun _ ⟨_, _, _, h⟩ => ⟨_, _, _, _, h⟩
  writeMem := sim_ext hsel hwf fun _ ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, h⟩
  read := sim_ext hsel hwf fun _ ⟨_, _, h⟩ => ⟨_, _, _, _, h⟩
  readMem := sim_ext hsel hwf fun _ ⟨_, _, _, _, h⟩ => ⟨_, _, _, _, h⟩
  tick _ _ _ _ := ⟨by simp [counts, instrs, selInstr], fun _ _ _ _ h => by
    simp only [selector, selInstr] at h; cases h; rfl⟩
  ext _ _ _ _ _ _ _ _ _ h := by simp [selector, selInstr] at h

end Cases

end Millipede.RV64.Select
