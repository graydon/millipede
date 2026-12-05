module

public import Millipede.Target.RV64.BrLaws
public import Millipede.Target.RV64.ExtLaws
public import Millipede.Target.RV64.AbiLaws
public import Millipede.Target.SelCases
public import Millipede.Target.SelOps

@[expose] public section

/-!
# The cases of the RV64 selector

`cases` assembles the cases of one Lin step, `Sel.Cases`, for the RV64 selector at the convention
`conv k c`. The moves, operations, loads and stores follow from the operation laws, the jumps and
branches from the branch laws, the calls and returns from the call laws of the convention in use,
and the extern calls from the system-call laws.
-/

namespace Millipede.RV64.Select

open Flat (Operand BinOp)
open Millipede.RegAlloc

theorem select_ok {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    (h : select k c P mb = .ok A) :
    Sel.select (selector k c mb (Live.of P) (farOf k c P mb) P) P = .ok A := by
  unfold select at h; simp only [] at h; split at h
  · cases h
  split at h
  · unfold farOf
    split at h
    · rename_i A' hA
      split at h
      · rename_i hn; cases h; simpa [hn] using hA
      · rename_i hn; simpa [hn] using h
    · cases h
  · cases h

/-- An accepted selection with caller-saved locations passed the clobber check. -/
theorem clob_of_select {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    (h : select k c P mb = .ok A) : Sel.ClobOk (conv k c mb) P := by
  unfold select at h; simp only [] at h; split at h
  · cases h
  split at h
  · rename_i hc
    rcases hc with rfl | hc
    · exact Or.inr fun ins y => by
        simp only [conv, Alloc.Classes.across, cls, Nat.add_zero, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]; omega
    · exact Or.inl hc
  · cases h

/-- An accepted selection under the standard convention passed the check of its arguments. -/
theorem abiArgs_of_select {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    (h : select k c P mb = .ok A) (ha : mb.abi = true) : abiArgs k c (Live.of P) P = true := by
  unfold select at h; simp only [] at h; split at h
  · cases h
  · rename_i hn; simp only [ha, true_and] at hn; simpa using hn

section Cases
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {symTab : String → Option UInt64}
  {lo N : Nat}

/-- Every extern call the selector accepts has one of the five shapes. -/
theorem selInstr_ext {i pc : Nat} {fn : Lin.Fn} {sym : String} {nr : Bool} {x : Nat}
    {args : List Flat.ExtArg} {b : List SI} {d : List (String × List UInt8)}
    (h : (selector k c mb (Live.of P) (farOf k c P mb) P).instr P i pc fn (.ext sym nr x args) =
      .ok (b, d)) :
    Sel.ExtShape sym nr args := by
  simp only [selector, selInstr] at h
  split at h
  · exact Or.inl ⟨_, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, rfl⟩)))
  · cases h

/-- The cases of the RV64 selector at the convention `conv k c`. -/
theorem cases (hk : k ≤ 12 ∧ c ≤ 10) (hsel : select k c P mb = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (conv k c mb).frameModel ≤ 8 * N) :
    Sel.Cases (A := arch) linux (conv k c mb) P A symTab lo N (Live.flex P)
      ((counts k c mb (Live.of P) (farOf k c P mb)).ins P)
      (selector k c mb (Live.of P) (farOf k c P mb) P) where
  mov := ((Sel.Ops.sim_mov (selOps_laws (mb := mb) (lvo := Live.of P) hk) asm_laws laws
    (select_ok hsel) hwf).at _).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by rcases h with rfl | ⟨rfl, rfl⟩ <;> rfl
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
  call := by
    cases ha : mb.abi
    · exact (calls_laws hk ha).sim_call (selOps_laws (mb := mb) (lvo := Live.of P) hk)
        (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf hB
    · have h := abiArgs_of_select hsel ha
      simp only [abiArgs, Bool.and_eq_true] at h
      exact (abiOps_laws hk ha).sim_call (selOps_laws (mb := mb) (lvo := Live.of P) hk)
        (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf hB h.1
        (Sel.AbiOps.argsCover_of h.2)
  ret := by
    cases ha : mb.abi
    · exact (calls_laws hk ha).sim_ret (selOps_laws (mb := mb) (lvo := Live.of P) hk)
        (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf (clob_of_select hsel)
    · exact (abiOps_laws hk ha).sim_ret (selOps_laws (mb := mb) (lvo := Live.of P) hk)
        (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf (clob_of_select hsel)
  exit := ((Sel.Ops.sim_exit (selOps_laws (mb := mb) (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf).step.at _).of_eq
    fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  write := ((Sel.Ops.sim_write (selOps_laws (mb := mb) (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, h⟩ => by subst h; rfl
  writeMem := ((Sel.Ops.sim_writeMem (selOps_laws (mb := mb) (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  read := ((Sel.Ops.sim_read (selOps_laws (mb := mb) (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  readMem := ((Sel.Ops.sim_readMem (selOps_laws (mb := mb) (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) asm_laws laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  tick _ _ _ _ := ⟨by simp [counts, instrs, selInstr], fun _ _ _ _ h => by
    simp only [selector, selInstr] at h; cases h; rfl⟩
  ext _ _ _ _ _ _ _ _ _ h := selInstr_ext h

end Cases

end Millipede.RV64.Select
