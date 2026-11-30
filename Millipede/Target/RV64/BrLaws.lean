module

public import Millipede.Target.RV64.CallLaws
public import Millipede.Target.SelBr

@[expose] public section

/-!
# The laws of the RV64 selector's jumps and branches

`brOps_laws` proves `Sel.Ops.BrLaws` for the RV64 selector, near or far. A comparison has no code
of its own. Near, its branch is one compare-and-branch instruction on the opposite condition,
which reads the compared register and either the operand's register or `x0` for a zero, and
reaches a label within 4 KiB. Far, the branch on the comparison itself skips a `jal x0`, which
reaches a label within 1 MiB, so the code falls through after one step or reaches the label after
two.
-/

namespace Millipede.RV64.Select

open Flat (Operand BinOp)
open Millipede.RegAlloc

variable {k c : Nat} {mb : Sel.Flags} {lvo : Option LiveSets} {far : Bool} {Ps : Lin.Prog}

/-- With silent jumps on, every silent instruction is selected to no code: a `tick`, a move of a
location to itself and a silent jump. -/
theorem selInstr_silent {mb : Sel.Flags} (hj : mb.jumps = true) {P : Lin.Prog}
    {i q : Nat} {fn : Lin.Fn} {ins : Lin.Instr} {b : List SI} {d : List (String × List UInt8)}
    (hc : fn.code[q]? = some ins) (hs : Sel.silentAt fn.code q = true)
    (h : (selector k c mb lvo far Ps).instr P i q fn ins = .ok (b, d)) : b = [] := by
  have hh := Sel.silentHead_of hc hs
  simp only [selector] at h
  cases ins with
  | mov x o =>
    cases o with
    | slot y =>
      simp only [Sel.silentHead, beq_iff_eq] at hh
      subst hh
      simp only [selInstr] at h
      split at h
      · simp [ldTo, *] at h; obtain ⟨rfl, -⟩ := h; rfl
      · simp at h; obtain ⟨rfl, -⟩ := h; rfl
    | imm => simp [Sel.silentHead] at hh
  | jmp l | jz o l | jcmp cs l =>
    simp only [Sel.silentHead] at hh
    simp only [selInstr, hj, Sel.jumpSilent, hh, Bool.true_and, Sel.BrOps.jmpBlock,
      Sel.BrOps.jcmpBlock, ite_true] at h
    cases h; rfl
  | tick t => simp only [selInstr] at h; cases h; rfl
  | _ => simp [Sel.silentHead] at hh

/-- For a comparison RV64 branches on, the condition of `brCond swap op`, read with its operands
in the order the branch puts them, holds exactly when the comparison of `x` with `y` fails. -/
theorem cond_br {swap : Bool} {op : BinOp} (hop : op = .eq ∨ op = .ne ∨ op = .ult ∨ op = .ule)
    (x y : UInt64) :
    (if (brCond swap op).2 then (brCond swap op).1.holds y x else (brCond swap op).1.holds x y) =
      !Sel.cmpVal swap op x y := by
  rcases hop with rfl | rfl | rfl | rfl <;> cases swap <;>
    simp [brCond, BrCond.holds, Sel.cmpVal, BinOp.eval] <;> grind

/-- A branch to a label, on a condition that fails exactly when `v`, falls through when `v` and
reaches the label otherwise. -/
theorem brRun_branch {oracle : Oracle} {cd : BrCond} {a b : Reg} {v : Bool} {t : State}
    (ha : t.regs.pc % 4 = 0) (hv : cd.holds (t.regs.get a) (t.regs.get b) = !v) :
    (selOps k c mb).BrStep (conv k c mb) linux oracle
      (fun l => .fix .rvB12 (.branch cd a b 0) (.label l)) v t := by
  intro ρ p q l i e hri hρ hei hpc
  obtain ⟨T, w, hT, hf, rfl⟩ := resolve_branch hri
  rw [hρ] at hT; cases hT
  obtain ⟨-, rfl⟩ := isa_encode hei
  have hp : t.regs.pc = p := hpc
  have hq : p + (sext (BitVec.ofNat 12 w) <<< 1) = q := halves_reach (by decide) hf rfl
  have hq4 : q % 4 = 0 := halves_aligned hf rfl (hp ▸ ha)
  refine ⟨t.goto t.regs (if v then t.regs.pc + 4 else q), ?_, rfl, rfl, rfl, fun _ => rfl,
    fun _ h => h, ?_, fun hv' => ?_⟩
  · have x : ∀ n, exec (linux.trap oracle) (.branch cd a b (BitVec.ofNat 12 w)) n t =
        some (t.goto t.regs (if v then t.regs.pc + 4 else q)) := by
      have ha' : p % 4 = 0 := hp ▸ ha
      have ha4 : (p + 4) % 4 = 0 := hp ▸ pc4 ha
      intro n; cases v <;> simp [exec, hv, State.jump, hp, hq, hq4, ha', ha4]
    exact x 4
  · show (if v then t.regs.pc + 4 else q) = _
    rw [bytes_length, hp]; rfl
  · show (if v then t.regs.pc + 4 else q) % 4 = 0
    rw [hv', ite_eq_left rfl]; exact pc4 ha

/-- `jal x0` to a label reaches the label and changes no register. -/
theorem brRun_jal {oracle : Oracle} {t : State} (ha : t.regs.pc % 4 = 0) :
    (selOps k c mb).BrStep (conv k c mb) linux oracle (brOps k c far).jmp false t := by
  intro ρ p q l i e hri hρ hei hpc
  obtain ⟨T, w, hT, hf, rfl⟩ := resolve_jal hri
  rw [hρ] at hT; cases hT
  obtain ⟨-, rfl⟩ := isa_encode hei
  have hp : t.regs.pc = p := hpc
  have hq : p + (sext (BitVec.ofNat 20 w) <<< 1) = q := halves_reach (by decide) hf rfl
  have hq4 : q % 4 = 0 := halves_aligned hf rfl (hp ▸ ha)
  have x : ∀ n, exec (linux.trap oracle) (.jal 0 (BitVec.ofNat 20 w)) n t = some (t.goto t.regs q) := by
    have ha' : p % 4 = 0 := hp ▸ ha
    intro n; simp [exec, State.jump, Regs.set, hp, hq, hq4, ha']
  exact ⟨_, x 4, rfl, rfl, rfl, fun _ => rfl, fun _ h => h, rfl, nofun⟩

theorem holds_invCond (cd : BrCond) (x y : UInt64) : (invCond cd).holds x y = !cd.holds x y := by
  cases cd <;> simp [invCond, BrCond.holds] <;> grind

/-- The far branch to a label on a condition that fails exactly when `v`: when `v` the branch on
the opposite condition skips the `jal`, and otherwise the `jal` reaches the label. -/
theorem brRun_far {oracle : Oracle} {cd : BrCond} {a b : Reg} {v : Bool} {t : State}
    (ha : t.regs.pc % 4 = 0) (hv : cd.holds (t.regs.get a) (t.regs.get b) = !v) :
    (selOps k c mb).BrRun (conv k c mb) linux oracle (fun l => brTo true cd a b l) v t := by
  intro ρ p q l is code cy hr he hcd hρ hpc hh
  obtain ⟨i₁, is', hr₁, hr', rfl⟩ := Asm.resolveAt_cons_inv hr
  cases hr₁
  obtain ⟨i₂, is'', hr₂, hr'', rfl⟩ := Asm.resolveAt_cons_inv hr'
  cases hr''
  obtain ⟨e₁, es, he₁, hes, rfl⟩ := Asm.encodeAll_cons_inv he
  obtain ⟨e₂, es', he₂, hes', rfl⟩ := Asm.encodeAll_cons_inv hes
  cases hes'
  obtain ⟨-, rfl⟩ := isa_encode he₁
  rw [List.append_nil] at hcd ⊢
  obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hcd
  have hp : t.regs.pc = p := hpc
  have h8 : sext 4#12 <<< 1 = 8 := by decide
  let Q : State → Prop := fun x => arch.isa.sp x.regs = arch.isa.sp t.regs
  -- the branch on the opposite condition
  have x₁ : ∀ n, exec (linux.trap oracle) (.branch (invCond cd) a b 4) n t =
      some (t.goto t.regs (if v then t.regs.pc + 8 else t.regs.pc + 4)) := by
    intro n
    have h8a : (t.regs.pc + 8) % 4 = 0 := aligned_add (k := 8) ha rfl
    cases v <;> simp [exec, holds_invCond, hv, State.jump, ha, pc4 ha] <;>
      exact ⟨h8 ▸ h8a, by rw [h8]⟩
  have hst₁ := Sel.step_exec linux laws (oracle := oracle) (c := cy) hh he₁ (by rw [hpc]; exact hc₁)
    (x₁ (bytes (.branch (invCond cd) a b 4)).length)
  cases v
  · -- the `jal` to the label
    have hp4 : (t.goto t.regs (t.regs.pc + 4)).regs.pc =
        p + UInt64.ofNat (arch.size (.op (.branch (invCond cd) a b 4))) := by
      show t.regs.pc + 4 = _; rw [hp]; rfl
    obtain ⟨t₂, hx₂, hm₂, hw₂, hsp₂, hk₂, hR₂, hpc₂, -⟩ :=
      brRun_jal (k := k) (c := c) (mb := mb) (far := true) (oracle := oracle)
        (t := t.goto t.regs (t.regs.pc + 4)) (pc4 ha) hr₂ hρ he₂ hp4
    have hst₂ := Sel.step_exec linux laws (oracle := oracle) (c := cy + 1)
      (s := t.goto t.regs (t.regs.pc + 4)) hh he₂
      (by show t.mem.CodeAt (t.regs.pc + 4) e₂; rw [hp]; simpa [bytes_length] using hc₂) hx₂
    refine ⟨2, t₂, (Sel.Leg.one (Q := Q) hst₁ rfl rfl).trans (Sel.Leg.one (Q := Q) hst₂ rfl hsp₂),
      by omega, Nat.le_refl _, hm₂, hw₂, fun _ => hk₂ _, fun _ h => hR₂ _ h, hpc₂, nofun⟩
  · refine ⟨1, t.goto t.regs (if true then t.regs.pc + 8 else t.regs.pc + 4),
      Sel.Leg.one (Q := Q) hst₁ rfl rfl, Nat.one_pos, Nat.le_succ 1, rfl, rfl,
      fun _ => rfl, fun _ h => h, ?_, fun _ => ?_⟩
    · obtain ⟨-, rfl⟩ := isa_encode he₂
      show t.regs.pc + 8 = _
      simp only [hp, List.length_append, bytes_length, ↓reduceIte]; rfl
    · exact aligned_add (k := 8) ha rfl

/-- The branch `brTo far` to a label, on a condition that fails exactly when `v`, falls through
when `v` and reaches the label otherwise. -/
theorem brRun_brTo {oracle : Oracle} {cd : BrCond} {a b : Reg} {v : Bool} {t : State}
    (ha : t.regs.pc % 4 = 0) (hv : cd.holds (t.regs.get a) (t.regs.get b) = !v) :
    (selOps k c mb).BrRun (conv k c mb) linux oracle (fun l => brTo far cd a b l) v t := by
  cases far
  · exact Sel.Ops.BrStep.run laws (brRun_branch ha hv)
  · exact brRun_far ha hv

/-- The branch of a comparison RV64 branches on, of register `r` with operand `o`, decides on the
comparison of the value of `r` with that of the register `cmpReg` names for `o`. -/
theorem brRun_br {oracle : Oracle} {swap : Bool} {op : BinOp} {r : Reg} {o : Operand} {t : State}
    (hop : op = .eq ∨ op = .ne ∨ op = .ult ∨ op = .ule) (ha : t.regs.pc % 4 = 0) :
    (selOps k c mb).BrRun (conv k c mb) linux oracle ((brOps k c far).br swap op r o)
      (Sel.cmpVal swap op (t.regs.get r) (t.regs.get (cmpReg k c o))) t := by
  have h := cond_br (swap := swap) hop (t.regs.get r) (t.regs.get (cmpReg k c o))
  simp only [brOps]
  generalize brCond swap op = p at h ⊢
  obtain ⟨cd, fl⟩ := p
  cases fl <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    exact @brRun_brTo k c mb far oracle _ _ _ _ t ha (by rw [h])

/-- RV64's jumps and branches are lawful. -/
theorem brOps_laws {mb : Sel.Flags} :
    (selOps k c mb).BrLaws (brOps k c far) linux (conv k c mb) (selector k c mb lvo far Ps)
      (fun P => instrs k c mb lvo far P) mb.jumps where
  r0 := rfl
  r1 := rfl
  op := rfl
  src := rfl
  sel_jmp _ _ _ _ _ := rfl
  sel_jcmp _ _ _ _ _ _ := rfl
  cnt_jmp _ _ _ _ _ := rfl
  cnt_jcmp _ _ _ _ _ _ := rfl
  sel_silent hj _ _ _ _ _ _ _ hc hs h := selInstr_silent hj hc hs h
  straight_cmpI _ swap op r w c h := by
    simp only [brOps] at h
    split at h <;> cases h; simp
  straight_cmpR _ swap op r r' c h := by
    simp only [brOps] at h
    split at h <;> cases h; simp
  run_cmpI {oracle swap op r w c t} h hr hh ha := by
    simp only [brOps] at h
    split at h
    · rename_i hw
      cases h
      obtain ⟨rfl, hop⟩ := hw
      have hb := @brRun_br k c mb far oracle swap op r (.imm 0) t hop ha
      simp only [cmpReg, Regs.get_zero] at hb
      exact ⟨t, rfl, rfl, rfl, ha, fun _ _ => rfl, hb⟩
    · cases h
  run_cmpR {oracle swap op r o c t} h _ hh ha hI := by
    simp only [brOps] at h
    split at h
    · rename_i hop
      cases h
      have hm : cmpReg k c o = (src k c t1 o).2 := by
        cases o with
        | slot y => rfl
        | imm w =>
          by_cases hw : w = 0
          · subst hw
            have := hI 0 rfl
            simp [brOps, hop] at this
          · simp [cmpReg, hw]
      have hb := @brRun_br k c mb far oracle swap op r o t hop ha
      rw [hm] at hb
      exact ⟨t, rfl, rfl, rfl, ha, fun _ _ => rfl, hb⟩
    · cases h
  run_jmp {oracle t} ha := @brRun_jal k c mb far oracle t ha

end Millipede.RV64.Select
