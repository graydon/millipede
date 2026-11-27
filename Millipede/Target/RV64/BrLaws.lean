module

public import Millipede.Target.RV64.CallLaws
public import Millipede.Target.SelBr

@[expose] public section

/-!
# The laws of the RV64 selector's jumps and branches

`brOps_laws` proves `Sel.Ops.BrLaws` for the RV64 selector. A comparison has no code of its own,
so its branch is one compare-and-branch instruction on the opposite condition, which reads the
compared register and either the operand's register or `x0` for a zero. A taken branch reaches a
label within 4 KiB and a jump one within 1 MiB.
-/

namespace Millipede.RV64.Select

open Flat (Operand BinOp)
open Millipede.RegAlloc

variable {k c : Nat} {mb : Bool} {lvo : Option LiveSets}

/-- With silent jumps on, every silent instruction is selected to no code: a `tick`, a move of a
location to itself and a silent jump. -/
theorem selInstr_silent {mb : Sel.Flags} (hj : mb.jumps = true) {P : Lin.Prog}
    {i q : Nat} {fn : Lin.Fn} {ins : Lin.Instr} {b : List SI} {d : List (String × List UInt8)}
    (hc : fn.code[q]? = some ins) (hs : Sel.silentAt fn.code q = true)
    (h : (selector k c mb lvo).instr P i q fn ins = .ok (b, d)) : b = [] := by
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
theorem brRun_branch {ω : Oracle} {cd : BrCond} {a b : Reg} {v : Bool} {t : State}
    (ha : t.regs.pc % 4 = 0) (hv : cd.holds (t.regs.get a) (t.regs.get b) = !v) :
    (selOps k c mb).BrRun (conv k c mb) linux ω (fun l => .fix .rvB12 (.branch cd a b 0) (.label l)) v t := by
  intro ρ p q l i e hri hρ hei hpc
  obtain ⟨T, w, hT, hf, rfl⟩ := resolve_branch hri
  rw [hρ] at hT; cases hT
  obtain ⟨-, rfl⟩ := isa_encode hei
  have hp : t.regs.pc = p := hpc
  have hq : p + (sext (BitVec.ofNat 12 w) <<< 1) = q := halves_reach (by decide) hf rfl
  have hq4 : q % 4 = 0 := halves_aligned hf rfl (hp ▸ ha)
  refine ⟨t.goto t.regs (if v then t.regs.pc + 4 else q), ?_, rfl, rfl, rfl, fun _ => rfl,
    fun _ h => h, ?_, fun hv' => ?_⟩
  · have x : ∀ n, exec (linux.trap ω) (.branch cd a b (BitVec.ofNat 12 w)) n t =
        some (t.goto t.regs (if v then t.regs.pc + 4 else q)) := by
      have ha' : p % 4 = 0 := hp ▸ ha
      have ha4 : (p + 4) % 4 = 0 := hp ▸ pc4 ha
      intro n; cases v <;> simp [exec, hv, State.jump, hp, hq, hq4, ha', ha4]
    exact x 4
  · show (if v then t.regs.pc + 4 else q) = _
    rw [bytes_length, hp]; rfl
  · show (if v then t.regs.pc + 4 else q) % 4 = 0
    rw [hv', ite_eq_left rfl]; exact pc4 ha

/-- The branch of a comparison RV64 branches on, of register `r` with operand `o`, decides on the
comparison of the value of `r` with that of the register `cmpReg` names for `o`. -/
theorem brRun_br {ω : Oracle} {swap : Bool} {op : BinOp} {r : Reg} {o : Operand} {t : State}
    (hop : op = .eq ∨ op = .ne ∨ op = .ult ∨ op = .ule) (ha : t.regs.pc % 4 = 0) :
    (selOps k c mb).BrRun (conv k c mb) linux ω ((brOps k c).br swap op r o)
      (Sel.cmpVal swap op (t.regs.get r) (t.regs.get (cmpReg k c o))) t := by
  have h := cond_br (swap := swap) hop (t.regs.get r) (t.regs.get (cmpReg k c o))
  simp only [brOps]
  generalize brCond swap op = p at h ⊢
  obtain ⟨cd, fl⟩ := p
  cases fl <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    exact @brRun_branch k c _ ω _ _ _ _ t ha (by rw [h])

/-- `jal x0` to a label reaches the label and changes no register. -/
theorem brRun_jal {ω : Oracle} {t : State} (ha : t.regs.pc % 4 = 0) :
    (selOps k c mb).BrRun (conv k c mb) linux ω (brOps k c).jmp false t := by
  intro ρ p q l i e hri hρ hei hpc
  obtain ⟨T, w, hT, hf, rfl⟩ := resolve_jal hri
  rw [hρ] at hT; cases hT
  obtain ⟨-, rfl⟩ := isa_encode hei
  have hp : t.regs.pc = p := hpc
  have hq : p + (sext (BitVec.ofNat 20 w) <<< 1) = q := halves_reach (by decide) hf rfl
  have hq4 : q % 4 = 0 := halves_aligned hf rfl (hp ▸ ha)
  have x : ∀ n, exec (linux.trap ω) (.jal 0 (BitVec.ofNat 20 w)) n t = some (t.goto t.regs q) := by
    have ha' : p % 4 = 0 := hp ▸ ha
    intro n; simp [exec, State.jump, Regs.set, hp, hq, hq4, ha']
  exact ⟨_, x 4, rfl, rfl, rfl, fun _ => rfl, fun _ h => h, rfl, nofun⟩

/-- RV64's jumps and branches are lawful. -/
theorem brOps_laws {mb : Sel.Flags} :
    (selOps k c mb).BrLaws (brOps k c) linux (conv k c mb) (selector k c mb lvo)
      (fun P => instrs k c mb lvo P) mb.jumps where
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
  run_cmpI {ω swap op r w c t} h hr hh ha := by
    simp only [brOps] at h
    split at h
    · rename_i hw
      cases h
      obtain ⟨rfl, hop⟩ := hw
      have hb := @brRun_br k c mb.memBase ω swap op r (.imm 0) t hop ha
      simp only [cmpReg, Regs.get_zero] at hb
      exact ⟨t, rfl, rfl, rfl, ha, fun _ _ => rfl, hb⟩
    · cases h
  run_cmpR {ω swap op r o c t} h _ hh ha hI := by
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
      have hb := @brRun_br k c mb.memBase ω swap op r o t hop ha
      rw [hm] at hb
      exact ⟨t, rfl, rfl, rfl, ha, fun _ _ => rfl, hb⟩
    · cases h
  run_jmp {ω t} ha := @brRun_jal k c mb.memBase ω t ha

end Millipede.RV64.Select
