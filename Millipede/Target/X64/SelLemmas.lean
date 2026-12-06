module

public import Millipede.Target.X64.SelRun

/-!
# Lemmas of the patterns of selection

Facts about single patterns of the selector, the pieces of a proof of `Select.Statement`. The
arithmetic lemmas say that the machine operation a pattern uses computes Lin's operation:
`aluOpOf_value` for the ALU operations, `shiftOp_shl` and `shiftOp_shr` for shifts by a register
count, `cmp_flags` for the conditional jumps and `condOfBinOp_eval` for comparisons as words, and
`imm32Of_ofInt` and `disp_ofInt` for immediates and displacements. `runAll_movRR` and
`selectAlu_regs` run whole patterns in the machine model.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Flat (BinOp)

/-- The ALU instruction of a Lin operation computes what Lin's operation does. -/
theorem aluOpOf_value (op : BinOp) (aluOp : AluOp) (lhs rhs : BitVec 64)
    (h : aluOpOf op = some aluOp) : (aluOp.eval lhs rhs).value = some (op.eval lhs rhs) := by
  cases op <;> simp [aluOpOf] at h <;> subst h <;> rfl

/-- A 32-bit immediate that `imm32Of` chooses sign-extends to the word of the Lin immediate. -/
theorem imm32Of_ofInt (value : Nat) (imm : Int) (h : imm32Of value = some imm) :
    BitVec.ofInt 64 imm = BitVec.ofNat 64 value := by
  simp only [imm32Of, wordOf] at h
  apply BitVec.eq_of_toNat_eq
  by_cases small : value % 2 ^ 64 < 2 ^ 31
  · simp only [small, ite_true, Option.some.injEq] at h
    subst h; simp [BitVec.toNat_ofInt]; omega
  · by_cases large : 2 ^ 64 - 2 ^ 31 ≤ value % 2 ^ 64
    · simp only [small, large, ite_true, ite_false, Option.some.injEq] at h
      subst h; simp [BitVec.toNat_ofInt]; omega
    · simp [small, large] at h

/-- A displacement taken from a natural number offset adds that offset modulo `2^64`, as Lin's
`effectiveAddr` does. -/
theorem disp_ofInt (offset : Nat) :
    BitVec.ofInt 64 (offset : Int) = BitVec.ofNat 64 offset := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The count `shl r, cl` uses, the low byte of `rcx` modulo 64, is the count modulo 64. -/
theorem shift_count (rhs : BitVec 64) : rhs.toNat % 256 % 64 = rhs.toNat % 64 := by omega

/-- A left shift by the count in `rcx` computes Lin's `shl`. -/
theorem shiftOp_shl (value rhs : BitVec 64) (flags : Flags) :
    (ShiftOp.eval .shl value (rhs.toNat % 256 % 64) flags).1 = BinOp.eval .shl value rhs := by
  simp only [ShiftOp.eval, BinOp.eval, shift_count]
  split <;> simp_all

/-- A right shift by the count in `rcx` computes Lin's `shr`. -/
theorem shiftOp_shr (value rhs : BitVec 64) (flags : Flags) :
    (ShiftOp.eval .shr value (rhs.toNat % 256 % 64) flags).1 = BinOp.eval .shr value rhs := by
  simp only [ShiftOp.eval, BinOp.eval, shift_count]
  split <;> simp_all

/-- The zero flag of `cmp` holds exactly when the operands are equal. -/
theorem sub_beq_zero (lhs rhs : BitVec 64) :
    (lhs - rhs == 0#64) = decide (lhs.toNat = rhs.toNat) := by
  have key : lhs - rhs = 0#64 ↔ lhs.toNat = rhs.toNat := by
    rw [BitVec.toNat_eq, BitVec.toNat_sub]; simp; omega
  by_cases h : lhs.toNat = rhs.toNat <;> simp_all

/-- The condition code of a Lin comparison, read from the flags `cmp lhs, rhs` sets, holds
exactly when Lin's comparison does. -/
theorem cmp_flags (cmp : Lin.Cmp) (lhs rhs : BitVec 64) :
    (condOfCmp cmp).eval (AluOp.eval .cmp lhs rhs).flags = some (cmp.eval lhs rhs) := by
  cases cmp <;> simp [condOfCmp, Cond.eval, AluOp.eval, resultFlags, Lin.Cmp.eval, sub_beq_zero,
    BitVec.toNat_inj] <;> (apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq]; try omega) 

/-- `setcc` after `cmp` gives the word Lin's comparison operation gives. -/
theorem condOfBinOp_eval (op : BinOp) (cond : Cond) (lhs rhs : BitVec 64)
    (h : condOfBinOp op = some cond) :
    (cond.eval (AluOp.eval .cmp lhs rhs).flags).map (fun holds => if holds then (1 : BitVec 64) else 0) =
      some (op.eval lhs rhs) := by
  cases op <;> simp [condOfBinOp] at h <;> subst h
  · have key := cmp_flags .eq lhs rhs; simp only [condOfCmp] at key; simp [key, BinOp.eval, Lin.Cmp.eval]
  · have key := cmp_flags .ne lhs rhs; simp only [condOfCmp] at key; simp [key, BinOp.eval, Lin.Cmp.eval]
  · have key := cmp_flags .ult lhs rhs; simp only [condOfCmp] at key; simp [key, BinOp.eval, Lin.Cmp.eval]
  · have key := cmp_flags .ule lhs rhs; simp only [condOfCmp] at key; simp [key, BinOp.eval, Lin.Cmp.eval]

/-- A move between registers leaves the source's word in the destination and changes nothing
else. -/
theorem runAll_movRR (scratch dst src : Reg) (state : MachState) (value : BitVec 64)
    (hv : state.regs src = some value) :
    ∃ final, runAll (moveTo scratch (.reg dst) (.loc (.reg src))) state = some final ∧
      final.regs dst = some value ∧ (∀ r, r ≠ dst → final.regs r = state.regs r) ∧
      final.mem = state.mem ∧ final.flags = state.flags := by
  by_cases h : dst = src
  · subst h; exact ⟨state, by simp [moveTo, runAll, runCode], hv, by simp, rfl, rfl⟩
  · refine ⟨state.setReg dst value, ?_, by simp [MachState.setReg], ?_, rfl, rfl⟩
    · simp [moveTo, h, runAll, runCode, stepCode, execPlain, hv, MachState.setReg]
    · intro r hr; simp [MachState.setReg, hr]

/-- The ALU pattern over registers, with the destination not the right operand, leaves Lin's
result in the destination and changes no other register and no memory. The pattern moves the
left operand into the destination unless it is there, then applies the operation in place. -/
theorem selectAlu_regs (op : BinOp) (aluOp : AluOp) (hop : aluOpOf op = some aluOp)
    (dst lhs rhs : Reg) (hdr : dst ≠ rhs) (state : MachState) (x y : BitVec 64)
    (hx : state.regs lhs = some x) (hy : state.regs rhs = some y) :
    ∃ final, runAll (selectAlu aluOp (.reg dst) (.loc (.reg lhs)) (.loc (.reg rhs))) state =
        some final ∧
      final.regs dst = some (op.eval x y) ∧ (∀ r, r ≠ dst → final.regs r = state.regs r) ∧
      final.mem = state.mem := by
  have value := aluOpOf_value op aluOp x y hop
  have hrd : rhs ≠ dst := fun e => hdr e.symm
  by_cases hda : dst = lhs
  · subst hda
    refine ⟨{ state.setReg dst (op.eval x y) with flags := (aluOp.eval x y).flags }, ?_, ?_, ?_, rfl⟩
    · simp [selectAlu, Src.reads, hrd, moveTo, toAluSrc, toReg, aluInstr, runAll, runCode, stepCode,
        execPlain, hx, hy, value, MachState.setReg]
    · simp [MachState.setReg]
    · intro r hr; simp [MachState.setReg, hr]
  · refine ⟨{ (state.setReg dst x).setReg dst (op.eval x y) with
        flags := (aluOp.eval x y).flags }, ?_, ?_, ?_, rfl⟩
    · simp [selectAlu, Src.reads, hrd, moveTo, hda, toAluSrc, toReg, aluInstr, runAll, runCode,
        stepCode, execPlain, hx, hy, value, MachState.setReg]
    · simp [MachState.setReg]
    · intro r hr; simp [MachState.setReg, hr]

end Millipede.X64
