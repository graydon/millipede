module

public import Millipede.Target.A64.SelBLaws

@[expose] public section

/-!
# Runs of the frame record's push and pop on arm64

The entry of every function of the arm64 module selector starts with `fpEntry`, which pushes the
frame record: `sub sp, sp, #16; str x29, [sp]; str x30, [sp, #8]; mov x29, sp`. A call reaches it
by `bl`, which leaves the return address in `x30`, so after `fpEntry` the return address is in the
record's second word. This module proves what `fpEntry` does when it runs, as a leg of the machine
run whose `sp` stays within the two words of the record and the caller's activation.

## Theorem map

`run_fpEntry` runs the push. It takes the first step by `exec_addImm` and the last three as
straight-line code (`Sel.run_straight`), whose stores `run_stIs` gives.
-/

namespace Millipede.A64.CSel

open Flat (Operand)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa W

/-- `sub sp, sp, #16` moves `sp` down by two words. -/
theorem exec_sub16 {oracle : Oracle} {t : State} {lo i : Nat} (ha : t.regs.pc % 4 = 0)
    (hsp : t.regs.x 31 = Sel.wa lo i) (hi : 2 ≤ i) (htop : lo + 8 * i < 2 ^ 64) :
    exec (linux.trap oracle) (.addImm true true false 31 31 16 false) 4 t =
      some (t.goto (t.regs.set 31 (Sel.wa lo (i - 2))) (t.regs.pc + 4)) := by
  rw [exec_addImm ha]
  simp only [Bool.false_eq_true, ite_false, hsp, addSub_sub]
  rw [show ((16 : BitVec 12).toNat.toUInt64 <<< 0 : UInt64) = UInt64.ofNat (8 * 2) by decide,
    Sel.wa_sub_words hi htop]

/-- The push of the frame record, run with `sp` at word `i`, takes four steps. It leaves `sp` and
`x29` at word `i - 2`, the old `x29` in that word and the old `x30`, the return address after a
`bl`, in the next. It keeps every other word and every register but `sp`, `x29` and `x15`, and
throughout the run `sp` is at word `i` or `i - 2`. -/
theorem run_fpEntry {oracle : Oracle} {t : State} {lo N i : Nat} {code : List UInt8} (c : Nat)
    (hi : 2 ≤ i) (hiN : i ≤ N) (hR : Sel.Region t.mem lo N) (hsp : t.regs.x 31 = Sel.wa lo i)
    (hlo : lo % 16 = 0) (hi2 : i % 2 = 0) (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0)
    (hwx : t.mem.WxorX) (he : Asm.encodeAll isa fpEntry = some code)
    (hc : t.mem.CodeAt t.regs.pc code) :
    ∃ t', Sel.Leg (A := arch) linux oracle (Sel.SpFrom lo N (i - 2)) t c 4 t' ∧
      t'.regs.x 31 = Sel.wa lo (i - 2) ∧ t'.regs.x 29 = Sel.wa lo (i - 2) ∧
      t'.regs.pc = t.regs.pc + 16 ∧ t'.world = t.world ∧
      Memory.Frame t.mem t'.mem ∧ t'.mem.WxorX ∧ Sel.LowSame lo t.mem t'.mem ∧
      Sel.Region t'.mem lo N ∧ Sel.word t'.mem lo (i - 2) = t.regs.x 29 ∧
      Sel.word t'.mem lo (i - 2 + 1) = t.regs.x 30 ∧
      (∀ q, q < N → q ≠ i - 2 → q ≠ i - 2 + 1 → Sel.word t'.mem lo q = Sel.word t.mem lo q) ∧
      ∀ r : Reg, r ≠ 31 → r ≠ 29 → r ≠ 15 → t'.regs.x r = t.regs.x r := by
  have htop := hR.top
  -- the first step, `sub sp, sp, #16`
  obtain ⟨e1, es1, he1, hes1, rfl⟩ := Asm.encodeAll_cons_inv he
  obtain ⟨hc1, hc2⟩ := Sel.codeAt_append _ _ _ _ hc
  obtain ⟨-, rfl⟩ := isa_encode he1
  have x1 := exec_sub16 (oracle := oracle) ha hsp hi (by omega)
  have st1 := step_one (c := c) hh he1 hc1 x1
  let t1 := t.goto (t.regs.set 31 (Sel.wa lo (i - 2))) (t.regs.pc + 4)
  have hsp1 : t1.regs.x 31 = Sel.wa lo (i - 2) := by simp [t1]
  have h16 : t1.regs.x 31 % 16 = 0 := by rw [hsp1]; exact wa16 hlo (by omega) (by omega)
  -- the stores of `x29` and `x30` into the record
  obtain ⟨m2, hw2, hR2, hF2, hv2, hrest2⟩ := Sel.writeWord_wa hR (show i - 2 < N by omega) (t.regs.x 29)
  obtain ⟨t2, r2, hm2, hww2, hpc2, hx2⟩ := run_stIs (oracle := oracle) (x := 0) (r := 29) (t := t1)
    hsp1 h16 (by unfold maxFrame; omega) (by decide) (by simpa [t1] using hh)
    (by simpa [t1] using aligned_add4 ha) (by simpa [t1, getZ_eq] using hw2)
  have hsp2 : t2.regs.x 31 = Sel.wa lo (i - 2) := by rw [hx2 _ (by decide)]; exact hsp1
  obtain ⟨m3, hw3, hR3, hF3, hv3, hrest3⟩ := Sel.writeWord_wa (hm2 ▸ hR2) (show i - 2 + 1 < N by omega)
    (t.regs.x 30)
  obtain ⟨t3, r3, hm3, hww3, hpc3, hx3⟩ := run_stIs (oracle := oracle) (x := 1) (r := 30) (t := t2)
    hsp2 (by rw [hsp2, ← hsp1]; exact h16) (by unfold maxFrame; omega) (by decide)
    (by rw [hww2]; simpa [t1] using hh) (by rw [hpc2]; exact aligned_add (by simpa [t1] using aligned_add4 ha) (Nat.mul_mod_right 4 _))
    (by rw [show t2.regs.getZ 30 = t.regs.x 30 by
          simp only [getZ_eq, hx2 30 (by decide)]; simp [t1]]; simpa [hm2] using hw3)
  -- the last step, `mov x29, sp`
  have hpc1' : t1.regs.pc % 4 = 0 := by simpa [t1] using aligned_add4 ha
  have hpc2' : t2.regs.pc % 4 = 0 := by rw [hpc2]; exact aligned_add hpc1' (Nat.mul_mod_right 4 _)
  have hpc3' : t3.regs.pc % 4 = 0 := by rw [hpc3]; exact aligned_add hpc2' (Nat.mul_mod_right 4 _)
  have hsp3 : t3.regs.x 31 = Sel.wa lo (i - 2) := by rw [hx3 _ (by decide)]; exact hsp2
  let t4 := t3.goto (t3.regs.set 29 (Sel.wa lo (i - 2))) (t3.regs.pc + 4)
  have x4 : exec (linux.trap oracle) (.addImm true false false 29 31 0 false) 4 t3 = some t4 := by
    rw [exec_addImm hpc3']; simp only [Bool.false_eq_true, ite_false, addSub_add]
    have h0 : t3.regs.x 31 + (BitVec.toNat (0 : BitVec 12)).toUInt64 <<< 0 = Sel.wa lo (i - 2) := by
      rw [hsp3, show ((BitVec.toNat (0 : BitVec 12)).toUInt64 <<< 0 : UInt64) = 0 from rfl, UInt64.add_zero]
    exact congrArg (fun v => some (t3.goto (t3.regs.set 29 v) (t3.regs.pc + 4))) h0
  have r4 : runA oracle (stIs 0 29 ++ stIs 1 30 ++ [.addImm true false false 29 31 0 false]) t1 =
      some t4 := by
    rw [runA_append, runA_append, r2, Option.bind_some, r3, Option.bind_some,
      runA_cons (by rw [hww3, hww2]; simpa [t1] using hh) rfl x4]; rfl
  have hes : es1 = Asm.encodeAll isa (stIs 0 29 ++ stIs 1 30 ++ [.addImm true false false 29 31 0 false]) := by
    rw [← hes1]; rfl
  obtain ⟨hrun, hF4, hwx4, hpc4, hall⟩ := Sel.run_straight (A := arch) (abi := linux) laws
    (s := t1) (c + 1) hwx hes.symm
    (by show t.mem.CodeAt (t.regs.pc + 4) es1; rw [bytes_length] at hc2; simpa using hc2)
    (straight_all (by
      simp [stIs, farPre, farA, plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, zw]))
    r4
  have hsp4 : t4.regs.x 31 = Sel.wa lo (i - 2) := by
    simp only [t4, goto_regs, Regs.set_x]; rw [ite_eq_right_of_eq_false _ _ (by decide)]; exact hsp3
  refine ⟨t4, ?_, hsp4, by simp [t4], ?_, by simp [t4, hww3, hww2, t1], ?_, ?_, ?_, ?_, ?_, ?_,
    fun q hq h1 h2 => ?_, fun r h31 h29 h15 => ?_⟩
  · have L1 := Sel.Leg.one (Q := Sel.SpFrom lo N (i - 2)) st1 ⟨i, by omega, hiN, hsp⟩
      ⟨i - 2, Nat.le_refl _, by omega, hsp1⟩
    exact L1.trans (Sel.Leg.of_run hrun (hall.mono fun x hx => ⟨i - 2, Nat.le_refl _, by omega,
      hx.trans hsp1⟩))
  · show t4.regs.pc = _
    rw [show t4.regs.pc = t1.regs.pc + UInt64.ofNat _ from hpc4, encodeAll_length hes.symm]
    simp [t1, stIs, farPre]; rw [UInt64.add_assoc]; rfl
  · show Memory.Frame t.mem t4.mem; exact hF4
  · exact hwx4
  · show Sel.LowSame lo t.mem t3.mem
    rw [hm3]
    have l2 := Sel.writeWord_wa_low (hm2 ▸ hR2 : Sel.Region t2.mem lo N) (by omega) hw3
    rw [hm2] at l2
    exact (Sel.writeWord_wa_low hR (by omega) hw2).trans l2
  · show Sel.Region t3.mem lo N; rw [hm3]; exact hR3
  · show Sel.word t3.mem lo (i - 2) = _
    rw [hm3, hrest3 _ (by omega) (by omega), hm2, hv2]
  · show Sel.word t3.mem lo (i - 2 + 1) = _; rw [hm3, hv3]
  · show Sel.word t3.mem lo q = _
    rw [hm3, hrest3 q hq h2, hm2, hrest2 q hq h1]
  · show (t3.regs.set 29 _).x r = _
    simp only [Regs.set_x, show ¬ r = 29 from h29, ite_false]
    rw [hx3 r h15, hx2 r h15]; simp only [t1, goto_regs, Regs.set_x]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h31)]

end Millipede.A64.CSel
