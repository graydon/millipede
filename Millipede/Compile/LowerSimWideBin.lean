module

public import Millipede.Compile.LowerSimWide
import Millipede.Compile.LowerSimWideBinArith
import Millipede.Core.Sem

/-!
# Simulation of wide 64-bit binary operations on 32-bit targets

Simulation proof for `binWideCode` (shifts, division, modulo, and top-level dispatch).
-/

namespace Millipede.Lower.Sim

open Millipede.Core

private theorem binWide_shl_lt32_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {rlo rhi : Nat} {alo ahi blo : Flat.Operand}
    {st : Flat.State 32} {s1 s2 : Flat.State 32} {a b : Nat} {v : Val}
    (hcode : seqs [.bin alloc.nextSlot .eq blo (.imm 0),
      .ite (.slot alloc.nextSlot) (seqs [.mov rlo alo, .mov rhi ahi])
        (seqs [.bin (alloc.nextSlot + 1) .ult blo (.imm 32),
          .ite (.slot (alloc.nextSlot + 1))
            (seqs [.bin (alloc.nextSlot + 2) .sub (.imm 32) blo,
              .bin (alloc.nextSlot + 4) .shr alo (.slot (alloc.nextSlot + 2)),
              .bin rhi .shl ahi blo, .bin rhi .bor (.slot rhi) (.slot (alloc.nextSlot + 4)),
              .bin rlo .shl alo blo])
            (seqs [.bin (alloc.nextSlot + 3) .sub blo (.imm 32),
              .bin rhi .shl alo (.slot (alloc.nextSlot + 3)), .mov rlo (.imm 0)])])] = code)
    (hnext : alloc.nextSlot ≤ after.nextSlot) (hwork : alloc.work ≤ after.work)
    (hw_eq : after.work = alloc.work) (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo)
    (ha : a < 2 ^ 64) (hb_pos : 0 < b) (hb32 : b < 32)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo_b : blo.eval st.frame = BitVec.ofNat 32 b)
    (hval : valNumber v = (a <<< b) % 2 ^ 64)
    (b_isZero : Reaches ctx (.bin alloc.nextSlot .eq blo (.imm 0)) st s1)
    (hs1 : s1 = { st with frame := st.frame.set alloc.nextSlot (Flat.BinOp.eq.eval (blo.eval st.frame) 0#32) })
    (his0 : s1.frame.slots alloc.nextSlot = 0#32)
    (b_lt32 : Reaches ctx (.bin (alloc.nextSlot + 1) .ult blo (.imm 32)) s1 s2)
    (hs2 : s2 = { s1 with frame := s1.frame.set (alloc.nextSlot + 1) (Flat.BinOp.ult.eval (blo.eval s1.frame) 32#32) })
    (hlt1 : s2.frame.slots (alloc.nextSlot + 1) = 1#32) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64
  have hop_eval := @binWide_hop_eval st
  let isZero := alloc.nextSlot; let lt32 := alloc.nextSlot + 1
  let inv := alloc.nextSlot + 2; let t := alloc.nextSlot + 4
  have halo2 : alo.eval s2.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s2 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k hk _ _ => by simp [hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega]), halo]
  have hblo2 : blo.eval s2.frame = BitVec.ofNat 32 b := by
    rw [hop_eval blo s2 bloBelow ⟨rloNot.2.2, rhiNot.2.2⟩ (fun k hk _ _ => by simp [hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega]), hblo_b]
  have b_inv := Reaches.bin (ctx := ctx) s2 inv .sub (.imm 32) blo
  let s3 := { s2 with frame := s2.frame.set inv (Flat.BinOp.sub.eval 32#32 (blo.eval s2.frame)) }
  have halo3 : alo.eval s3.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s3 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k hk _ _ => by simp [s3, hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega]), halo]
  have b_t := Reaches.bin (ctx := ctx) s3 t .shr alo (.slot inv)
  let s4 := { s3 with frame := s3.frame.set t (Flat.BinOp.shr.eval (alo.eval s3.frame) (s3.frame.slots inv)) }
  have hahi4 : ahi.eval s4.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s4 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk _ _ => by simp [s4, s3, hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega]), hahi]
  have hblo4 : blo.eval s4.frame = BitVec.ofNat 32 b := by
    rw [hop_eval blo s4 bloBelow ⟨rloNot.2.2, rhiNot.2.2⟩ (fun k hk _ _ => by simp [s4, s3, hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega]), hblo_b]
  have b_rhi1 := Reaches.bin (ctx := ctx) s4 rhi .shl ahi blo
  let s5 := { s4 with frame := s4.frame.set rhi (Flat.BinOp.shl.eval (ahi.eval s4.frame) (blo.eval s4.frame)) }
  have b_rhi2 := Reaches.bin (ctx := ctx) s5 rhi .bor (.slot rhi) (.slot t)
  let s6 := { s5 with frame := s5.frame.set rhi (Flat.BinOp.bor.eval (s5.frame.slots rhi) (s5.frame.slots t)) }
  have halo6 : alo.eval s6.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s6 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k hk _ h2 => by simp [s6, s5, s4, s3, hs2, hs1, Frame.set_slots, h2, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega]), halo]
  have hblo6 : blo.eval s6.frame = BitVec.ofNat 32 b := by
    rw [hop_eval blo s6 bloBelow ⟨rloNot.2.2, rhiNot.2.2⟩ (fun k hk _ h2 => by simp [s6, s5, s4, s3, hs2, hs1, Frame.set_slots, h2, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega]), hblo_b]
  have b_rlo := Reaches.bin (ctx := ctx) s6 rlo .shl alo blo
  let s7 := { s6 with frame := s6.frame.set rlo (Flat.BinOp.shl.eval (alo.eval s6.frame) (blo.eval s6.frame)) }
  have hreach : Reaches ctx code st s7 := by
    rw [← hcode]
    exact Reaches.seqs_cons (ss := [_]) b_isZero
      (Reaches.ite_false (by change s1.frame.slots isZero = 0; rw [his0]; rfl)
        (Reaches.seqs_cons (ss := [_]) b_lt32
          (Reaches.ite_true (by change s2.frame.slots lt32 ≠ 0; rw [hlt1]; decide)
            (Reaches.seqs_cons b_inv (Reaches.seqs_cons b_t (Reaches.seqs_cons b_rhi1
              (Reaches.seqs_cons (ss := [_]) b_rhi2 b_rlo)))))))
  refine ⟨s7, hnext, hwork, hreach,
    fun k hk h1 h2 => by simp [s7, s6, s5, s4, s3, hs2, hs1, Frame.set_slots, h1, h2, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega],
    by simp [s7, s6, s5, s4, s3, hs2, hs1], by simp [s7, s6, s5, s4, s3, hs2, hs1], by simp [s7, s6, s5, s4, s3, hs2, hs1],
    by rw [hw_eq]; simp [s7, s6, s5, s4, s3, hs2, hs1], ?_, ?_⟩
  · simp only [s7, Frame.set_slots, ↓reduceIte, halo6, hblo6, Flat.BinOp.eval, hval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
      Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)), Nat.mod_mod]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 32
    · have hk64 : k < 64 := by omega
      simp only [Nat.testBit_mod_two_pow, hk, hk64, decide_true, Bool.true_and,
        Nat.testBit_shiftLeft, decide_eq_true_eq]
      by_cases hkb : b ≤ k
      · simp only [hkb, decide_true, Bool.true_and, show k - b < 32 by omega]
      · simp only [hkb, decide_false, Bool.false_and]
    · simp only [Nat.testBit_mod_two_pow, hk, decide_false, Bool.false_and]
  · have hs4_t : s4.frame.slots t = BitVec.ofNat 32 ((a % 2 ^ 32) >>> (32 - b)) := by
      have hinv_val : s3.frame.slots inv = BitVec.ofNat 32 (32 - b) := by
        simp only [s3, Frame.set_slots, ↓reduceIte, hblo2, Flat.BinOp.eval]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
        rw [Nat.mod_eq_of_lt (by omega : 32 - b < 2 ^ 32)]; omega
      simp only [s4, Frame.set_slots, ↓reduceIte, halo3, hinv_val, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      have hsr_lt : (a % 2 ^ 32) >>> (32 - b) < 2 ^ 32 :=
        shiftRight_lt_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)) (32 - b)
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)),
        Nat.mod_eq_of_lt (by omega : 32 - b < 2 ^ 32)]
      rw [Nat.mod_eq_of_lt (by omega : 32 - b < 32), Nat.mod_eq_of_lt hsr_lt]
    have hs5_rhi : s5.frame.slots rhi = BitVec.ofNat 32 (((a / 2 ^ 32) <<< b) % 2 ^ 32) := by
      simp only [s5, Frame.set_slots, ↓reduceIte, hahi4, hblo4, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ ha)),
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt hb32,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
    have hs5_t : s5.frame.slots t = BitVec.ofNat 32 ((a % 2 ^ 32) >>> (32 - b)) := by
      simp only [s5, Frame.set_slots, if_neg (show t ≠ rhi by omega), hs4_t]
    have hs6_rhi : s6.frame.slots rhi = BitVec.ofNat 32 ((((a / 2 ^ 32) <<< b) % 2 ^ 32) ||| ((a % 2 ^ 32) >>> (32 - b))) := by
      simp only [s6, Frame.set_slots, ↓reduceIte, hs5_rhi, hs5_t, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      have hsr_lt : (a % 2 ^ 32) >>> (32 - b) < 2 ^ 32 :=
        shiftRight_lt_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)) (32 - b)
      have hlt_or' : (((a / 2 ^ 32) <<< b) % 2 ^ 32) ||| ((a % 2 ^ 32) >>> (32 - b)) < 2 ^ 32 :=
        Nat.or_lt_two_pow (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) hsr_lt
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)),
        Nat.mod_eq_of_lt hsr_lt, Nat.mod_eq_of_lt hlt_or']
    simp only [s7, Frame.set_slots, if_neg hrNe.symm, hs6_rhi, hval]
    apply BitVec.eq_of_toNat_eq
    have hlt_or : (((a / 2 ^ 32) <<< b) % 2 ^ 32) ||| ((a % 2 ^ 32) >>> (32 - b)) < 2 ^ 32 :=
      Nat.or_lt_two_pow (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))
        (shiftRight_lt_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)) (32 - b))
    have hlt_r : ((a <<< b) % 2 ^ 64) / 2 ^ 32 < 2 ^ 32 :=
      Nat.div_lt_of_lt_mul (h64 ▸ Nat.mod_lt _ (Nat.pow_pos (by decide)))
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_or, Nat.mod_eq_of_lt hlt_r]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 32
    · simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
        Nat.testBit_div_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        decide_eq_true_eq]
      by_cases hkb : b ≤ k
      · have hlt : ¬(32 - b + k < 32) := by omega
        have hle : k + 32 ≥ b := by omega
        have hlt64 : k + 32 < 64 := by omega
        simp only [hkb, decide_true, Bool.true_and, hlt, decide_false, Bool.false_and,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt a (by decide : 0 < 2 ^ 32))
            (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ 32 - b + k))),
          Bool.or_false, hle, hlt64, Nat.testBit_div_two_pow, Nat.add_comm 32 k]
        rw [show k - b + 32 = k + 32 - b by omega]
      · have hlt : 32 - b + k < 32 := by omega
        have hle : k + 32 ≥ b := by omega
        have hlt64 : k + 32 < 64 := by omega
        simp only [hkb, decide_false, Bool.false_and, Bool.false_or, hlt, decide_true, Bool.true_and,
          hle, hlt64, Nat.add_comm 32 k]
        rw [show 32 - b + k = k + 32 - b by omega]
    · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_or hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_r hpow)]

private theorem binWide_shl_ge32_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {rlo rhi : Nat} {alo ahi blo : Flat.Operand}
    {st s1 s2 : Flat.State 32} {a b : Nat} {v : Val}
    (hcode : seqs [.bin alloc.nextSlot .eq blo (.imm 0),
      .ite (.slot alloc.nextSlot) (seqs [.mov rlo alo, .mov rhi ahi])
        (seqs [.bin (alloc.nextSlot + 1) .ult blo (.imm 32),
          .ite (.slot (alloc.nextSlot + 1))
            (seqs [.bin (alloc.nextSlot + 2) .sub (.imm 32) blo,
              .bin (alloc.nextSlot + 4) .shr alo (.slot (alloc.nextSlot + 2)),
              .bin rhi .shl ahi blo, .bin rhi .bor (.slot rhi) (.slot (alloc.nextSlot + 4)),
              .bin rlo .shl alo blo])
            (seqs [.bin (alloc.nextSlot + 3) .sub blo (.imm 32),
              .bin rhi .shl alo (.slot (alloc.nextSlot + 3)), .mov rlo (.imm 0)])])] = code)
    (hnext : alloc.nextSlot ≤ after.nextSlot) (hwork : alloc.work ≤ after.work)
    (hw_eq : after.work = alloc.work) (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo)
    (hb_ge32 : 32 ≤ b) (hb_lt64 : b < 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hblo_b : blo.eval st.frame = BitVec.ofNat 32 b)
    (hval : valNumber v = (a <<< b) % 2 ^ 64)
    (b_isZero : Reaches ctx (.bin alloc.nextSlot .eq blo (.imm 0)) st s1)
    (hs1 : s1 = { st with frame := st.frame.set alloc.nextSlot (Flat.BinOp.eq.eval (blo.eval st.frame) 0#32) })
    (his0 : s1.frame.slots alloc.nextSlot = 0#32)
    (b_lt32 : Reaches ctx (.bin (alloc.nextSlot + 1) .ult blo (.imm 32)) s1 s2)
    (hs2 : s2 = { s1 with frame := s1.frame.set (alloc.nextSlot + 1) (Flat.BinOp.ult.eval (blo.eval s1.frame) 32#32) })
    (hlt0 : s2.frame.slots (alloc.nextSlot + 1) = 0#32) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64
  have hop_eval := @binWide_hop_eval st
  let isZero := alloc.nextSlot; let lt32 := alloc.nextSlot + 1
  let sub32 := alloc.nextSlot + 3
  have hblo2 : blo.eval s2.frame = BitVec.ofNat 32 b := by
    rw [hop_eval blo s2 bloBelow ⟨rloNot.2.2, rhiNot.2.2⟩ (fun k hk _ _ => by simp [hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega]), hblo_b]
  have b_sub := Reaches.bin (ctx := ctx) s2 sub32 .sub blo (.imm 32)
  let s3 := { s2 with frame := s2.frame.set sub32 (Flat.BinOp.sub.eval (blo.eval s2.frame) 32#32) }
  have halo3 : alo.eval s3.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s3 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k hk _ _ => by simp [s3, hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ sub32 by omega]), halo]
  have b_rhi := Reaches.bin (ctx := ctx) s3 rhi .shl alo (.slot sub32)
  let s4 := { s3 with frame := s3.frame.set rhi (Flat.BinOp.shl.eval (alo.eval s3.frame) (s3.frame.slots sub32)) }
  have b_rlo := Reaches.mov (ctx := ctx) s4 rlo (.imm 0)
  let s5 := { s4 with frame := s4.frame.set rlo 0#32 }
  have hreach : Reaches ctx code st s5 := by
    rw [← hcode]
    exact Reaches.seqs_cons (ss := [_]) b_isZero
      (Reaches.ite_false (by change s1.frame.slots isZero = 0; rw [his0]; rfl)
        (Reaches.seqs_cons (ss := [_]) b_lt32
          (Reaches.ite_false (by change s2.frame.slots lt32 = 0; rw [hlt0]; rfl)
            (Reaches.seqs_cons b_sub (Reaches.seqs_cons (ss := [_]) b_rhi b_rlo)))))
  refine ⟨s5, hnext, hwork, hreach,
    fun k hk h1 h2 => by simp [s5, s4, s3, hs2, hs1, Frame.set_slots, h1, h2, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ sub32 by omega],
    by simp [s5, s4, s3, hs2, hs1], by simp [s5, s4, s3, hs2, hs1], by simp [s5, s4, s3, hs2, hs1],
    by rw [hw_eq]; simp [s5, s4, s3, hs2, hs1], ?_, ?_⟩
  · simp only [s5, Frame.set_slots, ↓reduceIte, hval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_mod]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 32
    · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_shiftLeft,
        decide_eq_true_eq, Nat.zero_testBit, show ¬(b ≤ k) by omega, decide_false, Bool.false_and,
        Bool.and_false]
    · simp only [Nat.testBit_mod_two_pow, hk, decide_false, Bool.false_and, Nat.zero_testBit,
        Bool.and_false]
  · have hs4_rhi : s4.frame.slots rhi = BitVec.ofNat 32 (((a % 2 ^ 32) <<< (b - 32)) % 2 ^ 32) := by
      have hsub_val : s3.frame.slots sub32 = BitVec.ofNat 32 (b - 32) := by
        simp only [s3, Frame.set_slots, ↓reduceIte, hblo2, Flat.BinOp.eval]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
        rw [Nat.mod_eq_of_lt (by omega : b - 32 < 2 ^ 32)]; omega
      simp only [s4, Frame.set_slots, ↓reduceIte, halo3, hsub_val, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)),
        Nat.mod_eq_of_lt (by omega : b - 32 < 2 ^ 32),
        Nat.mod_eq_of_lt (show b - 32 < 32 by omega),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
    simp only [s5, Frame.set_slots, if_neg hrNe.symm, hs4_rhi, hval]
    apply BitVec.eq_of_toNat_eq
    have hlt_l : ((a % 2 ^ 32) <<< (b - 32)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hlt_r : ((a <<< b) % 2 ^ 64) / 2 ^ 32 < 2 ^ 32 :=
      Nat.div_lt_of_lt_mul (h64 ▸ Nat.mod_lt _ (Nat.pow_pos (by decide)))
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_l, Nat.mod_eq_of_lt hlt_r]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 32
    · have hlt64 : k + 32 < 64 := by omega
      simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
        Nat.testBit_div_two_pow, Nat.testBit_shiftLeft, decide_eq_true_eq, Nat.add_comm 32 k]
      by_cases hkb : b - 32 ≤ k
      · have hle : k + 32 ≥ b := by omega
        have hlt : k + 32 - b < 32 := by omega
        simp only [hkb, decide_true, Bool.true_and, hle, hlt64, Nat.testBit_mod_two_pow, hlt,
          show k - (b - 32) = k + 32 - b by omega]
      · have hnot : ¬(b ≤ k + 32) := by omega
        simp only [hkb, decide_false, Bool.false_and, hnot, hlt64, Bool.and_false]
    · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_l hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_r hpow)]

private theorem binWide_shl_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode .shl ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 .shl ty a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have hop_eval := @binWide_hop_eval st
  have hb_lt64 : b < 64 := by
    by_cases hb64 : b < 64
    · exact hb64
    · rcases hty with rfl | rfl <;>
        simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.shiftBits, Scalar.hasWrap, hb64, Scalar.result] at happly
  have hval : valNumber v = (a <<< b) % 2 ^ 64 := by
    rcases hty with rfl | rfl <;>
      simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
        Scalar.hasWrap, Scalar.shiftBits, Scalar.size, Scalar.result] at happly
    · rcases happly with ⟨_, h⟩; subst h; rfl
    · rcases happly with ⟨_, h⟩; subst h; rfl
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj lowered)
  let isZero := alloc.nextSlot
  let lt32 := alloc.nextSlot + 1
  let inv := alloc.nextSlot + 2
  let sub32 := alloc.nextSlot + 3
  let t := alloc.nextSlot + 4
  have hnext : alloc.nextSlot ≤ after.nextSlot := by
    rw [← hafter]; dsimp [binWideCode, freshSlot]; omega
  have hwork : alloc.work ≤ after.work := by
    rw [← hafter]; dsimp [binWideCode, freshSlot]; omega
  have hw_eq : after.work = alloc.work := by
    rw [← hafter]
  have hblo_b : blo.eval st.frame = BitVec.ofNat 32 b := by
    rw [hblo, Nat.mod_eq_of_lt (by omega)]
  have b_isZero := Reaches.bin (ctx := ctx) st isZero .eq blo (.imm 0)
  let s1 := { st with frame := st.frame.set isZero (Flat.BinOp.eq.eval (blo.eval st.frame) 0#32) }
  have hb_eq0 : s1.frame.slots isZero = if b = 0 then 1#32 else 0#32 := by
    simp only [s1, Frame.set_slots, ↓reduceIte, hblo_b, Flat.BinOp.eval]
    by_cases hb0 : b = 0
    · subst hb0; simp only [↓reduceIte]; rfl
    · have hne_bv : BitVec.ofNat 32 b ≠ 0#32 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)] at this; exact hb0 this
      simp [hb0, hne_bv]
  by_cases hb0 : b = 0
  · subst hb0
    have his1 : s1.frame.slots isZero = 1#32 := by simp [hb_eq0]
    have b_rlo := Reaches.mov (ctx := ctx) s1 rlo alo
    let s2 := { s1 with frame := s1.frame.set rlo (alo.eval s1.frame) }
    have b_rhi := Reaches.mov (ctx := ctx) s2 rhi ahi
    let s3 := { s2 with frame := s2.frame.set rhi (ahi.eval s2.frame) }
    have hreach : Reaches ctx code st s3 := by
      rw [← hcode]
      exact Reaches.seqs_cons (ss := [_]) b_isZero
        (Reaches.ite_true (by change s1.frame.slots isZero ≠ 0; rw [his1]; decide)
          (Reaches.seqs_cons (ss := [_]) b_rlo b_rhi))
    have halo1 : alo.eval s1.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
      rw [hop_eval alo s1 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k _ _ _ => by simp [s1, Frame.set_slots, show k ≠ isZero by omega]), halo]
    have hahi2 : ahi.eval s2.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
      rw [hop_eval ahi s2 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ h1 _ => by simp [s2, s1, Frame.set_slots, h1, show k ≠ isZero by omega]), hahi]
    refine ⟨s3, hnext, hwork, hreach,
      fun k _ h1 h2 => by simp [s3, s2, s1, Frame.set_slots, h1, h2, show k ≠ isZero by omega],
      rfl, rfl, rfl, by rw [hw_eq]; simp [s3, s2, s1], ?_, ?_⟩
    · rw [hval, Nat.shiftLeft_zero, Nat.mod_eq_of_lt ha]
      simp [s3, s2, Frame.set_slots, hrNe, hrNe.symm, halo1]
    · rw [hval, Nat.shiftLeft_zero, Nat.mod_eq_of_lt ha]
      simp [s3, Frame.set_slots, hahi2]
  · have his0 : s1.frame.slots isZero = 0#32 := by simp [hb_eq0, hb0]
    have hblo1 : blo.eval s1.frame = BitVec.ofNat 32 b := by
      rw [hop_eval blo s1 bloBelow ⟨rloNot.2.2.1, rhiNot.2.2.1⟩ (fun k _ _ _ => by simp [s1, Frame.set_slots, show k ≠ isZero by omega]), hblo_b]
    have b_lt32 := Reaches.bin (ctx := ctx) s1 lt32 .ult blo (.imm 32)
    let s2 := { s1 with frame := s1.frame.set lt32 (Flat.BinOp.ult.eval (blo.eval s1.frame) 32#32) }
    have hlt32_val : s2.frame.slots lt32 = if b < 32 then 1#32 else 0#32 := by
      simp only [s2, Frame.set_slots, ↓reduceIte, hblo1, Flat.BinOp.eval, BitVec.ult,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), show (32#32).toNat = 32 by decide]
      split <;> rfl
    by_cases hb32 : b < 32
    · have hlt1 : s2.frame.slots lt32 = 1#32 := by simp [hlt32_val, hb32]
      exact binWide_shl_lt32_reaches hcode hnext hwork hw_eq hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow
        ⟨rloNot.1, rloNot.2.1, rloNot.2.2.1⟩ ⟨rhiNot.1, rhiNot.2.1, rhiNot.2.2.1⟩ ha (by omega) hb32
        halo hahi hblo_b hval b_isZero rfl his0 b_lt32 rfl hlt1
    · have hlt0 : s2.frame.slots lt32 = 0#32 := by simp [hlt32_val, hb32]
      exact binWide_shl_ge32_reaches hcode hnext hwork hw_eq hrlo_lt hrhi_lt hrNe aloBelow bloBelow
        ⟨rloNot.1, rloNot.2.1, rloNot.2.2.1⟩ ⟨rhiNot.1, rhiNot.2.1, rhiNot.2.2.1⟩
        (by omega) hb_lt64 halo hblo_b hval b_isZero rfl his0 b_lt32 rfl hlt0
private theorem binWide_shr_lt32_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {ty : Scalar} {rlo rhi : Nat} {alo ahi blo : Flat.Operand}
    {st s1 s2 : Flat.State 32} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (hcode : seqs [.bin alloc.nextSlot .eq blo (.imm 0),
      .ite (.slot alloc.nextSlot) (seqs [.mov rlo alo, .mov rhi ahi])
        (seqs [.bin (alloc.nextSlot + 1) .ult blo (.imm 32),
          .ite (.slot (alloc.nextSlot + 1))
            (seqs [.bin (alloc.nextSlot + 2) .sub (.imm 32) blo,
              .bin (alloc.nextSlot + 4) .shl ahi (.slot (alloc.nextSlot + 2)),
              .bin rlo .shr alo blo, .bin rlo .bor (.slot rlo) (.slot (alloc.nextSlot + 4)),
              .bin rhi (if ty.signed then .sar else .shr) ahi blo])
            (seqs [.bin (alloc.nextSlot + 3) .sub blo (.imm 32),
              .bin rlo (if ty.signed then .sar else .shr) ahi (.slot (alloc.nextSlot + 3)),
              if ty.signed then .bin rhi .sar ahi (.imm 31) else .mov rhi (.imm 0)])])] = code)
    (hnext : alloc.nextSlot ≤ after.nextSlot) (hwork : alloc.work ≤ after.work)
    (hw_eq : after.work = alloc.work) (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo)
    (ha : a < 2 ^ 64) (hb_pos : 0 < b) (hb32 : b < 32)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo_b : blo.eval st.frame = BitVec.ofNat 32 b)
    (hval_u : ty = .u64 → valNumber v = a >>> b)
    (hval_i : ty = .i64 → valNumber v = (BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat)
    (b_isZero : Reaches ctx (.bin alloc.nextSlot .eq blo (.imm 0)) st s1)
    (hs1 : s1 = { st with frame := st.frame.set alloc.nextSlot (Flat.BinOp.eq.eval (blo.eval st.frame) 0#32) })
    (his0 : s1.frame.slots alloc.nextSlot = 0#32)
    (b_lt32 : Reaches ctx (.bin (alloc.nextSlot + 1) .ult blo (.imm 32)) s1 s2)
    (hs2 : s2 = { s1 with frame := s1.frame.set (alloc.nextSlot + 1) (Flat.BinOp.ult.eval (blo.eval s1.frame) 32#32) })
    (hlt1 : s2.frame.slots (alloc.nextSlot + 1) = 1#32) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have hop_eval := @binWide_hop_eval st
  let isZero := alloc.nextSlot; let lt32 := alloc.nextSlot + 1
  let inv := alloc.nextSlot + 2; let t := alloc.nextSlot + 4
  let hiOp : Flat.BinOp := if ty.signed then .sar else .shr
  have hahi2 : ahi.eval s2.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s2 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk _ _ => by simp [hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega]), hahi]
  have hblo2 : blo.eval s2.frame = BitVec.ofNat 32 b := by
    rw [hop_eval blo s2 bloBelow ⟨rloNot.2.2, rhiNot.2.2⟩ (fun k hk _ _ => by simp [hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega]), hblo_b]
  have b_inv := Reaches.bin (ctx := ctx) s2 inv .sub (.imm 32) blo
  let s3 := { s2 with frame := s2.frame.set inv (Flat.BinOp.sub.eval 32#32 (blo.eval s2.frame)) }
  have hahi3 : ahi.eval s3.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s3 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk _ _ => by simp [s3, hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega]), hahi]
  have b_t := Reaches.bin (ctx := ctx) s3 t .shl ahi (.slot inv)
  let s4 := { s3 with frame := s3.frame.set t (Flat.BinOp.shl.eval (ahi.eval s3.frame) (s3.frame.slots inv)) }
  have halo4 : alo.eval s4.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s4 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k hk _ _ => by simp [s4, s3, hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega]), halo]
  have hblo4 : blo.eval s4.frame = BitVec.ofNat 32 b := by
    rw [hop_eval blo s4 bloBelow ⟨rloNot.2.2, rhiNot.2.2⟩ (fun k hk _ _ => by simp [s4, s3, hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega]), hblo_b]
  have b_rlo1 := Reaches.bin (ctx := ctx) s4 rlo .shr alo blo
  let s5 := { s4 with frame := s4.frame.set rlo (Flat.BinOp.shr.eval (alo.eval s4.frame) (blo.eval s4.frame)) }
  have b_rlo2 := Reaches.bin (ctx := ctx) s5 rlo .bor (.slot rlo) (.slot t)
  let s6 := { s5 with frame := s5.frame.set rlo (Flat.BinOp.bor.eval (s5.frame.slots rlo) (s5.frame.slots t)) }
  have hahi6 : ahi.eval s6.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s6 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk h1 _ => by simp [s6, s5, s4, s3, hs2, hs1, Frame.set_slots, h1, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega]), hahi]
  have hblo6 : blo.eval s6.frame = BitVec.ofNat 32 b := by
    rw [hop_eval blo s6 bloBelow ⟨rloNot.2.2, rhiNot.2.2⟩ (fun k hk h1 _ => by simp [s6, s5, s4, s3, hs2, hs1, Frame.set_slots, h1, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega]), hblo_b]
  have b_rhi := Reaches.bin (ctx := ctx) s6 rhi hiOp ahi blo
  let s7 := { s6 with frame := s6.frame.set rhi (hiOp.eval (ahi.eval s6.frame) (blo.eval s6.frame)) }
  have hreach : Reaches ctx code st s7 := by
    rw [← hcode]
    exact Reaches.seqs_cons (ss := [_]) b_isZero
      (Reaches.ite_false (by change s1.frame.slots isZero = 0; rw [his0]; rfl)
        (Reaches.seqs_cons (ss := [_]) b_lt32
          (Reaches.ite_true (by change s2.frame.slots lt32 ≠ 0; rw [hlt1]; decide)
            (Reaches.seqs_cons b_inv (Reaches.seqs_cons b_t (Reaches.seqs_cons b_rlo1
              (Reaches.seqs_cons (ss := [_]) b_rlo2 b_rhi)))))))
  refine ⟨s7, hnext, hwork, hreach,
    fun k hk h1 h2 => by simp [s7, s6, s5, s4, s3, hs2, hs1, Frame.set_slots, h1, h2, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ inv by omega, show k ≠ t by omega],
    by simp [s7, s6, s5, s4, s3, hs2, hs1], by simp [s7, s6, s5, s4, s3, hs2, hs1], by simp [s7, s6, s5, s4, s3, hs2, hs1],
    by rw [hw_eq]; simp [s7, s6, s5, s4, s3, hs2, hs1], ?_, ?_⟩
  · have hs4_t : s4.frame.slots t = BitVec.ofNat 32 (((a / 2 ^ 32) <<< (32 - b)) % 2 ^ 32) := by
      have hinv_val : s3.frame.slots inv = BitVec.ofNat 32 (32 - b) := by
        simp only [s3, Frame.set_slots, ↓reduceIte, hblo2, Flat.BinOp.eval]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
        rw [Nat.mod_eq_of_lt (by omega : 32 - b < 2 ^ 32)]; omega
      simp only [s4, Frame.set_slots, ↓reduceIte, hahi3, hinv_val, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ ha)),
        Nat.mod_eq_of_lt (by omega : 32 - b < 2 ^ 32),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
      rw [Nat.mod_eq_of_lt (by omega : 32 - b < 32)]
    have hs5_rlo : s5.frame.slots rlo = BitVec.ofNat 32 ((a % 2 ^ 32) >>> b) := by
      simp only [s5, Frame.set_slots, ↓reduceIte, halo4, hblo4, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      have hsr_lt : (a % 2 ^ 32) >>> b < 2 ^ 32 :=
        shiftRight_lt_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)) b
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)),
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt hb32,
        Nat.mod_eq_of_lt hsr_lt]
    have hs5_t : s5.frame.slots t = BitVec.ofNat 32 (((a / 2 ^ 32) <<< (32 - b)) % 2 ^ 32) := by
      simp only [s5, Frame.set_slots, if_neg (show t ≠ rlo by omega), hs4_t]
    have hs6_rlo : s6.frame.slots rlo = BitVec.ofNat 32 (((a % 2 ^ 32) >>> b) ||| (((a / 2 ^ 32) <<< (32 - b)) % 2 ^ 32)) := by
      simp only [s6, Frame.set_slots, ↓reduceIte, hs5_rlo, hs5_t, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      have hsr_lt : (a % 2 ^ 32) >>> b < 2 ^ 32 :=
        shiftRight_lt_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)) b
      have hlt_or' : ((a % 2 ^ 32) >>> b) ||| (((a / 2 ^ 32) <<< (32 - b)) % 2 ^ 32) < 2 ^ 32 :=
        Nat.or_lt_two_pow hsr_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsr_lt,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)),
        Nat.mod_eq_of_lt hlt_or']
    simp only [s7, Frame.set_slots, if_neg hrNe, hs6_rlo]
    apply BitVec.eq_of_toNat_eq
    have hlt_or : ((a % 2 ^ 32) >>> b) ||| (((a / 2 ^ 32) <<< (32 - b)) % 2 ^ 32) < 2 ^ 32 :=
      Nat.or_lt_two_pow (shiftRight_lt_of_lt (Nat.mod_lt a (by decide : 0 < 2 ^ 32)) b)
        (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))
    have hlt_r : valNumber v % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_or, Nat.mod_eq_of_lt hlt_r]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 32
    · simp only [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
        decide_eq_true_eq]
      have hkb_lt : k + b < 64 := by omega
      have hval_tb : (valNumber v).testBit k = a.testBit (k + b) := by
        rcases hty with rfl | rfl
        · simp [hval_u rfl, Nat.testBit_shiftRight, Nat.add_comm b k]
        · rw [hval_i rfl]; change (BitVec.sshiftRight (BitVec.ofNat 64 a) b).getLsbD k = _
          have hkb_lt' : b + k < 64 := by omega
          have hnot_le64 : ¬(64 ≤ k) := by omega
          rw [BitVec.getLsbD_sshiftRight, if_pos hkb_lt', BitVec.getLsbD_ofNat]
          simp [hkb_lt, hkb_lt', hnot_le64, Nat.add_comm b k]
      rw [hval_tb]
      by_cases h1 : k + b < 32
      · have h2 : ¬(32 - b ≤ k) := by omega
        have h1' : b + k < 32 := by omega
        simp only [decide_eq_true h1', Bool.true_and, decide_eq_false h2, Bool.false_and, Bool.or_false]
        exact congrArg a.testBit (Nat.add_comm b k)
      · have h2 : 32 - b ≤ k := by omega
        have h1' : ¬(b + k < 32) := by omega
        have hlt_pow : (a % 2 ^ 32).testBit (k + b) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
            (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ k + b)))
        have hlt_32 : k - (32 - b) < 32 := by omega
        simp only [decide_eq_false h1', Bool.false_and, Bool.false_or, decide_eq_true h2, Bool.true_and,
          hlt_pow, hlt_32, Nat.testBit_div_two_pow]
        rw [show k - (32 - b) + 32 = k + b by omega]
    · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_or hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_r hpow)]
  · simp only [s7, Frame.set_slots, ↓reduceIte, hahi6, hblo6]
    apply BitVec.eq_of_toNat_eq
    rcases hty with rfl | rfl
    · have hhiOp : hiOp = .shr := rfl
      rw [hhiOp]
      have ha2 : a / 2 ^ 32 < 2 ^ 32 := by rw [h32]; exact Nat.div_lt_of_lt_mul (h64 ▸ ha)
      simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha2, hval_u rfl]
      rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt hb32]
      have hlt_v : (a >>> b) / 2 ^ 32 < 2 ^ 32 :=
        by rw [h32]; exact Nat.div_lt_of_lt_mul (h64 ▸ shiftRight_lt_of_lt ha b)
      rw [Nat.mod_eq_of_lt hlt_v]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_div_two_pow,
        show 32 + (b + k) = b + (k + 32) by omega]
      exact congrArg a.testBit (by omega)
    · have hhiOp : hiOp = .sar := rfl
      rw [hhiOp]
      simp only [Flat.BinOp.eval, BitVec.toNat_ofNat, hval_i rfl]
      rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt hb32]
      have hlt_v : (BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat / 2 ^ 32 < 2 ^ 32 :=
        Nat.div_lt_of_lt_mul (h64 ▸ BitVec.isLt _)
      rw [Nat.mod_eq_of_lt hlt_v]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · change (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) b).getLsbD k =
          ((BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat / 2 ^ 32).testBit k
        rw [BitVec.getLsbD_sshiftRight, Nat.testBit_div_two_pow, Nat.add_comm k 32]
        change _ = (BitVec.sshiftRight (BitVec.ofNat 64 a) b).getLsbD (32 + k)
        rw [BitVec.getLsbD_sshiftRight]
        have hmsb : (BitVec.ofNat 32 (a / 2 ^ 32)).msb = (BitVec.ofNat 64 a).msb := by
          simp only [BitVec.msb, BitVec.getMsbD, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow]
          rw [show 32 - 1 - 0 = 31 by decide, show 64 - 1 - 0 = 63 by decide,
            show 32 + 31 = 63 by decide]
          rfl
        have hnot_le : ¬(32 ≤ k) := by omega
        have hnot_le64 : ¬(64 ≤ 32 + k) := by omega
        by_cases hkb : b + k < 32
        · have h1 : b + (32 + k) < 64 := by omega
          simp only [hkb, ↓reduceIte, h1, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and,
            Nat.testBit_div_two_pow, show 32 + k < 64 by omega, hnot_le, hnot_le64,
            decide_false, Bool.not_false, Bool.true_and]
          rw [show b + k + 32 = b + (32 + k) by omega]
        · have h1 : ¬(b + (32 + k) < 64) := by omega
          simp only [hkb, ↓reduceIte, h1, hmsb, hnot_le, hnot_le64, decide_false, Bool.not_false,
            Bool.true_and]
      · have hlt_a : (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) b).toNat < 2 ^ 32 := BitVec.isLt _
        have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_a hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_v hpow)]

private theorem binWide_shr_ge32_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {ty : Scalar} {rlo rhi : Nat} {alo ahi blo : Flat.Operand}
    {st s1 s2 : Flat.State 32} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (hcode : seqs [.bin alloc.nextSlot .eq blo (.imm 0),
      .ite (.slot alloc.nextSlot) (seqs [.mov rlo alo, .mov rhi ahi])
        (seqs [.bin (alloc.nextSlot + 1) .ult blo (.imm 32),
          .ite (.slot (alloc.nextSlot + 1))
            (seqs [.bin (alloc.nextSlot + 2) .sub (.imm 32) blo,
              .bin (alloc.nextSlot + 4) .shl ahi (.slot (alloc.nextSlot + 2)),
              .bin rlo .shr alo blo, .bin rlo .bor (.slot rlo) (.slot (alloc.nextSlot + 4)),
              .bin rhi (if ty.signed then .sar else .shr) ahi blo])
            (seqs [.bin (alloc.nextSlot + 3) .sub blo (.imm 32),
              .bin rlo (if ty.signed then .sar else .shr) ahi (.slot (alloc.nextSlot + 3)),
              if ty.signed then .bin rhi .sar ahi (.imm 31) else .mov rhi (.imm 0)])])] = code)
    (hnext : alloc.nextSlot ≤ after.nextSlot) (hwork : alloc.work ≤ after.work)
    (hw_eq : after.work = alloc.work) (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo)
    (ha : a < 2 ^ 64) (hb_ge32 : 32 ≤ b) (hb_lt64 : b < 64)
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo_b : blo.eval st.frame = BitVec.ofNat 32 b)
    (hval_u : ty = .u64 → valNumber v = a >>> b)
    (hval_i : ty = .i64 → valNumber v = (BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat)
    (b_isZero : Reaches ctx (.bin alloc.nextSlot .eq blo (.imm 0)) st s1)
    (hs1 : s1 = { st with frame := st.frame.set alloc.nextSlot (Flat.BinOp.eq.eval (blo.eval st.frame) 0#32) })
    (his0 : s1.frame.slots alloc.nextSlot = 0#32)
    (b_lt32 : Reaches ctx (.bin (alloc.nextSlot + 1) .ult blo (.imm 32)) s1 s2)
    (hs2 : s2 = { s1 with frame := s1.frame.set (alloc.nextSlot + 1) (Flat.BinOp.ult.eval (blo.eval s1.frame) 32#32) })
    (hlt0 : s2.frame.slots (alloc.nextSlot + 1) = 0#32) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64
  have hop_eval := @binWide_hop_eval st
  let isZero := alloc.nextSlot; let lt32 := alloc.nextSlot + 1; let sub32 := alloc.nextSlot + 3
  let hiOp : Flat.BinOp := if ty.signed then .sar else .shr
  have hblo2 : blo.eval s2.frame = BitVec.ofNat 32 b := by
    rw [hop_eval blo s2 bloBelow ⟨rloNot.2.2, rhiNot.2.2⟩ (fun k hk _ _ => by simp [hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega]), hblo_b]
  have b_sub := Reaches.bin (ctx := ctx) s2 sub32 .sub blo (.imm 32)
  let s3 := { s2 with frame := s2.frame.set sub32 (Flat.BinOp.sub.eval (blo.eval s2.frame) 32#32) }
  have hahi3 : ahi.eval s3.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s3 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk _ _ => by simp [s3, hs2, hs1, Frame.set_slots, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ sub32 by omega]), hahi]
  have b_rlo := Reaches.bin (ctx := ctx) s3 rlo hiOp ahi (.slot sub32)
  let s4 := { s3 with frame := s3.frame.set rlo (hiOp.eval (ahi.eval s3.frame) (s3.frame.slots sub32)) }
  have hahi4 : ahi.eval s4.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s4 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk h1 _ => by simp [s4, s3, hs2, hs1, Frame.set_slots, h1, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ sub32 by omega]), hahi]
  rcases hty with rfl | rfl
  · have b_rhi := Reaches.mov (ctx := ctx) s4 rhi (.imm 0)
    let s5 := { s4 with frame := s4.frame.set rhi 0#32 }
    have hreach : Reaches ctx code st s5 := by
      rw [← hcode]
      exact Reaches.seqs_cons (ss := [_]) b_isZero
        (Reaches.ite_false (by change s1.frame.slots isZero = 0; rw [his0]; rfl)
          (Reaches.seqs_cons (ss := [_]) b_lt32
            (Reaches.ite_false (by change s2.frame.slots lt32 = 0; rw [hlt0]; rfl)
              (Reaches.seqs_cons b_sub (Reaches.seqs_cons (ss := [_]) b_rlo b_rhi)))))
    refine ⟨s5, hnext, hwork, hreach,
      fun k hk h1 h2 => by simp [s5, s4, s3, hs2, hs1, Frame.set_slots, h1, h2, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ sub32 by omega],
      by simp [s5, s4, s3, hs2, hs1], by simp [s5, s4, s3, hs2, hs1], by simp [s5, s4, s3, hs2, hs1],
      by rw [hw_eq]; simp [s5, s4, s3, hs2, hs1], ?_, ?_⟩
    · have hs4_rlo : s4.frame.slots rlo = BitVec.ofNat 32 ((a / 2 ^ 32) >>> (b - 32)) := by
        have hsub_val : s3.frame.slots sub32 = BitVec.ofNat 32 (b - 32) := by
          simp only [s3, Frame.set_slots, ↓reduceIte, hblo2, Flat.BinOp.eval]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
          rw [Nat.mod_eq_of_lt (by omega : b - 32 < 2 ^ 32)]; omega
        have hhiOp : hiOp = .shr := rfl
        simp only [s4, Frame.set_slots, ↓reduceIte, hhiOp, hahi3, hsub_val, Flat.BinOp.eval]
        apply BitVec.eq_of_toNat_eq
        have hsr_lt : (a / 2 ^ 32) >>> (b - 32) < 2 ^ 32 :=
          shiftRight_lt_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ ha)) (b - 32)
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ ha)),
          Nat.mod_eq_of_lt (by omega : b - 32 < 2 ^ 32)]
        rw [Nat.mod_eq_of_lt (by omega : b - 32 < 32), Nat.mod_eq_of_lt hsr_lt]
      simp only [s5, Frame.set_slots, if_neg hrNe, hs4_rlo, hval_u rfl]
      apply BitVec.eq_of_toNat_eq
      have hsr_lt : (a / 2 ^ 32) >>> (b - 32) < 2 ^ 32 :=
        shiftRight_lt_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ ha)) (b - 32)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsr_lt,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
          Nat.testBit_shiftRight, Nat.testBit_div_two_pow]
        rw [show b - 32 + k + 32 = k + b by omega, Nat.add_comm b k]
      · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsr_lt hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hpow)]
    · simp only [s5, Frame.set_slots, ↓reduceIte, hval_u rfl]
      apply BitVec.eq_of_toNat_eq
      have hdiv_lt : a >>> b / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le ha (by
          have : 2 ^ 64 ≤ 2 ^ b * 2 ^ 32 := by
            rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          exact this)))
      simp only [show (0#32 : BitVec 32).toNat = 0 by decide, BitVec.toNat_ofNat, Nat.zero_mod, hdiv_lt]
  · have b_rhi := Reaches.bin (ctx := ctx) s4 rhi .sar ahi (.imm 31)
    let s5 := { s4 with frame := s4.frame.set rhi (Flat.BinOp.sar.eval (ahi.eval s4.frame) 31#32) }
    have hreach : Reaches ctx code st s5 := by
      rw [← hcode]
      exact Reaches.seqs_cons (ss := [_]) b_isZero
        (Reaches.ite_false (by change s1.frame.slots isZero = 0; rw [his0]; rfl)
          (Reaches.seqs_cons (ss := [_]) b_lt32
            (Reaches.ite_false (by change s2.frame.slots lt32 = 0; rw [hlt0]; rfl)
              (Reaches.seqs_cons b_sub (Reaches.seqs_cons (ss := [_]) b_rlo b_rhi)))))
    have hmsb : (BitVec.ofNat 32 (a / 2 ^ 32)).msb = (BitVec.ofNat 64 a).msb := by
      simp only [BitVec.msb, BitVec.getMsbD, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow]
      rw [show 32 - 1 - 0 = 31 by decide, show 64 - 1 - 0 = 63 by decide,
        show 32 + 31 = 63 by decide]
      rfl
    have hs4_rlo : s4.frame.slots rlo =
        BitVec.ofNat 32 (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) (b - 32)).toNat := by
      have hsub_val : s3.frame.slots sub32 = BitVec.ofNat 32 (b - 32) := by
        simp only [s3, Frame.set_slots, ↓reduceIte, hblo2, Flat.BinOp.eval]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
        rw [Nat.mod_eq_of_lt (by omega : b - 32 < 2 ^ 32)]; omega
      simp only [s4, Frame.set_slots, ↓reduceIte, hiOp, Scalar.signed, hahi3, hsub_val,
        Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : b - 32 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : b - 32 < 32), Nat.mod_eq_of_lt (BitVec.isLt _)]
    refine ⟨s5, hnext, hwork, hreach,
      fun k hk h1 h2 => by simp [s5, s4, s3, hs2, hs1, Frame.set_slots, h1, h2, show k ≠ alloc.nextSlot by omega, show k ≠ alloc.nextSlot + 1 by omega, show k ≠ sub32 by omega],
      by simp [s5, s4, s3, hs2, hs1], by simp [s5, s4, s3, hs2, hs1], by simp [s5, s4, s3, hs2, hs1],
      by rw [hw_eq]; simp [s5, s4, s3, hs2, hs1], ?_, ?_⟩
    · simp only [s5, Frame.set_slots, if_neg hrNe, hs4_rlo, hval_i rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and]
        change (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) (b - 32)).getLsbD k =
          (BitVec.sshiftRight (BitVec.ofNat 64 a) b).getLsbD k
        rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight]
        have hnot_le : ¬(32 ≤ k) := by omega
        have hnot_le64 : ¬(64 ≤ k) := by omega
        by_cases hkb : b - 32 + k < 32
        · have h1 : b + k < 64 := by omega
          simp only [hkb, ↓reduceIte, h1, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and,
            Nat.testBit_div_two_pow, show k < 64 by omega, hnot_le, hnot_le64, decide_false,
            Bool.not_false, Bool.true_and]
          rw [show b - 32 + k + 32 = b + k by omega]
        · have h1 : ¬(b + k < 64) := by omega
          simp only [hkb, ↓reduceIte, h1, hmsb, hnot_le, hnot_le64, decide_false, Bool.not_false,
            Bool.true_and]
      · have hlt_a : (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) (b - 32)).toNat < 2 ^ 32 := BitVec.isLt _
        have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_a hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hpow)]
    · simp only [s5, Frame.set_slots, ↓reduceIte, hahi4, Flat.BinOp.eval, hval_i rfl]
      apply BitVec.eq_of_toNat_eq
      have hlt_v : (BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat / 2 ^ 32 < 2 ^ 32 :=
        Nat.div_lt_of_lt_mul (h64 ▸ BitVec.isLt _)
      rw [show (31#32 : BitVec 32).toNat = 31 by decide, show (31 : Nat) % 32 = 31 by decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_v]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · change (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) 31).getLsbD k =
          ((BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat / 2 ^ 32).testBit k
        rw [BitVec.getLsbD_sshiftRight, Nat.testBit_div_two_pow, Nat.add_comm k 32]
        change _ = (BitVec.sshiftRight (BitVec.ofNat 64 a) b).getLsbD (32 + k)
        rw [BitVec.getLsbD_sshiftRight]
        have hnot2 : ¬(b + (32 + k) < 64) := by omega
        rw [if_neg hnot2, hmsb]
        by_cases hk0 : k = 0
        · subst hk0; rw [if_pos (by decide : 31 + 0 < 32)]; exact hmsb
        · simp only [show ¬(31 + k < 32) by omega, ↓reduceIte, hmsb,
            show ¬(32 ≤ k) by omega, show ¬(64 ≤ 32 + k) by omega,
            decide_false, Bool.not_false, Bool.true_and]
      · have hlt_a : (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) 31).toNat < 2 ^ 32 := BitVec.isLt _
        have hlt_v : (BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat / 2 ^ 32 < 2 ^ 32 :=
          Nat.div_lt_of_lt_mul (h64 ▸ BitVec.isLt _)
        have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_a hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_v hpow)]

private theorem binWide_shr_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode .shr ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 .shr ty a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have hop_eval := @binWide_hop_eval st
  have hb_lt64 : b < 64 := by
    by_cases hb64 : b < 64
    · exact hb64
    · rcases hty with rfl | rfl <;>
        simp [Core.BinOp.apply, Core.BinOp.applyNat, Core.BinOp.applySigned, Scalar.signed,
          Core.BinOp.isSigned, Scalar.shiftBits, Scalar.hasWrap, hb64, Scalar.result] at happly
  have hval_u : ty = .u64 → valNumber v = a >>> b := by
    intro h; subst h
    simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
      Scalar.hasWrap, Scalar.shiftBits, Scalar.size, Scalar.result] at happly
    rcases happly with ⟨_, h⟩; subst h; rfl
  have hval_i : ty = .i64 → valNumber v = (BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat := by
    intro h; subst h
    simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self, ↓reduceIte,
      Core.BinOp.applySigned, Scalar.shiftBits, Scalar.result, hb_lt64, decide_true, ↓reduceIte] at happly
    cases happly
    simp only [valNumber, Scalar.ofInt, Scalar.signed, Scalar.size, ↓reduceIte]
    have htoInt : Scalar.toInt .w32 .i64 a = (BitVec.ofNat 64 a).toInt := by
      rw [toInt_i64_eq a]
      simp only [BitVec.toInt, Int.bmod_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
      by_cases h63 : a < 2 ^ 63
      · rw [if_pos h63, if_pos (show 2 * a < 2 ^ 64 from by omega)]
      · rw [if_neg h63, if_neg (show ¬(2 * a < 2 ^ 64) from by omega)]
        simp only [Int.natCast_pow]; rfl
    rw [htoInt]
    simp [BitVec.sshiftRight, BitVec.toNat_ofInt]
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj lowered)
  let isZero := alloc.nextSlot
  let lt32 := alloc.nextSlot + 1
  let inv := alloc.nextSlot + 2
  let sub32 := alloc.nextSlot + 3
  let t := alloc.nextSlot + 4
  let hiOp : Flat.BinOp := if ty.signed then .sar else .shr
  have hnext : alloc.nextSlot ≤ after.nextSlot := by
    rw [← hafter]; dsimp [binWideCode, freshSlot]; omega
  have hwork : alloc.work ≤ after.work := by
    rw [← hafter]; dsimp [binWideCode, freshSlot]; omega
  have hw_eq : after.work = alloc.work := by
    rw [← hafter]
  have hblo_b : blo.eval st.frame = BitVec.ofNat 32 b := by
    rw [hblo, Nat.mod_eq_of_lt (by omega)]
  have b_isZero := Reaches.bin (ctx := ctx) st isZero .eq blo (.imm 0)
  let s1 := { st with frame := st.frame.set isZero (Flat.BinOp.eq.eval (blo.eval st.frame) 0#32) }
  have hb_eq0 : s1.frame.slots isZero = if b = 0 then 1#32 else 0#32 := by
    simp only [s1, Frame.set_slots, ↓reduceIte, hblo_b, Flat.BinOp.eval]
    by_cases hb0 : b = 0
    · subst hb0; simp only [↓reduceIte]; rfl
    · have hne_bv : BitVec.ofNat 32 b ≠ 0#32 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)] at this; exact hb0 this
      simp [hb0, hne_bv]
  have hval0 : b = 0 → valNumber v = a := by
    intro hb0; subst hb0
    rcases hty with rfl | rfl
    · simp [hval_u rfl]
    · simp [hval_i rfl, Nat.mod_eq_of_lt ha]
  have hval_lt64 : valNumber v < 2 ^ 64 := by
    rcases hty with rfl | rfl
    · rw [hval_u rfl]; exact shiftRight_lt_of_lt ha b
    · rw [hval_i rfl]; exact BitVec.isLt _
  by_cases hb0 : b = 0
  · subst hb0
    have his1 : s1.frame.slots isZero = 1#32 := by simp [hb_eq0]
    have b_rlo := Reaches.mov (ctx := ctx) s1 rlo alo
    let s2 := { s1 with frame := s1.frame.set rlo (alo.eval s1.frame) }
    have b_rhi := Reaches.mov (ctx := ctx) s2 rhi ahi
    let s3 := { s2 with frame := s2.frame.set rhi (ahi.eval s2.frame) }
    have hreach : Reaches ctx code st s3 := by
      rw [← hcode]
      exact Reaches.seqs_cons (ss := [_]) b_isZero
        (Reaches.ite_true (by change s1.frame.slots isZero ≠ 0; rw [his1]; decide)
          (Reaches.seqs_cons (ss := [_]) b_rlo b_rhi))
    have halo1 : alo.eval s1.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
      rw [hop_eval alo s1 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k _ _ _ => by simp [s1, Frame.set_slots, show k ≠ isZero by omega]), halo]
    have hahi2 : ahi.eval s2.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
      rw [hop_eval ahi s2 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ h1 _ => by simp [s2, s1, Frame.set_slots, h1, show k ≠ isZero by omega]), hahi]
    refine ⟨s3, hnext, hwork, hreach,
      fun k _ h1 h2 => by simp [s3, s2, s1, Frame.set_slots, h1, h2, show k ≠ isZero by omega],
      rfl, rfl, rfl, by rw [hw_eq]; simp [s3, s2, s1], ?_, ?_⟩
    · simp [s3, s2, Frame.set_slots, hrNe, hrNe.symm, halo1, hval0 rfl]
    · simp [s3, Frame.set_slots, hahi2, hval0 rfl]
  · have his0 : s1.frame.slots isZero = 0#32 := by simp [hb_eq0, hb0]
    have hblo1 : blo.eval s1.frame = BitVec.ofNat 32 b := by
      rw [hop_eval blo s1 bloBelow ⟨rloNot.2.2.1, rhiNot.2.2.1⟩ (fun k _ _ _ => by simp [s1, Frame.set_slots, show k ≠ isZero by omega]), hblo_b]
    have b_lt32 := Reaches.bin (ctx := ctx) s1 lt32 .ult blo (.imm 32)
    let s2 := { s1 with frame := s1.frame.set lt32 (Flat.BinOp.ult.eval (blo.eval s1.frame) 32#32) }
    have hlt32_val : s2.frame.slots lt32 = if b < 32 then 1#32 else 0#32 := by
      simp only [s2, Frame.set_slots, ↓reduceIte, hblo1, Flat.BinOp.eval, BitVec.ult,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), show (32#32).toNat = 32 by decide]
      split <;> rfl
    by_cases hb32 : b < 32
    · have hlt1 : s2.frame.slots lt32 = 1#32 := by simp [hlt32_val, hb32]
      exact binWide_shr_lt32_reaches hty hcode hnext hwork hw_eq hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow
        ⟨rloNot.1, rloNot.2.1, rloNot.2.2.1⟩ ⟨rhiNot.1, rhiNot.2.1, rhiNot.2.2.1⟩ ha (by omega) hb32
        halo hahi hblo_b hval_u hval_i b_isZero rfl his0 b_lt32 rfl hlt1
    · have hlt0 : s2.frame.slots lt32 = 0#32 := by simp [hlt32_val, hb32]
      exact binWide_shr_ge32_reaches hty hcode hnext hwork hw_eq hrlo_lt hrhi_lt hrNe ahiBelow bloBelow
        ⟨rloNot.1, rloNot.2.1, rloNot.2.2.1⟩ ⟨rhiNot.1, rhiNot.2.1, rhiNot.2.2.1⟩ ha
        (by omega) hb_lt64 hahi hblo_b hval_u hval_i b_isZero rfl his0 b_lt32 rfl hlt0
private theorem binWideCode_divMod_i64 {op : Core.BinOp} (hop : op = .div ∨ op = .mod)
    (rlo rhi : Nat) (alo ahi blo bhi : Flat.Operand) (alloc : Alloc) :
    binWideCode op .i64 rlo rhi alo ahi blo bhi alloc =
      (do
        let qlo := alloc.nextSlot
        let qhi := alloc.nextSlot + 1
        let remLo := alloc.nextSlot + 2
        let remHi := alloc.nextSlot + 3
        let sa := alloc.nextSlot + 4
        let sb := alloc.nextSlot + 5
        let axlo := alloc.nextSlot + 6
        let axhi := alloc.nextSlot + 7
        let bxlo := alloc.nextSlot + 8
        let bxhi := alloc.nextSlot + 9
        let alloc0 : Alloc := { alloc with nextSlot := alloc.nextSlot + 10 }
        let (negA, alloc1) ← neg64Code alo ahi axlo axhi alloc0
        let (negB, alloc2) ← neg64Code blo bhi bxlo bxhi alloc1
        let (divCode, alloc3) ← udiv64Code (.slot axlo) (.slot axhi) (.slot bxlo) (.slot bxhi) qlo qhi remLo remHi alloc2
        if op == Core.BinOp.div then
          let negSign := alloc3.nextSlot
          let alloc4 : Alloc := { alloc3 with nextSlot := alloc3.nextSlot + 1 }
          let (negQ, alloc5) ← neg64Code (.slot qlo) (.slot qhi) rlo rhi alloc4
          .ok (seqs [.bin sa .shr ahi (.imm 31), .bin sb .shr bhi (.imm 31),
            .ite (.slot sa) negA (seqs [.mov axlo alo, .mov axhi ahi]),
            .ite (.slot sb) negB (seqs [.mov bxlo blo, .mov bxhi bhi]),
            divCode, .bin negSign .bxor (.slot sa) (.slot sb),
            .ite (.slot negSign) negQ (seqs [.mov rlo (.slot qlo), .mov rhi (.slot qhi)])], alloc5)
        else
          let (negR, alloc4) ← neg64Code (.slot remLo) (.slot remHi) rlo rhi alloc3
          .ok (seqs [.bin sa .shr ahi (.imm 31), .bin sb .shr bhi (.imm 31),
            .ite (.slot sa) negA (seqs [.mov axlo alo, .mov axhi ahi]),
            .ite (.slot sb) negB (seqs [.mov bxlo blo, .mov bxhi bhi]),
            divCode, .ite (.slot sa) negR (seqs [.mov rlo (.slot remLo), .mov rhi (.slot remHi)])], alloc4)) := by
  rcases hop with rfl | rfl <;> rfl

private theorem binWide_udiv_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hop : op = .div ∨ op = .mod)
    (lowered : binWideCode op .u64 rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hb_ne0 : b ≠ 0)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op .u64 a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  let qlo := alloc.nextSlot
  let qhi := alloc.nextSlot + 1
  let remLo := alloc.nextSlot + 2
  let remHi := alloc.nextSlot + 3
  let alloc0 : Alloc := { alloc with nextSlot := alloc.nextSlot + 4 }
  have hlow : (do
      let (divCode, alloc1) ← udiv64Code alo ahi blo bhi qlo qhi remLo remHi alloc0
      let outLo := if op == Core.BinOp.div then qlo else remLo
      let outHi := if op == Core.BinOp.div then qhi else remHi
      .ok (seqs [divCode, .mov rlo (.slot outLo), .mov rhi (.slot outHi)], alloc1)) = .ok (code, after) := by
    rcases hop with rfl | rfl <;>
      · simp only [binWideCode, Scalar.signed, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at lowered
        dsimp only [Bind.bind, Pure.pure, freshSlot, StateT.bind, StateT.pure, Except.bind,
          Except.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at lowered
        rw [show alloc.nextSlot + 1 + 1 + 1 + 1 = alloc.nextSlot + 4 by omega] at lowered
        exact lowered
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hdiv : udiv64Code alo ahi blo bhi qlo qhi remLo remHi alloc0 with
  | error e => rw [hdiv] at hlow; cases hlow
  | ok res =>
    rcases res with ⟨divCode, alloc1⟩
    rw [hdiv] at hlow
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    dsimp only at hafter
    have hqlo_ge : alloc.nextSlot ≤ qlo := by dsimp [qlo]; omega
    have hqhi_ge : alloc.nextSlot ≤ qhi := by dsimp [qhi]; omega
    have hremLo_ge : alloc.nextSlot ≤ remLo := by dsimp [remLo]; omega
    have hremHi_ge : alloc.nextSlot ≤ remHi := by dsimp [remHi]; omega
    have hdiv_all := udiv64Code_reaches (ctx := ctx) hdiv
      (by dsimp [qlo, alloc0]; omega) (by dsimp [qhi, alloc0]; omega)
      (by dsimp [remLo, alloc0]; omega) (by dsimp [remHi, alloc0]; omega)
      (by dsimp [qlo, qhi]; omega) (by dsimp [remLo, remHi]; omega)
      (by dsimp [qlo, remLo]; omega) (by dsimp [qlo, remHi]; omega)
      (by dsimp [qhi, remLo]; omega) (by dsimp [qhi, remHi]; omega)
      ⟨fun hm => Nat.lt_irrefl _ (aloBelow _ hm),
       fun hm => Nat.lt_irrefl _ (ahiBelow _ hm),
       fun hm => Nat.lt_irrefl _ (bloBelow _ hm),
       fun hm => Nat.lt_irrefl _ (bhiBelow _ hm)⟩
      ⟨fun hm => absurd (aloBelow _ hm) (Nat.not_lt.mpr hqhi_ge),
       fun hm => absurd (ahiBelow _ hm) (Nat.not_lt.mpr hqhi_ge),
       fun hm => absurd (bloBelow _ hm) (Nat.not_lt.mpr hqhi_ge),
       fun hm => absurd (bhiBelow _ hm) (Nat.not_lt.mpr hqhi_ge)⟩
      ⟨fun hm => absurd (aloBelow _ hm) (Nat.not_lt.mpr hremLo_ge),
       fun hm => absurd (ahiBelow _ hm) (Nat.not_lt.mpr hremLo_ge),
       fun hm => absurd (bloBelow _ hm) (Nat.not_lt.mpr hremLo_ge),
       fun hm => absurd (bhiBelow _ hm) (Nat.not_lt.mpr hremLo_ge)⟩
      ⟨fun hm => absurd (aloBelow _ hm) (Nat.not_lt.mpr hremHi_ge),
       fun hm => absurd (ahiBelow _ hm) (Nat.not_lt.mpr hremHi_ge),
       fun hm => absurd (bloBelow _ hm) (Nat.not_lt.mpr hremHi_ge),
       fun hm => absurd (bhiBelow _ hm) (Nat.not_lt.mpr hremHi_ge)⟩
      (fun m hm => Nat.lt_of_lt_of_le (aloBelow m hm) (by dsimp [alloc0]; omega))
      (fun m hm => Nat.lt_of_lt_of_le (ahiBelow m hm) (by dsimp [alloc0]; omega))
      (fun m hm => Nat.lt_of_lt_of_le (bloBelow m hm) (by dsimp [alloc0]; omega))
      (fun m hm => Nat.lt_of_lt_of_le (bhiBelow m hm) (by dsimp [alloc0]; omega))
      halo hahi hblo hbhi ha hb (by omega)
    obtain ⟨st_div, hdiv_next, hdiv_work, hdiv_reach, hdiv_pres, hdiv_da, hdiv_mem, hdiv_world,
      hdiv_cost, hqlo, hqhi, hremLo, hremHi⟩ := hdiv_all
    let outLo := if op == Core.BinOp.div then qlo else remLo
    let outHi := if op == Core.BinOp.div then qhi else remHi
    have hout : st_div.frame.slots outLo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
        st_div.frame.slots outHi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) ∧ outHi ≠ rlo := by
      rcases hop with rfl | rfl <;>
        (simp only [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed,
          Core.BinOp.isSigned, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Scalar.hasArith, Bool.true_and, bne_iff_ne, ne_eq, hb_ne0, decide_true,
          Option.some.injEq, Scalar.result] at happly;
         rcases happly with ⟨_, rfl⟩;
         dsimp only [outLo, outHi];
         refine ⟨?_, ?_, ?_⟩)
      · exact hqlo
      · exact hqhi
      · dsimp [outHi, qhi]; omega
      · exact hremLo
      · exact hremHi
      · dsimp [outHi, remHi]; omega
    have b_rlo := Reaches.mov (ctx := ctx) st_div rlo (.slot outLo)
    let s1 := { st_div with frame := st_div.frame.set rlo (st_div.frame.slots outLo) }
    have b_rhi := Reaches.mov (ctx := ctx) s1 rhi (.slot outHi)
    let s2 := { s1 with frame := s1.frame.set rhi (s1.frame.slots outHi) }
    have hreach : Reaches ctx code st s2 := by
      rw [← hcode]
      exact Reaches.seqs_cons hdiv_reach (Reaches.seqs_cons (ss := [_]) b_rlo b_rhi)
    refine ⟨s2, by rw [← hafter]; dsimp [alloc0] at hdiv_next; omega,
      by rw [← hafter, hdiv_work]; dsimp [alloc0]; omega, hreach,
      fun k hk h1 h2 => by
        simp [s2, s1, Frame.set_slots, h1, h2]
        exact hdiv_pres k (Nat.lt_of_lt_of_le hk (by dsimp [alloc0]; omega))
          (show k ≠ qlo by dsimp [qlo]; omega)
          (show k ≠ qhi by dsimp [qhi]; omega)
          (show k ≠ remLo by dsimp [remLo]; omega)
          (show k ≠ remHi by dsimp [remHi]; omega),
      hdiv_da, hdiv_mem, hdiv_world, by rw [← hafter, hdiv_work, hdiv_cost]; dsimp [alloc0]; omega, ?_, ?_⟩
    · dsimp only [s2, s1]
      rw [Frame.set_slots, if_neg hrNe, Frame.set_slots, if_pos rfl, hout.1]
    · dsimp only [s2, s1]
      rw [Frame.set_slots, if_pos rfl, Frame.set_slots, if_neg hout.2.2, hout.2.1]

private theorem binWide_sdiv_abs_reaches {ctx : Flat.Ctx 32} {alloc0 alloc1 : Alloc} {negCode : Flat.Stmt}
    {alo ahi : Flat.Operand} {s : Flat.State 32} {sa axlo axhi a : Nat}
    (hneg : neg64Code alo ahi axlo axhi alloc0 = .ok (negCode, alloc1))
    (hax_ne : axlo ≠ axhi) (haxlo_lt : axlo < alloc0.nextSlot) (haxhi_lt : axhi < alloc0.nextSlot)
    (hsa_lt : sa < alloc0.nextSlot) (hsa_axlo : sa ≠ axlo) (hsa_axhi : sa ≠ axhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc0.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc0.nextSlot)
    (halo_not : ∀ m ∈ operandSlots alo, m ≠ axlo ∧ m ≠ axhi)
    (hahi_not : ∀ m ∈ operandSlots ahi, m ≠ axlo ∧ m ≠ axhi)
    (hahi_ne : ahi ≠ .slot axlo)
    (halo : alo.eval s.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval s.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (ha : a < 2 ^ 64)
    (hsa_val : s.frame.slots sa = if a < 2 ^ 63 then 0#32 else 1#32) :
    let ax := if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64
    ∃ s', Reaches ctx (.ite (.slot sa) negCode (seqs [.mov axlo alo, .mov axhi ahi])) s s' ∧
      (∀ k < alloc0.nextSlot, k ≠ axlo → k ≠ axhi → s'.frame.slots k = s.frame.slots k) ∧
      s'.frame.dataAddr = s.frame.dataAddr ∧ s'.mem = s.mem ∧ s'.world = s.world ∧
      s'.cost = s.cost ∧
      s'.frame.slots axlo = BitVec.ofNat 32 (ax % 2 ^ 32) ∧
      s'.frame.slots axhi = BitVec.ofNat 32 (ax / 2 ^ 32) ∧
      alloc0.nextSlot ≤ alloc1.nextSlot ∧ alloc1.work = alloc0.work := by
  intro ax
  by_cases ha63 : a < 2 ^ 63
  · have hsa0 : s.frame.slots sa = 0#32 := by simp [hsa_val, ha63]
    have b_axlo := Reaches.mov (ctx := ctx) s axlo alo
    let sa_st := { s with frame := s.frame.set axlo (alo.eval s.frame) }
    have hahi_sa : ahi.eval sa_st.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
      rw [binWide_hop_eval (st := s) ahi sa_st ahiBelow ⟨fun hm => (hahi_not _ hm).1 rfl, fun hm => (hahi_not _ hm).2 rfl⟩
        (fun k _ h1 _ => by simp [sa_st, Frame.set_slots, h1]), hahi]
    have b_axhi := Reaches.mov (ctx := ctx) sa_st axhi ahi
    let s' := { sa_st with frame := sa_st.frame.set axhi (ahi.eval sa_st.frame) }
    have ⟨_, h1n, h1w, _⟩ := neg64Code_reaches (ctx := ctx) hneg hax_ne haxlo_lt haxhi_lt
      aloBelow ahiBelow hahi_ne halo hahi ha
    refine ⟨s', Reaches.ite_false (by change s.frame.slots sa = 0; rw [hsa0]; rfl)
        (Reaches.seqs_cons (ss := [_]) b_axlo b_axhi),
      fun k _ h1 h2 => by simp [s', sa_st, Frame.set_slots, h1, h2],
      rfl, rfl, rfl, rfl,
      by simp [s', sa_st, Frame.set_slots, hax_ne, halo, ax, ha63],
      by simp [s', Frame.set_slots, hahi_sa, ax, ha63],
      h1n, h1w⟩
  · have hsa1 : s.frame.slots sa = 1#32 := by simp [hsa_val, ha63]
    obtain ⟨s', h1n, h1w, h1r, h1p, h1da, h1m, h1wo, h1c, h1lo, h1hi⟩ :=
      neg64Code_reaches (ctx := ctx) hneg hax_ne haxlo_lt haxhi_lt aloBelow ahiBelow hahi_ne halo hahi ha
    refine ⟨s', Reaches.ite_true (by change s.frame.slots sa ≠ 0; rw [hsa1]; decide) h1r,
      h1p, h1da, h1m, h1wo, h1c, ?_, ?_, h1n, h1w⟩
    · simp [ax, ha63, h1lo]
    · simp [ax, ha63, h1hi]

private theorem binWide_sdiv_div_reaches {ctx : Flat.Ctx 32} {alloc alloc1 alloc2 alloc3 after : Alloc}
    {code negA negB divCode : Flat.Stmt} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st s5 : Flat.State 32} {a b : Nat} {v : Val}
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (happly : Core.BinOp.apply .w32 .div .i64 a b = some v)
    (hlow : (do
      let negSign := alloc3.nextSlot
      let alloc4 : Alloc := { alloc3 with nextSlot := alloc3.nextSlot + 1 }
      let (negQ, alloc5) ← neg64Code (.slot alloc.nextSlot) (.slot (alloc.nextSlot + 1)) rlo rhi alloc4
      .ok (seqs [.bin (alloc.nextSlot + 4) .shr ahi (.imm 31), .bin (alloc.nextSlot + 5) .shr bhi (.imm 31),
        .ite (.slot (alloc.nextSlot + 4)) negA (seqs [.mov (alloc.nextSlot + 6) alo, .mov (alloc.nextSlot + 7) ahi]),
        .ite (.slot (alloc.nextSlot + 5)) negB (seqs [.mov (alloc.nextSlot + 8) blo, .mov (alloc.nextSlot + 9) bhi]),
        divCode, .bin negSign .bxor (.slot (alloc.nextSlot + 4)) (.slot (alloc.nextSlot + 5)),
        .ite (.slot negSign) negQ (seqs [.mov rlo (.slot alloc.nextSlot), .mov rhi (.slot (alloc.nextSlot + 1))])], alloc5)) = .ok (code, after))
    (h1n : alloc.nextSlot + 10 ≤ alloc1.nextSlot) (h1w : alloc1.work = alloc.work)
    (h2n : alloc1.nextSlot ≤ alloc2.nextSlot) (h2w : alloc2.work = alloc1.work)
    (h3n : alloc2.nextSlot ≤ alloc3.nextSlot) (h3w : alloc2.work ≤ alloc3.work)
    (hreach_pre : Reaches ctx (seqs [.bin (alloc.nextSlot + 4) .shr ahi (.imm 31),
      .bin (alloc.nextSlot + 5) .shr bhi (.imm 31),
      .ite (.slot (alloc.nextSlot + 4)) negA (seqs [.mov (alloc.nextSlot + 6) alo, .mov (alloc.nextSlot + 7) ahi]),
      .ite (.slot (alloc.nextSlot + 5)) negB (seqs [.mov (alloc.nextSlot + 8) blo, .mov (alloc.nextSlot + 9) bhi]),
      divCode]) st s5)
    (hpres5 : ∀ k < alloc.nextSlot, s5.frame.slots k = st.frame.slots k)
    (hda5 : s5.frame.dataAddr = st.frame.dataAddr) (hmem5 : s5.mem = st.mem)
    (hworld5 : s5.world = st.world) (hcost5 : s5.cost = st.cost + (alloc3.work - alloc2.work))
    (hsa5 : s5.frame.slots (alloc.nextSlot + 4) = if a < 2 ^ 63 then 0#32 else 1#32)
    (hsb5 : s5.frame.slots (alloc.nextSlot + 5) = if b < 2 ^ 63 then 0#32 else 1#32)
    (hqlo : s5.frame.slots alloc.nextSlot = BitVec.ofNat 32 (((if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64) /
      (if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64)) % 2 ^ 32))
    (hqhi : s5.frame.slots (alloc.nextSlot + 1) = BitVec.ofNat 32 (((if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64) /
      (if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64)) / 2 ^ 32)) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  let qlo := alloc.nextSlot; let qhi := alloc.nextSlot + 1
  let sa := alloc.nextSlot + 4; let sb := alloc.nextSlot + 5
  let ax := if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64
  let bx := if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64
  let negSign := alloc3.nextSlot
  let alloc4 : Alloc := { alloc3 with nextSlot := alloc3.nextSlot + 1 }
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hnegQ : neg64Code (.slot qlo) (.slot qhi) rlo rhi alloc4 with
  | error e => rw [hnegQ] at hlow; cases hlow
  | ok resQ =>
    rcases resQ with ⟨negQ, alloc5⟩
    rw [hnegQ] at hlow; dsimp only at hlow
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    have b_ns := Reaches.bin (ctx := ctx) s5 negSign .bxor (.slot sa) (.slot sb)
    let s6 := { s5 with frame := s5.frame.set negSign (Flat.BinOp.bxor.eval (s5.frame.slots sa) (s5.frame.slots sb)) }
    have hax_lt : ax < 2 ^ 64 := by
      dsimp [ax]; split
      · omega
      · exact Nat.mod_lt _ (by decide)
    have hq_lt : ax / bx < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hax_lt
    have hqlo6 : s6.frame.slots qlo = BitVec.ofNat 32 ((ax / bx) % 2 ^ 32) := by
      dsimp only [s6]; rw [Frame.set_slots, if_neg (by dsimp [qlo, negSign]; omega)]; exact hqlo
    have hqhi6 : s6.frame.slots qhi = BitVec.ofNat 32 ((ax / bx) / 2 ^ 32) := by
      dsimp only [s6]; rw [Frame.set_slots, if_neg (by dsimp [qhi, negSign]; omega)]; exact hqhi
    have hnegQ_r := neg64Code_reaches (ctx := ctx) hnegQ hrNe
      (by dsimp [alloc4]; omega) (by dsimp [alloc4]; omega)
      (fun m hm => by simp only [operandSlots, List.mem_singleton] at hm; subst hm; dsimp [qlo, alloc4]; omega)
      (fun m hm => by simp only [operandSlots, List.mem_singleton] at hm; subst hm; dsimp [qhi, alloc4]; omega)
      (by intro h; injection h with h'; dsimp [qhi, qlo] at h'; omega)
      (by dsimp only [Flat.Operand.eval]; exact hqlo6)
      (by dsimp only [Flat.Operand.eval]; exact hqhi6) hq_lt (st := s6)
    obtain ⟨s7_neg, h4n, h4w, hreach_negQ, hpres_negQ, hda7, hmem7, hworld7, hcost7, hrlo7, hrhi7⟩ := hnegQ_r
    have hval : valNumber v =
        if ((a < 2 ^ 63) != (b < 2 ^ 63)) then (2 ^ 64 - ax / bx) % 2 ^ 64 else ax / bx := by
      simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self,
        ↓reduceIte, Core.BinOp.applySigned, Scalar.result] at happly
      split at happly <;> simp at happly
      subst happly
      simp only [valNumber, Scalar.ofInt, Scalar.signed, Scalar.size, ↓reduceIte]
      have h_tdiv_nat : ∀ x y : Nat, (x : Int).tdiv (y : Int) = ((x / y : Nat) : Int) :=
        fun x y => by simp only [← Int.ofNat_eq_natCast]; rfl
      have hdiv_eq : (Scalar.toInt .w32 .i64 a).tdiv (Scalar.toInt .w32 .i64 b) =
          if (a < 2 ^ 63) != (b < 2 ^ 63) then -((ax / bx : Nat) : Int) else ((ax / bx : Nat) : Int) := by
        dsimp only [ax, bx]
        by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
          simp only [toInt_i64_eq a, toInt_i64_eq b, ha63, hb63, ↓reduceIte,
            decide_true, decide_false, Bool.true_bne, Bool.false_bne,
            Bool.not_false, Bool.not_true, bne_self_eq_false, Bool.false_eq_true]
        · rw [h_tdiv_nat]
        · rw [show (b : Int) - 2 ^ 64 = -((2 ^ 64 - b : Nat) : Int) by omega, Int.tdiv_neg, h_tdiv_nat,
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - b < 2 ^ 64)]
        · rw [show (a : Int) - 2 ^ 64 = -((2 ^ 64 - a : Nat) : Int) by omega, Int.neg_tdiv, h_tdiv_nat,
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - a < 2 ^ 64)]
        · rw [show (a : Int) - 2 ^ 64 = -((2 ^ 64 - a : Nat) : Int) by omega,
            show (b : Int) - 2 ^ 64 = -((2 ^ 64 - b : Nat) : Int) by omega,
            Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, h_tdiv_nat,
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - a < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - b < 2 ^ 64)]
      rw [hdiv_eq]
      by_cases hsign' : (a < 2 ^ 63) != (b < 2 ^ 63)
      · simp only [hsign', ↓reduceIte]
        by_cases hq0 : ax / bx = 0
        · simp [hq0]
        · have hsub_lt : 2 ^ 64 - ax / bx < 2 ^ 64 :=
            Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hq0)
          rw [show -((ax / bx : Nat) : Int) = -1 * ((2 ^ 64 : Nat) : Int) + ((2 ^ 64 - ax / bx : Nat) : Int) by omega,
            Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hsub_lt), Int.toNat_natCast,
            Nat.mod_eq_of_lt hsub_lt]
      · simp only [hsign', Bool.false_eq_true, ↓reduceIte]
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq_lt), Int.toNat_natCast]
    have hpre_s6 : Reaches ctx (seqs [.bin sa .shr ahi (.imm 31), .bin sb .shr bhi (.imm 31),
        .ite (.slot sa) negA (seqs [.mov (alloc.nextSlot + 6) alo, .mov (alloc.nextSlot + 7) ahi]),
        .ite (.slot sb) negB (seqs [.mov (alloc.nextSlot + 8) blo, .mov (alloc.nextSlot + 9) bhi]),
        divCode, .bin negSign .bxor (.slot sa) (.slot sb)]) st s6 := by
      have hb_ns : Reaches ctx (seqs [.bin negSign .bxor (.slot sa) (.slot sb)]) s5 s6 := b_ns
      exact Reaches.seqs_append hreach_pre hb_ns
    by_cases hsign : (a < 2 ^ 63) != (b < 2 ^ 63)
    · have hns1 : s6.frame.slots negSign = 1#32 := by
        simp only [s6, Frame.set_slots, ↓reduceIte, sa, sb, hsa5, hsb5, Flat.BinOp.eval]
        by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
          simp [ha63, hb63] at hsign ⊢ <;> decide
      have hreach : Reaches ctx code st s7_neg := by
        rw [← hcode]
        have hstep_seq : Reaches ctx (seqs [.ite (.slot negSign) negQ (seqs [.mov rlo (.slot qlo), .mov rhi (.slot qhi)])]) s6 s7_neg :=
          Reaches.ite_true (by change s6.frame.slots negSign ≠ 0; rw [hns1]; decide) hreach_negQ
        exact Reaches.seqs_append hpre_s6 hstep_seq
      refine ⟨s7_neg, by rw [← hafter]; dsimp [alloc4] at h4n ⊢; omega,
        by rw [← hafter, h4w]; dsimp [alloc4]; omega,
        hreach, fun k hk h1 h2 => by
          rw [hpres_negQ k (by dsimp [alloc4]; omega) h1 h2]
          simp [s6, Frame.set_slots, show k ≠ negSign by dsimp [negSign]; omega, hpres5 k hk],
        by rw [hda7]; exact hda5, by rw [hmem7]; exact hmem5, by rw [hworld7]; exact hworld5,
        by rw [← hafter, h4w, hcost7, hcost5]; dsimp [alloc4]; omega,
        by simp [hrlo7, hval, hsign], by simp [hrhi7, hval, hsign]⟩
    · have hns0 : s6.frame.slots negSign = 0#32 := by
        simp only [s6, Frame.set_slots, ↓reduceIte, sa, sb, hsa5, hsb5, Flat.BinOp.eval]
        by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
          simp [ha63, hb63] at hsign ⊢ <;> decide
      have b_rlo := Reaches.mov (ctx := ctx) s6 rlo (.slot qlo)
      let s7 := { s6 with frame := s6.frame.set rlo (s6.frame.slots qlo) }
      have b_rhi := Reaches.mov (ctx := ctx) s7 rhi (.slot qhi)
      let s8 := { s7 with frame := s7.frame.set rhi (s7.frame.slots qhi) }
      have hreach : Reaches ctx code st s8 := by
        rw [← hcode]
        have hstep_seq : Reaches ctx (seqs [.ite (.slot negSign) negQ (seqs [.mov rlo (.slot qlo), .mov rhi (.slot qhi)])]) s6 s8 :=
          Reaches.ite_false (by change s6.frame.slots negSign = 0; rw [hns0]; rfl)
            (Reaches.seqs_cons (ss := [_]) b_rlo b_rhi)
        exact Reaches.seqs_append hpre_s6 hstep_seq
      refine ⟨s8, by rw [← hafter]; dsimp [alloc4] at h4n ⊢; omega,
        by rw [← hafter, h4w]; dsimp [alloc4]; omega,
        hreach, fun k hk h1 h2 => by
          simp [s8, s7, s6, Frame.set_slots, h1, h2, (show k ≠ negSign by dsimp [negSign]; omega), hpres5 k hk],
        hda5, hmem5, hworld5,
        by rw [← hafter, h4w, hcost5]; dsimp [alloc4]; simp [s8, s7, s6]; omega,
        by simp [s8, s7, Frame.set_slots, hrNe, hrNe.symm, hqlo6, hval, hsign],
        by simp [s8, s7, Frame.set_slots, show qhi ≠ rlo by dsimp [qhi]; omega, hqhi6, hval, hsign]⟩

private theorem binWide_sdiv_mod_reaches {ctx : Flat.Ctx 32} {alloc alloc1 alloc2 alloc3 after : Alloc}
    {code negA negB divCode : Flat.Stmt} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st s5 : Flat.State 32} {a b : Nat} {v : Val}
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (happly : Core.BinOp.apply .w32 .mod .i64 a b = some v)
    (hlow : (do
      let (negR, alloc4) ← neg64Code (.slot (alloc.nextSlot + 2)) (.slot (alloc.nextSlot + 3)) rlo rhi alloc3
      .ok (seqs [.bin (alloc.nextSlot + 4) .shr ahi (.imm 31), .bin (alloc.nextSlot + 5) .shr bhi (.imm 31),
        .ite (.slot (alloc.nextSlot + 4)) negA (seqs [.mov (alloc.nextSlot + 6) alo, .mov (alloc.nextSlot + 7) ahi]),
        .ite (.slot (alloc.nextSlot + 5)) negB (seqs [.mov (alloc.nextSlot + 8) blo, .mov (alloc.nextSlot + 9) bhi]),
        divCode, .ite (.slot (alloc.nextSlot + 4)) negR (seqs [.mov rlo (.slot (alloc.nextSlot + 2)), .mov rhi (.slot (alloc.nextSlot + 3))])], alloc4)) = .ok (code, after))
    (h1n : alloc.nextSlot + 10 ≤ alloc1.nextSlot) (h1w : alloc1.work = alloc.work)
    (h2n : alloc1.nextSlot ≤ alloc2.nextSlot) (h2w : alloc2.work = alloc1.work)
    (h3n : alloc2.nextSlot ≤ alloc3.nextSlot) (h3w : alloc2.work ≤ alloc3.work)
    (hreach_pre : Reaches ctx (seqs [.bin (alloc.nextSlot + 4) .shr ahi (.imm 31),
      .bin (alloc.nextSlot + 5) .shr bhi (.imm 31),
      .ite (.slot (alloc.nextSlot + 4)) negA (seqs [.mov (alloc.nextSlot + 6) alo, .mov (alloc.nextSlot + 7) ahi]),
      .ite (.slot (alloc.nextSlot + 5)) negB (seqs [.mov (alloc.nextSlot + 8) blo, .mov (alloc.nextSlot + 9) bhi]),
      divCode]) st s5)
    (hpres5 : ∀ k < alloc.nextSlot, s5.frame.slots k = st.frame.slots k)
    (hda5 : s5.frame.dataAddr = st.frame.dataAddr) (hmem5 : s5.mem = st.mem)
    (hworld5 : s5.world = st.world) (hcost5 : s5.cost = st.cost + (alloc3.work - alloc2.work))
    (hsa5 : s5.frame.slots (alloc.nextSlot + 4) = if a < 2 ^ 63 then 0#32 else 1#32)
    (hremLo : s5.frame.slots (alloc.nextSlot + 2) = BitVec.ofNat 32 (((if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64) %
      (if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64)) % 2 ^ 32))
    (hremHi : s5.frame.slots (alloc.nextSlot + 3) = BitVec.ofNat 32 (((if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64) %
      (if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64)) / 2 ^ 32)) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  let remLo := alloc.nextSlot + 2; let remHi := alloc.nextSlot + 3
  let sa := alloc.nextSlot + 4
  let ax := if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64
  let bx := if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hnegR : neg64Code (.slot remLo) (.slot remHi) rlo rhi alloc3 with
  | error e => rw [hnegR] at hlow; cases hlow
  | ok resR =>
    rcases resR with ⟨negR, alloc4⟩
    rw [hnegR] at hlow; dsimp only at hlow
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    have hax_lt : ax < 2 ^ 64 := by
      dsimp [ax]; split
      · omega
      · exact Nat.mod_lt _ (by decide)
    have hr_lt : ax % bx < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hax_lt
    have hnegR_r := neg64Code_reaches (ctx := ctx) hnegR hrNe
      (by omega) (by omega)
      (fun m hm => by simp only [operandSlots, List.mem_singleton] at hm; subst hm; dsimp [remLo]; omega)
      (fun m hm => by simp only [operandSlots, List.mem_singleton] at hm; subst hm; dsimp [remHi]; omega)
      (by intro h; injection h with h'; dsimp [remHi, remLo] at h'; omega)
      (by dsimp only [Flat.Operand.eval]; exact hremLo)
      (by dsimp only [Flat.Operand.eval]; exact hremHi) hr_lt (st := s5)
    obtain ⟨s7_neg, h4n, h4w, hreach_negR, hpres_negR, hda7, hmem7, hworld7, hcost7, hrlo7, hrhi7⟩ := hnegR_r
    have hval : valNumber v =
        if ¬(a < 2 ^ 63) then (2 ^ 64 - ax % bx) % 2 ^ 64 else ax % bx := by
      simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self,
        ↓reduceIte, Core.BinOp.applySigned, Scalar.result] at happly
      split at happly <;> simp at happly
      subst happly
      simp only [valNumber, Scalar.ofInt, Scalar.signed, Scalar.size, ↓reduceIte]
      have h_tmod_nat : ∀ x y : Nat, (x : Int).tmod (y : Int) = ((x % y : Nat) : Int) :=
        fun x y => by simp only [← Int.ofNat_eq_natCast]; rfl
      have hmod_eq : (Scalar.toInt .w32 .i64 a).tmod (Scalar.toInt .w32 .i64 b) =
          if ¬(a < 2 ^ 63) then -((ax % bx : Nat) : Int) else ((ax % bx : Nat) : Int) := by
        dsimp only [ax, bx]
        by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
          simp only [toInt_i64_eq a, toInt_i64_eq b, ha63, hb63, ↓reduceIte, not_true_eq_false,
            not_false_eq_true]
        · rw [h_tmod_nat]
        · rw [show (b : Int) - 2 ^ 64 = -((2 ^ 64 - b : Nat) : Int) by omega, Int.tmod_neg, h_tmod_nat,
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - b < 2 ^ 64)]
        · rw [show (a : Int) - 2 ^ 64 = -((2 ^ 64 - a : Nat) : Int) by omega, Int.neg_tmod, h_tmod_nat,
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - a < 2 ^ 64)]
        · rw [show (a : Int) - 2 ^ 64 = -((2 ^ 64 - a : Nat) : Int) by omega,
            show (b : Int) - 2 ^ 64 = -((2 ^ 64 - b : Nat) : Int) by omega,
            Int.neg_tmod, Int.tmod_neg, h_tmod_nat,
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - a < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - b < 2 ^ 64)]
      rw [hmod_eq]
      by_cases ha63 : a < 2 ^ 63
      · simp only [ha63, not_true_eq_false, ↓reduceIte]
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hr_lt), Int.toNat_natCast]
      · simp only [ha63, not_false_eq_true, ↓reduceIte]
        by_cases hr0 : ax % bx = 0
        · simp [hr0]
        · rw [show -((ax % bx : Nat) : Int) = -1 * ((2 ^ 64 : Nat) : Int) + ((2 ^ 64 - ax % bx : Nat) : Int) by omega,
            Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega)), Int.toNat_natCast,
            Nat.mod_eq_of_lt (by omega : 2 ^ 64 - ax % bx < 2 ^ 64)]
    by_cases ha63 : a < 2 ^ 63
    · have hsa0 : s5.frame.slots sa = 0#32 := by dsimp [sa]; rw [hsa5, if_pos ha63]
      have b_rlo := Reaches.mov (ctx := ctx) s5 rlo (.slot remLo)
      let s6 := { s5 with frame := s5.frame.set rlo (s5.frame.slots remLo) }
      have b_rhi := Reaches.mov (ctx := ctx) s6 rhi (.slot remHi)
      let s7 := { s6 with frame := s6.frame.set rhi (s6.frame.slots remHi) }
      have hreach : Reaches ctx code st s7 := by
        rw [← hcode]
        have hstep_seq : Reaches ctx (seqs [.ite (.slot sa) negR (seqs [.mov rlo (.slot remLo), .mov rhi (.slot remHi)])]) s5 s7 :=
          Reaches.ite_false (by change s5.frame.slots sa = 0; rw [hsa0]; rfl)
            (Reaches.seqs_cons (ss := [_]) b_rlo b_rhi)
        exact Reaches.seqs_append hreach_pre hstep_seq
      refine ⟨s7, by rw [← hafter]; omega,
        by rw [← hafter, h4w]; omega,
        hreach, fun k hk h1 h2 => by simp [s7, s6, Frame.set_slots, h1, h2, hpres5 k hk],
        hda5, hmem5, hworld5,
        by rw [← hafter, h4w, hcost5]; simp [s7, s6]; omega,
        by dsimp only [s7, s6]; rw [Frame.set_slots, if_neg hrNe, Frame.set_slots, if_pos rfl, hremLo, hval]; simp only [ax, bx, ha63, not_true_eq_false, ↓reduceIte],
        by dsimp only [s7, s6]; rw [Frame.set_slots, if_pos rfl, Frame.set_slots, if_neg (by dsimp [remHi]; omega), hremHi, hval]; simp only [ax, bx, ha63, not_true_eq_false, ↓reduceIte]⟩
    · have hsa1 : s5.frame.slots sa = 1#32 := by dsimp [sa]; rw [hsa5, if_neg ha63]
      have hreach : Reaches ctx code st s7_neg := by
        rw [← hcode]
        have hstep_seq : Reaches ctx (seqs [.ite (.slot sa) negR (seqs [.mov rlo (.slot remLo), .mov rhi (.slot remHi)])]) s5 s7_neg :=
          Reaches.ite_true (by change s5.frame.slots sa ≠ 0; rw [hsa1]; decide) hreach_negR
        exact Reaches.seqs_append hreach_pre hstep_seq
      refine ⟨s7_neg, by rw [← hafter]; omega,
        by rw [← hafter, h4w]; omega,
        hreach, fun k hk h1 h2 => by rw [hpres_negR k (by omega) h1 h2]; exact hpres5 k hk,
        by rw [hda7]; exact hda5, by rw [hmem7]; exact hmem5, by rw [hworld7]; exact hworld5,
        by rw [← hafter, h4w, hcost7, hcost5]; omega,
        by simp [hrlo7, hval, ha63], by simp [hrhi7, hval, ha63]⟩

private theorem binWide_sdiv_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hop : op = .div ∨ op = .mod)
    (lowered : binWideCode op .i64 rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hb_ne0 : b ≠ 0)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op .i64 a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64
  have hop_eval := @binWide_hop_eval st
  let qlo := alloc.nextSlot; let qhi := alloc.nextSlot + 1
  let remLo := alloc.nextSlot + 2; let remHi := alloc.nextSlot + 3
  let sa := alloc.nextSlot + 4; let sb := alloc.nextSlot + 5
  let axlo := alloc.nextSlot + 6; let axhi := alloc.nextSlot + 7
  let bxlo := alloc.nextSlot + 8; let bxhi := alloc.nextSlot + 9
  let alloc0 : Alloc := { alloc with nextSlot := alloc.nextSlot + 10 }
  have hlow : (do
      let (negA, alloc1) ← neg64Code alo ahi axlo axhi alloc0
      let (negB, alloc2) ← neg64Code blo bhi bxlo bxhi alloc1
      let (divCode, alloc3) ← udiv64Code (.slot axlo) (.slot axhi) (.slot bxlo) (.slot bxhi) qlo qhi remLo remHi alloc2
      if op == Core.BinOp.div then
        let negSign := alloc3.nextSlot
        let alloc4 : Alloc := { alloc3 with nextSlot := alloc3.nextSlot + 1 }
        let (negQ, alloc5) ← neg64Code (.slot qlo) (.slot qhi) rlo rhi alloc4
        .ok (seqs [.bin sa .shr ahi (.imm 31), .bin sb .shr bhi (.imm 31),
          .ite (.slot sa) negA (seqs [.mov axlo alo, .mov axhi ahi]),
          .ite (.slot sb) negB (seqs [.mov bxlo blo, .mov bxhi bhi]),
          divCode, .bin negSign .bxor (.slot sa) (.slot sb),
          .ite (.slot negSign) negQ (seqs [.mov rlo (.slot qlo), .mov rhi (.slot qhi)])], alloc5)
      else
        let (negR, alloc4) ← neg64Code (.slot remLo) (.slot remHi) rlo rhi alloc3
        .ok (seqs [.bin sa .shr ahi (.imm 31), .bin sb .shr bhi (.imm 31),
          .ite (.slot sa) negA (seqs [.mov axlo alo, .mov axhi ahi]),
          .ite (.slot sb) negB (seqs [.mov bxlo blo, .mov bxhi bhi]),
          divCode, .ite (.slot sa) negR (seqs [.mov rlo (.slot remLo), .mov rhi (.slot remHi)])], alloc4)) = .ok (code, after) := by
    rw [binWideCode_divMod_i64 hop] at lowered; exact lowered
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hnegA : neg64Code alo ahi axlo axhi alloc0 with
  | error e => rw [hnegA] at hlow; cases hlow
  | ok resA =>
    rcases resA with ⟨negA, alloc1⟩
    rw [hnegA] at hlow; dsimp only at hlow
    cases hnegB : neg64Code blo bhi bxlo bxhi alloc1 with
    | error e => rw [hnegB] at hlow; cases hlow
    | ok resB =>
      rcases resB with ⟨negB, alloc2⟩
      rw [hnegB] at hlow; dsimp only at hlow
      cases hdiv : udiv64Code (.slot axlo) (.slot axhi) (.slot bxlo) (.slot bxhi) qlo qhi remLo remHi alloc2 with
      | error e => rw [hdiv] at hlow; cases hlow
      | ok resD =>
        rcases resD with ⟨divCode, alloc3⟩
        rw [hdiv] at hlow; dsimp only at hlow
        have hahi_ne : ahi ≠ .slot axlo := fun h => by
          rw [h] at ahiBelow; have hlt := ahiBelow axlo (by simp [operandSlots]); dsimp [axlo] at hlt; omega
        have hbhi_ne : bhi ≠ .slot bxlo := fun h => by
          rw [h] at bhiBelow; have hlt := bhiBelow bxlo (by simp [operandSlots]); dsimp [bxlo] at hlt; omega
        have b_sa := Reaches.bin (ctx := ctx) st sa .shr ahi (.imm 31)
        let s1 := { st with frame := st.frame.set sa (Flat.BinOp.shr.eval (ahi.eval st.frame) 31#32) }
        have hbhi1 : bhi.eval s1.frame = BitVec.ofNat 32 (b / 2 ^ 32) := by
          rw [hop_eval bhi s1 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ _ _ => by simp [s1, Frame.set_slots, show k ≠ sa by dsimp [sa]; omega]), hbhi]
        have b_sb := Reaches.bin (ctx := ctx) s1 sb .shr bhi (.imm 31)
        let s2 := { s1 with frame := s1.frame.set sb (Flat.BinOp.shr.eval (bhi.eval s1.frame) 31#32) }
        have hbit31 : ∀ (x : Nat) (hx : x < 2 ^ 64),
            Flat.BinOp.shr.eval (BitVec.ofNat 32 (x / 2 ^ 32)) 31#32 = if x < 2 ^ 63 then 0#32 else 1#32 := by
          intro x hx; apply BitVec.eq_of_toNat_eq
          have hx2 : x / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hx)
          simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx2,
            show (31#32).toNat = 31 by decide]
          split
          · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by decide)]; omega)]; rfl
          · rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, show (2 : Nat) ^ 32 * 2 ^ 31 = 2 ^ 63 by decide,
              Nat.div_eq_sub_div (by decide) (by omega), Nat.div_eq_of_lt (by omega)]; rfl
        have hsa_val : s2.frame.slots sa = if a < 2 ^ 63 then 0#32 else 1#32 := by
          simp only [s2, s1, Frame.set_slots, ↓reduceIte, show sa ≠ sb by dsimp [sa, sb]; omega, hahi]
          exact hbit31 a ha
        have hsb_val : s2.frame.slots sb = if b < 2 ^ 63 then 0#32 else 1#32 := by
          simp only [s2, Frame.set_slots, ↓reduceIte, hbhi1]; exact hbit31 b hb
        have halo2 : alo.eval s2.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
          rw [hop_eval alo s2 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k _ _ _ => by simp [s2, s1, Frame.set_slots, show k ≠ sa by dsimp [sa]; omega, show k ≠ sb by dsimp [sb]; omega]), halo]
        have hahi2 : ahi.eval s2.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
          rw [hop_eval ahi s2 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ _ _ => by simp [s2, s1, Frame.set_slots, show k ≠ sa by dsimp [sa]; omega, show k ≠ sb by dsimp [sb]; omega]), hahi]
        obtain ⟨s3, hreach_A, hpres_A, hda3, hmem3, hworld3, hcost3, haxlo3, haxhi3, h1n, h1w⟩ :=
          binWide_sdiv_abs_reaches (ctx := ctx) hnegA (by dsimp [axlo, axhi]; omega)
            (by dsimp [axlo, alloc0]; omega) (by dsimp [axhi, alloc0]; omega)
            (by dsimp [sa, alloc0]; omega) (by dsimp [sa, axlo]; omega) (by dsimp [sa, axhi]; omega)
            (fun m hm => Nat.lt_of_lt_of_le (aloBelow m hm) (by dsimp [alloc0]; omega))
            (fun m hm => Nat.lt_of_lt_of_le (ahiBelow m hm) (by dsimp [alloc0]; omega))
            (fun m hm => ⟨by have := aloBelow m hm; dsimp [axlo]; omega, by have := aloBelow m hm; dsimp [axhi]; omega⟩)
            (fun m hm => ⟨by have := ahiBelow m hm; dsimp [axlo]; omega, by have := ahiBelow m hm; dsimp [axhi]; omega⟩)
            hahi_ne halo2 hahi2 ha hsa_val
        have hblo3 : blo.eval s3.frame = BitVec.ofNat 32 (b % 2 ^ 32) := by
          rw [hop_eval blo s3 bloBelow ⟨rloNot.2.2.1, rhiNot.2.2.1⟩ (fun k _ _ _ => by
            simpa [s2, s1, Frame.set_slots, show k ≠ sb by dsimp [sb]; omega, show k ≠ sa by dsimp [sa]; omega] using
              hpres_A k (by dsimp [alloc0]; omega) (by dsimp [axlo]; omega) (by dsimp [axhi]; omega)), hblo]
        have hbhi3 : bhi.eval s3.frame = BitVec.ofNat 32 (b / 2 ^ 32) := by
          rw [hop_eval bhi s3 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ _ _ => by
            simpa [s2, s1, Frame.set_slots, show k ≠ sb by dsimp [sb]; omega, show k ≠ sa by dsimp [sa]; omega] using
              hpres_A k (by dsimp [alloc0]; omega) (by dsimp [axlo]; omega) (by dsimp [axhi]; omega)), hbhi]
        have hsb3 : s3.frame.slots sb = if b < 2 ^ 63 then 0#32 else 1#32 := by
          rw [hpres_A sb (by dsimp [sb, alloc0]; omega) (by dsimp [sb, axlo]; omega) (by dsimp [sb, axhi]; omega), hsb_val]
        obtain ⟨s4, hreach_B, hpres_B, hda4, hmem4, hworld4, hcost4, hbxlo4, hbxhi4, h2n, h2w⟩ :=
          binWide_sdiv_abs_reaches (ctx := ctx) hnegB (by dsimp [bxlo, bxhi]; omega)
            (by dsimp [bxlo, alloc0] at h1n ⊢; omega) (by dsimp [bxhi, alloc0] at h1n ⊢; omega)
            (by dsimp [sb, alloc0] at h1n ⊢; omega) (by dsimp [sb, bxlo]; omega) (by dsimp [sb, bxhi]; omega)
            (fun m hm => Nat.lt_of_lt_of_le (bloBelow m hm) (by dsimp [alloc0] at h1n ⊢; omega))
            (fun m hm => Nat.lt_of_lt_of_le (bhiBelow m hm) (by dsimp [alloc0] at h1n ⊢; omega))
            (fun m hm => ⟨by have := bloBelow m hm; dsimp [bxlo]; omega, by have := bloBelow m hm; dsimp [bxhi]; omega⟩)
            (fun m hm => ⟨by have := bhiBelow m hm; dsimp [bxlo]; omega, by have := bhiBelow m hm; dsimp [bxhi]; omega⟩)
            hbhi_ne hblo3 hbhi3 hb hsb3
        let ax := if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64
        let bx := if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64
        have hax_lt : ax < 2 ^ 64 := by
          dsimp [ax]; split
          · omega
          · exact Nat.mod_lt _ (by decide)
        have hbx_lt : bx < 2 ^ 64 := by
          dsimp [bx]; split
          · omega
          · exact Nat.mod_lt _ (by decide)
        have hbx_pos : 0 < bx := by
          dsimp [bx]; split
          · omega
          · have : 2 ^ 63 ≤ b := by omega
            rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - b < 2 ^ 64)]; omega
        have haxlo4 : s4.frame.slots axlo = BitVec.ofNat 32 (ax % 2 ^ 32) := by
          rw [hpres_B axlo (by dsimp [axlo, alloc0] at h1n ⊢; omega) (by dsimp [axlo, bxlo]; omega) (by dsimp [axlo, bxhi]; omega), haxlo3]
        have haxhi4 : s4.frame.slots axhi = BitVec.ofNat 32 (ax / 2 ^ 32) := by
          rw [hpres_B axhi (by dsimp [axhi, alloc0] at h1n ⊢; omega) (by dsimp [axhi, bxlo]; omega) (by dsimp [axhi, bxhi]; omega), haxhi3]
        have hdiv_r := udiv64Code_reaches (ctx := ctx) hdiv
          (by dsimp [qlo, alloc0] at h1n h2n ⊢; omega) (by dsimp [qhi, alloc0] at h1n h2n ⊢; omega)
          (by dsimp [remLo, alloc0] at h1n h2n ⊢; omega) (by dsimp [remHi, alloc0] at h1n h2n ⊢; omega)
          (by dsimp [qlo, qhi]; omega) (by dsimp [remLo, remHi]; omega)
          (by dsimp [qlo, remLo]; omega) (by dsimp [qlo, remHi]; omega)
          (by dsimp [qhi, remLo]; omega) (by dsimp [qhi, remHi]; omega)
          ⟨by simp [operandSlots]; dsimp [qlo, axlo]; omega, by simp [operandSlots]; dsimp [qlo, axhi]; omega,
           by simp [operandSlots]; dsimp [qlo, bxlo]; omega, by simp [operandSlots]; dsimp [qlo, bxhi]; omega⟩
          ⟨by simp [operandSlots]; dsimp [qhi, axlo]; omega, by simp [operandSlots]; dsimp [qhi, axhi]; omega,
           by simp [operandSlots]; dsimp [qhi, bxlo]; omega, by simp [operandSlots]; dsimp [qhi, bxhi]; omega⟩
          ⟨by simp [operandSlots]; dsimp [remLo, axlo]; omega, by simp [operandSlots]; dsimp [remLo, axhi]; omega,
           by simp [operandSlots]; dsimp [remLo, bxlo]; omega, by simp [operandSlots]; dsimp [remLo, bxhi]; omega⟩
          ⟨by simp [operandSlots]; dsimp [remHi, axlo]; omega, by simp [operandSlots]; dsimp [remHi, axhi]; omega,
           by simp [operandSlots]; dsimp [remHi, bxlo]; omega, by simp [operandSlots]; dsimp [remHi, bxhi]; omega⟩
          (by simp [operandSlots]; dsimp [axlo, alloc0] at h1n h2n ⊢; omega)
          (by simp [operandSlots]; dsimp [axhi, alloc0] at h1n h2n ⊢; omega)
          (by simp [operandSlots]; dsimp [bxlo, alloc0] at h1n h2n ⊢; omega)
          (by simp [operandSlots]; dsimp [bxhi, alloc0] at h1n h2n ⊢; omega)
          (by dsimp only [Flat.Operand.eval]; exact haxlo4)
          (by dsimp only [Flat.Operand.eval]; exact haxhi4)
          (by dsimp only [Flat.Operand.eval]; exact hbxlo4)
          (by dsimp only [Flat.Operand.eval]; exact hbxhi4)
          hax_lt hbx_lt hbx_pos (st := s4)
        obtain ⟨s5, h3n, h3w, hreach_div, hpres_div, hda5, hmem5, hworld5, hcost5, hqlo, hqhi, hremLo, hremHi⟩ := hdiv_r
        have hsa5 : s5.frame.slots sa = if a < 2 ^ 63 then 0#32 else 1#32 := by
          rw [hpres_div sa (by dsimp [sa, alloc0] at h1n h2n ⊢; omega) (by dsimp [sa, qlo]; omega)
            (by dsimp [sa, qhi]; omega) (by dsimp [sa, remLo]; omega) (by dsimp [sa, remHi]; omega),
            hpres_B sa (by dsimp [sa, alloc0] at h1n ⊢; omega) (by dsimp [sa, bxlo]; omega) (by dsimp [sa, bxhi]; omega),
            hpres_A sa (by dsimp [sa, alloc0]; omega) (by dsimp [sa, axlo]; omega) (by dsimp [sa, axhi]; omega), hsa_val]
        have hsb5 : s5.frame.slots sb = if b < 2 ^ 63 then 0#32 else 1#32 := by
          rw [hpres_div sb (by dsimp [sb, alloc0] at h1n h2n ⊢; omega) (by dsimp [sb, qlo]; omega)
            (by dsimp [sb, qhi]; omega) (by dsimp [sb, remLo]; omega) (by dsimp [sb, remHi]; omega),
            hpres_B sb (by dsimp [sb, alloc0] at h1n ⊢; omega) (by dsimp [sb, bxlo]; omega) (by dsimp [sb, bxhi]; omega), hsb3]
        have hpres5 : ∀ k < alloc.nextSlot, s5.frame.slots k = st.frame.slots k := by
          intro k hk
          rw [hpres_div k (by dsimp [alloc0] at h1n h2n ⊢; omega) (by dsimp [qlo]; omega)
            (by dsimp [qhi]; omega) (by dsimp [remLo]; omega) (by dsimp [remHi]; omega),
            hpres_B k (by dsimp [alloc0] at h1n ⊢; omega) (by dsimp [bxlo]; omega) (by dsimp [bxhi]; omega),
            hpres_A k (by dsimp [alloc0]; omega) (by dsimp [axlo]; omega) (by dsimp [axhi]; omega)]
          simp [s2, s1, Frame.set_slots, show k ≠ sa by dsimp [sa]; omega, show k ≠ sb by dsimp [sb]; omega]
        have hdiv_seq : Reaches ctx (seqs [divCode]) s4 s5 := hreach_div
        have hreach_pre := Reaches.seqs_cons b_sa (Reaches.seqs_cons b_sb (Reaches.seqs_cons hreach_A
          (Reaches.seqs_cons hreach_B hdiv_seq)))
        have hda5' : s5.frame.dataAddr = st.frame.dataAddr := hda5.trans (hda4.trans hda3)
        have hmem5' : s5.mem = st.mem := hmem5.trans (hmem4.trans hmem3)
        have hworld5' : s5.world = st.world := hworld5.trans (hworld4.trans hworld3)
        have hcost5' : s5.cost = st.cost + (alloc3.work - alloc2.work) := by
          rw [hcost5, hcost4, hcost3, h3w]; change st.cost + 64 = st.cost + (alloc2.work + 64 - alloc2.work); omega
        rcases hop with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at hlow
          exact binWide_sdiv_div_reaches hrlo_lt hrhi_lt hrNe ha hb happly hlow h1n h1w h2n h2w h3n (by omega)
            hreach_pre hpres5 hda5' hmem5' hworld5' hcost5' hsa5 hsb5 hqlo hqhi
        · simp only [show (Core.BinOp.mod == Core.BinOp.div) = false by decide, Bool.false_eq_true, ↓reduceIte] at hlow
          exact binWide_sdiv_mod_reaches hrlo_lt hrhi_lt hrNe ha hb happly hlow h1n h1w h2n h2w h3n (by omega)
            hreach_pre hpres5 hda5' hmem5' hworld5' hcost5' hsa5 hremLo hremHi

private theorem binWide_div_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hop : op = .div ∨ op = .mod)
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode op ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op ty a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have hb_ne0 : b ≠ 0 := by
    rcases hty with rfl | rfl
    · simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Core.BinOp.applyNat, Scalar.hasArith, Bool.true_and,
        bne_iff_ne, ne_eq, Scalar.result] at happly
      rcases hop with rfl | rfl <;> simp at happly <;> exact happly.1
    · simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned,
        Core.BinOp.applySigned, bne_iff_ne, ne_eq, Scalar.result] at happly
      rcases hop with rfl | rfl <;> simp at happly
      · intro hb0; subst hb0; apply happly.1.1; simp [Scalar.toInt, Scalar.signed, Scalar.size]
      · intro hb0; subst hb0; apply happly.1; simp [Scalar.toInt, Scalar.signed, Scalar.size]
  rcases hty with rfl | rfl
  · exact binWide_udiv_reaches hop lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow
      ha hb hb_ne0 halo hahi hblo hbhi happly
  · exact binWide_sdiv_reaches hop lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow
      rloNot rhiNot ha hb hb_ne0 halo hahi hblo hbhi happly

/-- Running `binWideCode` computes the 64-bit wide binary operation into `(rlo, rhi)`. -/
public theorem binWideCode_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode op ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op ty a b = some v)
    (hne : op ≠ .eq ∧ op ≠ .ne ∧ op ≠ .lt ∧ op ≠ .le) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  cases op with
  | eq => exact absurd rfl hne.1
  | ne => exact absurd rfl hne.2.1
  | lt => exact absurd rfl hne.2.2.1
  | le => exact absurd rfl hne.2.2.2
  | add => exact binWide_add_reaches (.inl rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | addW => exact binWide_add_reaches (.inr rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | sub => exact binWide_sub_reaches (.inl rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | subW => exact binWide_sub_reaches (.inr rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | mul => exact binWide_mul_reaches (.inl rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | mulW => exact binWide_mul_reaches (.inr rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | mulHi => exact binWide_mulHi_reaches hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | band => exact binWide_bits_reaches (.inl rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | bor => exact binWide_bits_reaches (.inr (.inl rfl)) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | bxor => exact binWide_bits_reaches (.inr (.inr rfl)) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | shl => exact binWide_shl_reaches hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | shr => exact binWide_shr_reaches hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | div => exact binWide_div_reaches (.inl rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly
  | mod => exact binWide_div_reaches (.inr rfl) hty lowered hrlo_lt hrhi_lt hrNe aloBelow ahiBelow bloBelow bhiBelow rloNot rhiNot ha hb halo hahi hblo hbhi happly

end Millipede.Lower.Sim
