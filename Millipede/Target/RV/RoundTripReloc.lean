module

public import Millipede.Target.RV.RoundTrip
public import Millipede.Backend.FixedAsmRuns

/-!
# Shared relocation round-trip for RISC-V

`jal_field_with` proves that the four bytes the linker writes for a `jal` relocation are the
encoding of `jal ra` to the symbol, parameterized by `shamt6` and the load/store patterns.
-/

namespace Millipede.RV

open Millipede.Backend

/-- Placing a `w`-bit field at bit position `s` above a value below `2 ^ s` adds `y * 2 ^ s`
without overflowing `s + w` bits. -/
private theorem place_or_toNat {w : Nat} (x : BitVec 32) (y : BitVec w) {s : Nat} (hs : s + w ≤ 32)
    (hx : x.toNat < 2 ^ s) :
    (x ||| place y s).toNat = x.toNat + y.toNat * 2 ^ s ∧
      (x ||| place y s).toNat < 2 ^ (s + w) := by
  have hdisj : x &&& place y s = 0 :=
    BitVec.eq_of_getLsbD_eq fun i hi => by
      by_cases hlt : i < s
      · simp [place, hlt]
      · simp [hi, BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_lt_two_pow (lt :=
              Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : s ≤ i)))]
  have hsum : x.toNat + y.toNat * 2 ^ s < 2 ^ (s + w) := by
    have hmul : (y.toNat + 1) * 2 ^ s ≤ 2 ^ w * 2 ^ s := Nat.mul_le_mul_right _ y.isLt
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm w s] at hmul
    omega
  have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hs
  have hpos := Nat.le_mul_of_pos_right y.toNat (Nat.one_le_two_pow (n := s))
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, BitVec.toNat_add, place, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : y.toNat * 2 ^ s < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : x.toNat + y.toNat * 2 ^ s < 2 ^ 32)]
  exact ⟨rfl, hsum⟩

/-- Packing `jal ra` with a 20-bit immediate expands to the weighted sum of its J-type slices. -/
private theorem packJ_ra_toNat {W : Type} (loadPat storePat : W → BitVec 32) (imm : BitVec 20) :
    (packJ ((Form.jal (W := W)).patternWith loadPat storePat) Reg.ra.bits imm).toNat =
      0xEF + (imm.extractLsb' 11 8).toNat * 2 ^ 12 + (imm.extractLsb' 10 1).toNat * 2 ^ 20 +
        (imm.extractLsb' 0 10).toNat * 2 ^ 21 +
        (imm.extractLsb' 19 1).toNat * 2 ^ 31 := by
  have hjal : (Form.jal (W := W)).patternWith loadPat storePat = 0x0000006F := rfl
  have ⟨h1, hl1⟩ :=
    place_or_toNat (0x0000006F ||| place Reg.ra.bits 7) (imm.extractLsb' 11 8) (s := 12) (by omega)
      (by decide)
  have ⟨h2, hl2⟩ := place_or_toNat _ (imm.extractLsb' 10 1) (s := 20) (by omega) hl1
  have ⟨h3, hl3⟩ := place_or_toNat _ (imm.extractLsb' 0 10) (s := 21) (by omega) hl2
  dsimp only [packJ]
  rw [hjal, (place_or_toNat _ (imm.extractLsb' 19 1) (s := 31) (by omega) hl3).1, h3, h2, h1]
  rfl

/-- The field the linker writes for a `jal` relocation is the encoding of `jal ra` to the symbol's
offset from the field. -/
public theorem jal_field_with {W : Type} (shamt6 : Bool) (loadPat storePat : W → BitVec 32)
    {callee site : Nat} {field : List UInt8}
    (h :
      Linker.relocField { kind := .jal, target := callee, place := site, addend := 0 } true =
        .ok field) :
    encodeBytesWith shamt6 loadPat storePat (.jalRel .ra ((callee : Int) - site)) = some field := by
  simp only [Linker.relocField] at h
  split at h <;> cases h
  rename_i hfit
  simp only [encodeBytesWith, encodeWith, scaledField, simmField,
    show ((callee : Int) - site) % 2 = 0 by omega,
    show -(2 : Int) ^ 19 ≤ ((callee : Int) - site) / 2 ∧ ((callee : Int) - site) / 2 < 2 ^ 19 by
        omega,
    and_self, ite_true, Option.map_some, wordBytes_eq_le, Option.some.injEq,
    packJ_ra_toNat loadPat storePat, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt,
    Nat.shiftRight_eq_div_pow, Linker.jalRaOpcode, Linker.jalImmBits, Int.add_zero]
  congr 1
  generalize hv : (callee : Int) - site = v at hfit ⊢
  have hm : (v % 2 ^ 21).toNat = 2 * (v / 2 % ((2 ^ 20 : Nat) : Int)).toNat := by omega
  generalize (v / 2 % ((2 ^ 20 : Nat) : Int)).toNat = n at hm ⊢
  have mul2_div (k : Nat) : 2 * n / 2 ^ (k + 1) = n / 2 ^ k := by
    rw [Nat.pow_succ', Nat.mul_div_mul_left _ _ (by omega)]
  simp only [hm, Nat.pow_zero, Nat.div_one, Nat.pow_one, mul2_div 19, mul2_div 10, mul2_div 11,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  clear hv hfit hm
  omega

end Millipede.RV
