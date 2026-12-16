module

public import Millipede.Target.RV64.RoundTrip
public import Millipede.Backend.FixedAsmRuns

/-!
# The field of a patched call

`jal_field` says that the four bytes the linker writes for a `jal` relocation are the encoding
of `jal ra` to the symbol, so the machine fetches that `jal` at a patched call.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend

/-- The field the linker writes for a `jal` relocation is the encoding of `jal ra` to the symbol's
offset from the field. Bitwise disjointness turns the bitwise union of shape J into a sum of the
opcode and its four groups of offset bits, and `omega` matches them with the linker's groups. -/
theorem jal_field {callee site : Nat} {field : List UInt8}
    (h : Linker.relocField { kind := .jal, target := callee, place := site, addend := 0 } true =
      .ok field) :
    encodeBytes (.jalRel .ra ((callee : Int) - site)) = some field := by
  simp only [Linker.relocField] at h
  split at h
  · rename_i hfit
    cases h
    have hdiv : -(2 : Int) ^ 19 ≤ ((callee : Int) - site) / 2 ∧
        ((callee : Int) - site) / 2 < 2 ^ 19 := by omega
    have hpat : Form.jal.pattern = 0x6F#32 := rfl
    have hra : Reg.ra.bits = 1#5 := rfl
    -- turn the disjoint bitwise unions of shape J into a sum
    have hpack : ∀ imm : BitVec 20, packJ 0x6F#32 1#5 imm =
        0xEF#32 + place (imm.extractLsb' 11 8) 12 + place (imm.extractLsb' 10 1) 20 +
          place (imm.extractLsb' 0 10) 21 + place (imm.extractLsb' 19 1) 31 := by
      intro imm
      have add_or : ∀ x y : BitVec 32, x &&& y = 0 → x ||| y = x + y :=
        fun x y hzero => (BitVec.add_eq_or_of_and_eq_zero x y hzero).symm
      have hbase : (0x6F#32 ||| place 1#5 7) = (0xEF#12).setWidth 32 := by decide
      have heq : (0xEF#32 : BitVec 32) = (0xEF#12).setWidth 32 := by decide
      simp only [packJ, hbase, heq]
      repeat rw [add_or]
      all_goals
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, place, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
        grind
    simp only [encodeBytes, encode, scaledField, simmField,
      show ((callee : Int) - site) % 2 = 0 by omega, hdiv, and_self, ite_true, Option.map_some,
      hpat, hra, hpack, Backend.wordBytes_eq_le, Option.some.injEq]
    refine congrArg (Bytes.le 4) ?_
    simp only [BitVec.toNat_add, RV64.place, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Linker.jalRaOpcode, Linker.jalImmBits, Int.add_zero]
    -- the offset's bits above bit 0, as a number below `2^20`
    generalize hv : (callee : Int) - site = v at hfit ⊢
    have hm : (v % 2 ^ 21).toNat = 2 * (v / 2 % ((2 ^ 20 : Nat) : Int)).toNat := by omega
    have hlt : (v / 2 % ((2 ^ 20 : Nat) : Int)).toNat < 2 ^ 20 := by omega
    rw [hm]
    generalize (v / 2 % ((2 ^ 20 : Nat) : Int)).toNat = n at hlt ⊢
    -- the four groups of bits, which `omega` reads back one at a time
    have h1 : n / 2 ^ 11 % 2 ^ 8 = 2 * n / 2 ^ 12 % 2 ^ 8 := by omega
    have h2 : n / 2 ^ 10 % 2 ^ 1 = 2 * n / 2 ^ 11 % 2 := by omega
    have h3 : n / 2 ^ 0 % 2 ^ 10 = 2 * n / 2 % 2 ^ 10 := by omega
    have h4 : n / 2 ^ 19 % 2 ^ 1 = 2 * n / 2 ^ 20 % 2 := by omega
    rw [h1, h2, h3, h4]
    generalize 2 * n / 2 ^ 12 % 2 ^ 8 = a at *
    generalize 2 * n / 2 ^ 11 % 2 = b at *
    generalize 2 * n / 2 % 2 ^ 10 = c at *
    generalize 2 * n / 2 ^ 20 % 2 = d at *
    have bounds : a < 2 ^ 8 ∧ b < 2 ∧ c < 2 ^ 10 ∧ d < 2 := by
      subst a b c d; omega
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · cases h

end Millipede.RV64
