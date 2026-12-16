module

public import Millipede.Target.A64.RoundTrip
public import Millipede.Backend.FixedAsmRuns

/-!
# The field of a patched call

`call26_field` says that the four bytes the linker writes for a `call26` relocation are the
encoding of `bl` to the symbol, so the machine fetches that `bl` at a patched call.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend

/-- The field the linker writes for a `call26` relocation is the encoding of `bl` to the symbol's
offset from the field. The word is the pattern of `bl` plus the offset in words, which equals
the pattern bitwise-ored with the offset's 26 bits because their bits are disjoint. -/
theorem call26_field {callee place : Nat} {field : List UInt8}
    (h : Linker.relocField { kind := .call26, target := callee, place, addend := 0 } true =
      .ok field) :
    encodeBytes (.blRel ((callee : Int) - place)) = some field := by
  simp only [Linker.relocField] at h
  split at h
  · rename_i hfit
    cases h
    have hdiv : -(2 : Int) ^ 25 ≤ ((callee : Int) - place) / 4 ∧
        ((callee : Int) - place) / 4 < 2 ^ 25 := by omega
    have hpack : ∀ imm : BitVec 26, packB26 Form.bl.pattern imm = 0x94000000#32 + imm.setWidth 32 := by
      intro imm
      simp only [packB26, Form.pattern]
      symm
      apply BitVec.add_eq_or_of_and_eq_zero
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      by_cases h26 : i < 26
      · have h0 := congrArg (·.getLsbD i) (by decide : (0x94000000#32).extractLsb' 0 26 = 0)
        simp only [BitVec.getLsbD_extractLsb', h26, decide_true, Bool.true_and, Nat.zero_add] at h0
        simp [h0]
      · simp [BitVec.getLsbD_of_ge imm i (by omega)]
    simp only [encodeBytes, encode, scaledField, simmField, show ((callee : Int) - place) % 4 = 0 by omega,
      hdiv, and_self, ite_true, Option.map_some, hpack, Backend.wordBytes_eq_le, Option.some.injEq]
    congr 1
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    simp only [Linker.call26Opcode]
    omega
  · cases h

/-! ## The machine steps of selection's patterns -/

end Millipede.A64
