module

public import Init

/-!
# Fields of bits

The lemmas that the code a `bitfield` declaration generates is proved with, stated once for every
field. A field of `w` bits at bit `o` of a word `n` holds `bitsAt n o w`. A getter reads it as
`(n >>> o) &&& mask`, which `toNat_getField` turns into `bitsAt`, and a setter writes `v` as
`(n &&& clear) ||| (v <<< o)`, where `clear` has every bit of the word set but the field's. The
setter's own field then reads back `v` by `bitsAt_setField_same`, and every field that does not
overlap it reads back unchanged by `bitsAt_setField_other`, which is the frame fact a program's
proofs cite instead of reasoning about masks and shifts. Each lemma is proved bit by bit with
`Nat.eq_of_testBit_eq`, and the masks of a declaration are checked by `decide` over the bits of the
word.
-/

@[expose] public section

namespace Millipede

/-- The field of `w` bits at bit `o` of `n`. -/
def bitsAt (n o w : Nat) : Nat := n / 2 ^ o % 2 ^ w

/-- Bit `i` of a field is bit `o + i` of the word, below the field's width. -/
theorem testBit_bitsAt (n o w i : Nat) :
    (bitsAt n o w).testBit i = (decide (i < w) && n.testBit (i + o)) := by
  simp [bitsAt, Nat.testBit_div_two_pow]

/-- A number below `2^w` has no bit set from `w` up. -/
theorem testBit_of_lt {v w i : Nat} (hv : v < 2 ^ w) (hi : w ≤ i) : v.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi))

/-- `clear` has bit `i` of an `size`-bit word set exactly when `i` is not in the field of `w`
bits at bit `o`. A declaration checks it of each mask by `decide`. -/
def ClearMask (clear o w size : Nat) : Prop :=
  ∀ i, i < size → clear.testBit i = !(decide (o ≤ i) && decide (i < o + w))

instance (clear o w size : Nat) : Decidable (ClearMask clear o w size) :=
  inferInstanceAs (Decidable (∀ i, i < size → _))

/-- The setter's field reads back the value it wrote. -/
theorem bitsAt_setField_same {n clear v o w size : Nat}
    (hclear : ClearMask clear o w size) (hv : v < 2 ^ w) (hfit : o + w ≤ size) :
    bitsAt ((n &&& clear) ||| (v <<< o)) o w = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bitsAt]
  by_cases hi : i < w
  · simp [hi, hclear (i + o) (by omega)]
    omega
  · simp [hi, testBit_of_lt hv (by omega : w ≤ i)]

/-- A field that does not overlap the setter's reads back unchanged. -/
theorem bitsAt_setField_other {n clear v o w o' w' size : Nat} (hclear : ClearMask clear o w size)
    (hv : v < 2 ^ w) (hfit : o' + w' ≤ size) (hapart : o' + w' ≤ o ∨ o + w ≤ o') :
    bitsAt ((n &&& clear) ||| (v <<< o)) o' w' = bitsAt n o' w' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bitsAt, testBit_bitsAt]
  by_cases hi : i < w'
  · have hbit : (v <<< o).testBit (i + o') = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases ho : o ≤ i + o'
      · simp [testBit_of_lt hv (by omega : w ≤ i + o' - o)]
      · simp [ho]
    simp [hi, hbit, hclear (i + o') (by omega)]
    omega
  · simp [hi]

/-- A getter's word is its field: the word shifted down to the field and masked to its width. -/
theorem toNat_getField (b o m : UInt64) (w : Nat) (ho : o.toNat < 64) (hm : m.toNat = 2 ^ w - 1) :
    ((b >>> o) &&& m).toNat = bitsAt b.toNat o.toNat w := by
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ho, hm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, bitsAt]

/-- A setter's word, as a number: the old word with the field cleared, and the value shifted into
it, which does not reach past the word. -/
theorem toNat_setField (b clear v o : UInt64) (w : Nat) (hv : v.toNat < 2 ^ w)
    (ho : o.toNat < 64) (hfit : o.toNat + w ≤ 64) :
    ((b &&& clear) ||| (v <<< o)).toNat = (b.toNat &&& clear.toNat) ||| (v.toNat <<< o.toNat) := by
  have hlt : v.toNat <<< o.toNat < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc v.toNat * 2 ^ o.toNat < 2 ^ w * 2 ^ o.toNat :=
          Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
      _ = 2 ^ (w + o.toNat) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hlt]

/-- A field is below `2^w`. -/
theorem bitsAt_lt (n o w : Nat) : bitsAt n o w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

/-- A setter's word stays in a word of `size` bits, so a byte's setter writes a byte. -/
theorem setField_lt {n clear v o w size : Nat} (hclear : clear < 2 ^ size) (hv : v < 2 ^ w)
    (hfit : o + w ≤ size) : (n &&& clear) ||| (v <<< o) < 2 ^ size := by
  refine Nat.or_lt_two_pow (Nat.and_lt_two_pow n hclear) ?_
  rw [Nat.shiftLeft_eq]
  calc v * 2 ^ o < 2 ^ w * 2 ^ o := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
    _ = 2 ^ (w + o) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ size := Nat.pow_le_pow_right (by omega) (by omega)

end Millipede
