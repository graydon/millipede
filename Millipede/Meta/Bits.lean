module

public import Millipede.Meta.Data
public import Millipede.Meta.Ops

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

namespace Millipede

/-- The field of `w` bits at bit `o` of `n`. -/
@[expose]
public def bitsAt (n o w : Nat) : Nat :=
  n / 2 ^ o % 2 ^ w

/-- Bit `i` of a field is bit `o + i` of the word, below the field's width. -/
theorem testBit_bitsAt (n o w i : Nat) :
    (bitsAt n o w).testBit i = (decide (i < w) && n.testBit (i + o)) := by
  simp [bitsAt, Nat.testBit_div_two_pow]

/-- A number below `2^w` has no bit set from `w` up. -/
theorem testBit_of_lt {v w i : Nat} (hv : v < 2 ^ w) (hi : w ≤ i) : v.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi))

/-- `clear` has bit `i` of an `size`-bit word set exactly when `i` is not in the field of `w`
bits at bit `o`. A declaration checks it of each mask by `decide`. -/
@[expose]
public def ClearMask (clear o w size : Nat) : Prop :=
  ∀ i, i < size → clear.testBit i = !(decide (o ≤ i) && decide (i < o + w))

public instance (clear o w size : Nat) : Decidable (ClearMask clear o w size) :=
  inferInstanceAs (Decidable (∀ i, i < size → _))

/-- The setter's field reads back the value it wrote. -/
public theorem bitsAt_setField_same {n clear v o w size : Nat} (hclear : ClearMask clear o w size)
    (hv : v < 2 ^ w) (hfit : o + w ≤ size) : bitsAt ((n &&& clear) ||| (v <<< o)) o w = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bitsAt]
  by_cases hi : i < w
  · simp [hi, hclear (i + o) (by omega)]
    omega
  · simp [hi, testBit_of_lt hv (by omega : w ≤ i)]

/-- A field that does not overlap the setter's reads back unchanged. -/
public theorem bitsAt_setField_other {n clear v o w o' w' size : Nat}
    (hclear : ClearMask clear o w size) (hv : v < 2 ^ w) (hfit : o' + w' ≤ size)
    (hapart : o' + w' ≤ o ∨ o + w ≤ o') :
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
public theorem toNat_getField (b o m : UInt64) (w : Nat) (ho : o.toNat < 64)
    (hm : m.toNat = 2 ^ w - 1) : ((b >>> o) &&& m).toNat = bitsAt b.toNat o.toNat w := by
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt ho, hm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, bitsAt]

/-- Bounds ensuring that writing a `w`-bit value `v` at bit offset `o` stays within a 64-bit word.
This is proof-only evidence. -/
public structure FieldWriteBounds (v o : UInt64) (w : Nat) : Prop where
  /-- the written value fits in `w` bits -/
  valLt : v.toNat < 2 ^ w
  /-- the bit offset lies within a 64-bit word -/
  offLt : o.toNat < 64
  /-- the field does not extend past bit 64 -/
  fits : o.toNat + w ≤ 64

/-- A setter's word, as a number: the old word with the field cleared, and the value shifted into
it, which does not reach past the word. -/
public theorem toNat_setField (b clear v o : UInt64) (w : Nat) (bounds : FieldWriteBounds v o w) :
    ((b &&& clear) ||| (v <<< o)).toNat = (b.toNat &&& clear.toNat) ||| (v.toNat <<< o.toNat) := by
  have hv : v.toNat < 2 ^ w := bounds.valLt
  have ho : o.toNat < 64 := bounds.offLt
  have hfit : o.toNat + w ≤ 64 := bounds.fits
  have hlt : v.toNat <<< o.toNat < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc
      v.toNat * 2 ^ o.toNat < 2 ^ w * 2 ^ o.toNat :=
        Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
      _ = 2 ^ (w + o.toNat) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt hlt]

/-- A field is below `2^w`. -/
public theorem bitsAt_lt (n o w : Nat) : bitsAt n o w < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-- A setter's word stays in a word of `size` bits, so a byte's setter writes a byte. -/
public theorem setField_lt {n clear v o w size : Nat} (hclear : clear < 2 ^ size) (hv : v < 2 ^ w)
    (hfit : o + w ≤ size) : (n &&& clear) ||| (v <<< o) < 2 ^ size := by
  refine Nat.or_lt_two_pow (Nat.and_lt_two_pow n hclear) ?_
  rw [Nat.shiftLeft_eq]
  calc
    v * 2 ^ o < 2 ^ w * 2 ^ o := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
    _ = 2 ^ (w + o) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ size := Nat.pow_le_pow_right (by omega) (by omega)

/-! ## Flag sets -/

/-- An enum whose values name the bits of a word: each value's index, which is below 64 and
differs from every other value's. `mp flags` makes the instance from the enum's constructor
order. This is proof-carrying data. -/
public class FlagEnum (E : Type) where
  /-- the bit that names the value -/
  idx : E → Nat
  /-- each bit is in the word -/
  idx_lt : ∀ e, idx e < 64
  /-- two values name two bits -/
  idx_inj : ∀ a b, idx a = idx b → a = b

@[expose] public section

/-- A set of values of the enum `E`, a word with the bit of each value it holds. `E` is a type
index, so a set of one enum is not a set of another. This is data. -/
structure Flags (E : Type) where
  /-- the word, with the bit `FlagEnum.idx e` set for each `e` in the set -/
  bits : UInt64
  deriving DecidableEq

end

/-- A flag set is laid out as the structure of its word, whatever its enum. -/
public instance {E : Type} : Data (Flags E) where
  ty := Core.Ty.struct (Core.TyList.ofList [Data.ty UInt64]) false
  toVal s := Core.Val.agg [Data.toVal s.bits]

/-- The encoding of a flag set, which the proofs of `f.denote_eq` rewrite with. -/
@[simp]
public theorem Flags.toVal_eq {E : Type} (s : Flags E) :
    Data.toVal s = Core.Val.agg [Data.toVal s.bits] :=
  (rfl)

namespace Flags

variable {E : Type} [FlagEnum E]

/-- The set as a predicate: whether it holds `e`, which the contracts of a set's functions state. -/
@[expose]
public def model (s : Flags E) (e : E) : Bool :=
  s.bits.toNat.testBit (FlagEnum.idx e)

/-- The bit of `e` is bit `i` exactly when `e` has index `i`. -/
theorem idx_eq_iff (e y : E) : FlagEnum.idx e = FlagEnum.idx y ↔ y = e :=
  ⟨fun h => (FlagEnum.idx_inj _ _ h).symm, fun h => congrArg FlagEnum.idx h.symm⟩

/-- The empty set, `⟨0⟩`, holds nothing. -/
public theorem model_zero (y : E) : model (⟨0⟩ : Flags E) y = false := by simp [model]

/-- The set of the bit of `e` holds `e` alone. -/
public theorem model_single [DecidableEq E] (e : E) (m : UInt64) (hm : m.toNat = 2 ^ FlagEnum.idx e)
    (y : E) : model (⟨m⟩ : Flags E) y = decide (y = e) := by
  simp [model, hm, Nat.testBit_two_pow, idx_eq_iff]

/-- Setting the bit of `e` adds `e`. -/
public theorem model_insert [DecidableEq E] (s : Flags E) {e : E} {m : UInt64}
    (hm : m.toNat = 2 ^ FlagEnum.idx e) (y : E) :
    model (⟨s.bits ||| m⟩ : Flags E) y = (s.model y || decide (y = e)) := by
  simp [model, hm, Nat.testBit_two_pow, idx_eq_iff]

/-- Clearing the bit of `e` removes `e`. -/
public theorem model_erase [DecidableEq E] (s : Flags E) {e : E} {m : UInt64}
    (hm : ∀ i, i < 64 → m.toNat.testBit i = !decide (i = FlagEnum.idx e)) (y : E) :
    model (⟨s.bits &&& m⟩ : Flags E) y = (s.model y && !decide (y = e)) := by
  simp [model, hm _ (FlagEnum.idx_lt y), idx_eq_iff, eq_comm]

/-- Testing the bit of `e` tells whether the set holds `e`. -/
public theorem contains_eq (s : Flags E) (e : E) (m : UInt64) (hm : m.toNat = 2 ^ FlagEnum.idx e) :
    (s.bits &&& m != 0) = s.model e := by
  -- the word and the mask share at most the bit of `e`, which is set exactly when `e` is held
  have hbits :
    ∀ i,
      (s.bits &&& m).toNat.testBit i =
        (decide (i = FlagEnum.idx e) && s.bits.toNat.testBit (FlagEnum.idx e)) := by
    intro i
    by_cases hi : i = FlagEnum.idx e <;> simp [hm, hi, eq_comm]
  unfold model
  cases hbit : s.bits.toNat.testBit (FlagEnum.idx e)
  · have hzero : s.bits &&& m = 0 :=
      UInt64.toNat_inj.mp
        (Nat.eq_of_testBit_eq fun i => by
          rw [hbits]
          simp [hbit])
    simp [hzero]
  · have hne : s.bits &&& m ≠ 0 := fun h => by
      have := hbits (FlagEnum.idx e)
      simp [h, hbit] at this
    simp [hne]

/-- The union holds what either set holds. -/
public theorem model_union (a b : Flags E) (y : E) :
    model (⟨a.bits ||| b.bits⟩ : Flags E) y = (a.model y || b.model y) := by simp [model]

/-- The intersection holds what both sets hold. -/
public theorem model_inter (a b : Flags E) (y : E) :
    model (⟨a.bits &&& b.bits⟩ : Flags E) y = (a.model y && b.model y) := by simp [model]

end Flags

/-! ## Tables -/

/-- The array of `f 0`, …, `f (n - 1)`, built by structural recursion so that the kernel evaluates
it, which `mp table` checks its table against. -/
@[expose]
public def Arr.ofFn {α : Type} {n : Nat} (f : Nat → α) : Arr α n :=
  ⟨((List.range n).map f).toArray, by simp⟩

/-- Element `i` of `Arr.ofFn f` is `f i`. -/
@[simp]
public theorem Arr.getElem_ofFn {α : Type} {n : Nat} (f : Nat → α) (i : Nat) (h : i < n) :
    (Arr.ofFn f : Arr α n)[i] = f i := by simp [Arr.ofFn]

end Millipede
