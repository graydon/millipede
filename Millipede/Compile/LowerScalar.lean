module

public import Millipede.Compile.Lower
public import Millipede.Compile.FlatSem
public import Millipede.Core.Sem

/-!
# The scalar operations of lower

On a 64-bit target the Flat code that `lower` emits for a Core binary operation computes it:
`binWord_correct` gives the word that the operation and its mask leave, and `exec_binCode`
says that `binCode` puts that word in its destination slot.
-/

namespace Millipede.Lower

open Millipede.Core

/-- The number of a scalar value, and 0 for any other value. -/
@[expose]
public def valNumber : Val → Nat
  | .scalar _ n => n
  | _ => 0

/-- The type of a binary operation's result: `Bool` for a comparison, else the operands'. -/
@[expose]
public def binResult (op : Core.BinOp) (ty : Scalar) : Scalar :=
  match op with
  | .eq | .ne | .lt | .le => .bool
  | _ => ty

/-- The word that `canonOf` leaves from a word whose low bytes are a scalar's:
the word itself, masked for a narrow unsigned type, or sign-extended for a narrow signed one. -/
private def canonWord (width : Width) (s : Scalar) (x : BitVec width.bits) : BitVec width.bits :=
  if s.bytes width < width.bytes then
    if s.signed then
      let k := width.bits - 8 * s.bytes width
      Flat.BinOp.eval .sar (Flat.BinOp.eval .shl x (BitVec.ofNat width.bits k))
        (BitVec.ofNat width.bits k)
    else x &&& BitVec.ofNat width.bits (2 ^ (8 * s.bytes width) - 1)
  else x

/-- The word that the Flat code of a binary operation leaves: the operation, then its mask or
sign extension. -/
public def binWord (width : Width) (op : Core.BinOp) (ty : Scalar) (a b : BitVec width.bits) :
    BitVec width.bits :=
  match binOpOf width op ty with
  | (fop, none) => fop.eval a b
  | (fop, some m) =>
    if ty.signed then canonWord width ty (fop.eval a b)
    else fop.eval a b &&& BitVec.ofNat width.bits m

/-- Every single-word scalar fits in a machine word. -/
public theorem scalar_size_le {width : Width} {ty : Scalar} (small : ty.bytes width ≤ width.bytes) :
    ty.size width ≤ 2 ^ width.bits := by
  rcases width.valid with hw | hw <;> cases ty <;>
    simp [Scalar.size, Scalar.bytes, Width.bytes, hw] at small ⊢ <;>
    omega

/-- Two numbers below `2 ^ w` are equal exactly when their words are. -/
public theorem ofNat_eq_iff {w : Nat} (a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    BitVec.ofNat w a = BitVec.ofNat w b ↔ a = b :=
  ⟨fun h => by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat h,
    congrArg _⟩

/-- A word is its number modulo `2 ^ w`. -/
private theorem ofNat_mod {w : Nat} (x : Nat) : BitVec.ofNat w (x % 2 ^ w) = BitVec.ofNat w x :=
  BitVec.eq_of_toNat_eq (by simp)

/-- Masking a word with `2 ^ k - 1` takes its number modulo `2 ^ k`. -/
public theorem mask_ofNat {w : Nat} (x k : Nat) (hk : k ≤ w) :
    BitVec.ofNat w x &&& BitVec.ofNat w (2 ^ k - 1) = BitVec.ofNat w (x % 2 ^ k) := by
  have hp : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
  have hkpos := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hkpos) hp)]

/-- Subtracting words wraps: it is the number plus `2 ^ w` minus the subtrahend. -/
public theorem ofNat_sub {w : Nat} (a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a + 2 ^ w - b) :=
  BitVec.eq_of_toNat_eq
    (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      by_cases h : b ≤ a
      · rw [show 2 ^ w - b + a = (a - b) + 2 ^ w by omega, Nat.add_mod_right,
          show a + 2 ^ w - b = (a - b) + 2 ^ w by omega, Nat.add_mod_right]
      · rw [show 2 ^ w - b + a = a + 2 ^ w - b by omega])

/-- Shifting a word left is shifting its number left, modulo the word. -/
private theorem ofNat_shiftLeft {w : Nat} (a b : Nat) :
    BitVec.ofNat w a <<< b = BitVec.ofNat w (a <<< b) :=
  BitVec.eq_of_toNat_eq (by simp [Nat.shiftLeft_eq, Nat.mod_mul_mod])

/-- Shifting a word right is shifting its number right. -/
private theorem ofNat_shiftRight {w : Nat} (a b : Nat) (ha : a < 2 ^ w) :
    BitVec.ofNat w a >>> b = BitVec.ofNat w (a >>> b) :=
  BitVec.eq_of_toNat_eq
    (by
      simp [Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)])

/-- Dividing words divides their numbers. -/
private theorem ofNat_div {w : Nat} (a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    BitVec.ofNat w a / BitVec.ofNat w b = BitVec.ofNat w (a / b) :=
  BitVec.eq_of_toNat_eq
    (by
      simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)])

/-- The remainder of words is the remainder of their numbers. -/
private theorem ofNat_umod {w : Nat} (a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    BitVec.ofNat w a % BitVec.ofNat w b = BitVec.ofNat w (a % b) :=
  BitVec.eq_of_toNat_eq
    (by
      simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)])

/-! ## Signed words -/

/-- The integer a word stands for is the integer its full-word signed number stands for. -/
private theorem toInt_ofNat_full {width : Width} {ty : Scalar}
    (hty : ty = .i64 ∧ width.bits = 64 ∨ ty = .i32 ∧ width.bits = 32) (a : Nat)
    (ha : a < 2 ^ width.bits) : (BitVec.ofNat width.bits a).toInt = Scalar.toInt width ty a := by
  rw [BitVec.toInt_eq_toNat_cond, Scalar.toInt]
  rcases hty with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;>
    simp only [BitVec.toNat_ofNat, hw, Nat.mod_eq_of_lt (by simpa [hw] using ha), Scalar.signed,
      Scalar.size, Bool.true_and, Nat.reducePow]
  · by_cases h : 2 ^ 64 ≤ 2 * a <;> simp [h] <;> omega
  · by_cases h : 2 ^ 32 ≤ 2 * a <;> simp [h] <;> omega

/-- The word of the full-word signed number that holds an integer is the integer modulo the word. -/
private theorem ofNat_ofInt_full {width : Width} {ty : Scalar}
    (hty : ty = .i64 ∧ width.bits = 64 ∨ ty = .i32 ∧ width.bits = 32) (i : Int) :
    BitVec.ofNat width.bits (Scalar.ofInt width ty i) = BitVec.ofInt width.bits i :=
  BitVec.eq_of_toNat_eq
    (by
      rcases hty with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;>
        simp only [Scalar.ofInt, Scalar.size, hw, BitVec.toNat_ofNat, BitVec.toNat_ofInt] <;>
        omega)

/-- The word of a full-word signed number is the integer it stands for, modulo the word. -/
private theorem ofNat_eq_ofInt_full {width : Width} {ty : Scalar}
    (hty : ty = .i64 ∧ width.bits = 64 ∨ ty = .i32 ∧ width.bits = 32) (a : Nat)
    (ha : a < 2 ^ width.bits) :
    BitVec.ofNat width.bits a = BitVec.ofInt width.bits (Scalar.toInt width ty a) := by
  rw [← toInt_ofNat_full hty a ha, BitVec.ofInt_toInt]

/-! ## Signed 32-bit words -/

/-- Shifting a 64-bit word left by 32 and back arithmetically gives the `Int32` word of its low
32 bits. -/
private theorem sext_word (w : BitVec 64) :
    (w <<< 32).sshiftRight 32 = BitVec.ofNat 64 (Scalar.word .w64 .i32 (w.toNat % 2 ^ 32)) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have := w.isLt
  have h64 : Width.w64.bits = 64 := rfl
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Scalar.word, h64,
    Int.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]
  split <;> split <;> split <;> omega

/-- `canonWord` sign-extends an `Int32` from its low 32 bits on 64-bit. -/
private theorem canonWord_i32 (w : BitVec 64) :
    canonWord .w64 .i32 w = BitVec.ofNat 64 (Scalar.word .w64 .i32 (w.toNat % 2 ^ 32)) := by
  rw [← sext_word]
  rfl

/-- The Flat code of `canonOf` on a 64-bit target sign-extends an `Int32` from its low 32 bits. -/
public theorem sext_eval (w : BitVec 64) :
    Flat.BinOp.sar.eval (Flat.BinOp.shl.eval w (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32) =
      BitVec.ofNat 64 (Scalar.word .w64 .i32 (w.toNat % 2 ^ 32)) :=
  canonWord_i32 w

/-- The 64-bit word of a scalar's number is the integer it stands for, modulo the word. -/
private theorem ofNat_word64 (s : Scalar) (n : Nat) :
    BitVec.ofNat 64 (s.word .w64 n) = BitVec.ofInt 64 (s.toInt .w64 n) :=
  BitVec.eq_of_toNat_eq
    (by
      have := Scalar.word_emod64 .w64 s n
      simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega)

/-- The integer an `Int32`'s number stands for. -/
private theorem toInt_i32 (w : Width) (a : Nat) :
    Scalar.toInt w .i32 a = if a < 2 ^ 31 then (a : Int) else a - 2 ^ 32 := by
  simp only [Scalar.toInt, Scalar.signed, Bool.true_and, Scalar.size, Nat.reducePow]
  by_cases h : a < 2 ^ 31
  · simp [show ¬2 ^ 32 ≤ 2 * a by omega, h]
  · simp [show 2 ^ 32 ≤ 2 * a by omega, h]

/-- The integer an `Int32`'s 64-bit word stands for is the integer its number stands for. -/
private theorem toInt_word_i32 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 64 (Scalar.word .w64 .i32 a)).toInt = Scalar.toInt .w64 .i32 a := by
  have h64 : Width.w64.bits = 64 := rfl
  rw [BitVec.toInt_eq_toNat_cond, toInt_i32]
  simp only [BitVec.toNat_ofNat, Scalar.word, h64]
  split <;> split <;> omega

/-- The low 32 bits of a word's number. -/
private theorem toNat_mod32 (w : BitVec 64) : w.toNat % 2 ^ 32 = (w.toInt % 2 ^ 32).toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := w.isLt
  split <;> omega

private theorem word_i32_mod {a : Nat} (ha : a < 2 ^ 32) :
    Scalar.word .w64 .i32 a % 2 ^ 32 = a := by
  have h64 : Width.w64.bits = 64 := rfl
  simp only [Scalar.word, h64]
  split <;> omega

private theorem word_i32_lt {a : Nat} (ha : a < 2 ^ 32) : Scalar.word .w64 .i32 a < 2 ^ 64 := by
  have h64 : Width.w64.bits = 64 := rfl
  simp only [Scalar.word, h64]
  split <;> omega

private theorem word_i32_ne_zero {b : Nat} (hb : b < 2 ^ 32) (hb0 : b ≠ 0) :
    BitVec.ofNat 64 (Scalar.word .w64 .i32 b) ≠ 0 := fun hz => by
  have h64 : Width.w64.bits = 64 := rfl
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_i32_lt hb)] at h
  simp only [Scalar.word, h64] at h
  split at h <;> simp at h
  omega

private theorem word_i32_mod64 {b : Nat} (hb : b < 32) :
    (BitVec.ofNat 64 (Scalar.word .w64 .i32 b)).toNat % 64 = b := by
  have h64 : Width.w64.bits = 64 := rfl
  have lb : b < 2 ^ 32 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_i32_lt lb)]
  simp only [Scalar.word, h64]
  split <;> omega

/-- Inputs for a binary operation on any single-word scalar type. This is data. -/
public structure ScalarBinCase where
  /-- the Core binary operator -/
  op : Core.BinOp
  /-- the operand scalar type -/
  ty : Scalar
  /-- the left operand's natural number -/
  lhs : Nat
  /-- the right operand's natural number -/
  rhs : Nat
  /-- the Core result value -/
  result : Val

/-- Both operands of a binary operation lie below the scalar type's modulus. This is proof-only
evidence. -/
public structure OperandBounds (width : Width) (ty : Scalar) (bin : ScalarBinCase) : Prop where
  /-- the left operand lies below the scalar's modulus -/
  lhsLt : bin.lhs < ty.size width
  /-- the right operand lies below the scalar's modulus -/
  rhsLt : bin.rhs < ty.size width

/-- Side conditions for a single-word binary operation that is not 32-bit signed on 64-bit. This
is proof-only evidence. -/
private structure ScalarBinBounds (width : Width) (bin : ScalarBinCase) : Prop extends
    OperandBounds width bin.ty bin where
  /-- the type is not `Int32` on a 64-bit target -/
  notNarrowSigned : ¬(bin.ty = .i32 ∧ width.bits = 64)
  /-- the scalar fits in one machine word -/
  fitsWord : bin.ty.bytes width ≤ width.bytes

/-- Signed 32-bit addition, subtraction, and multiplication on 64-bit words match Core. -/
private theorem binWord_i32_arith (bin : ScalarBinCase)
    (hop : bin.op = .add ∨ bin.op = .sub ∨ bin.op = .mul)
    (h : bin.op.applySigned .w64 .i32 bin.lhs bin.rhs = some bin.result) :
    binWord .w64 bin.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) =
      BitVec.ofNat Width.w64.bits ((binResult bin.op .i32).word .w64 (valNumber bin.result)) := by
  have h64 : Width.w64.bits = 64 := rfl
  have h_ofNat :
    ∀ (s : Scalar) (n : Nat),
      BitVec.ofNat Width.w64.bits (s.word .w64 n) = BitVec.ofInt Width.w64.bits (s.toInt .w64 n) :=
    ofNat_word64
  rcases hop with hop | hop | hop
  all_goals
    rw [hop] at h ⊢
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    rotate_left
    · cases h
    rename_i hc
    rw [← Option.some.inj h]
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval]
    rw [h_ofNat, h_ofNat, h_ofNat, Scalar.toInt_ofInt hc]
  · exact (BitVec.ofInt_add _ _).symm
  · exact BitVec.eq_of_toInt_eq (by simp [h64, BitVec.toInt_sub, BitVec.toInt_ofInt])
  · exact (BitVec.ofInt_mul _ _).symm

/-- Signed division, remainder, and arithmetic right shift on sign-extended 64-bit `Int32` words. -/
private theorem binWord_i32_divModShr (bin : ScalarBinCase) (bounds : OperandBounds .w64 .i32 bin)
    (hop : bin.op = .div ∨ bin.op = .mod ∨ bin.op = .shr)
    (h : bin.op.applySigned .w64 .i32 bin.lhs bin.rhs = some bin.result) :
    binWord .w64 bin.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) =
      BitVec.ofNat Width.w64.bits ((binResult bin.op .i32).word .w64 (valNumber bin.result)) := by
  have h64 : Width.w64.bits = 64 := rfl
  have hb64 : Width.bytes .w64 = 8 := rfl
  have hlt48 : (4 < 8) ↔ True := by decide
  have hsgn : Scalar.i32.signed = true := rfl
  have hcw :
    ∀ w : BitVec Width.w64.bits,
      canonWord .w64 .i32 w =
        BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 (w.toNat % 2 ^ 32)) :=
    canonWord_i32
  have h_toNat_mod32 : ∀ w : BitVec Width.w64.bits, w.toNat % 2 ^ 32 = (w.toInt % 2 ^ 32).toNat :=
    toNat_mod32
  have ha : bin.lhs < 2 ^ 32 := bounds.lhsLt
  have hb : bin.rhs < 2 ^ 32 := bounds.rhsLt
  have xa :
    (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs)).toInt =
      Scalar.toInt .w64 .i32 bin.lhs :=
    toInt_word_i32 bin.lhs ha
  have xb :
    (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)).toInt =
      Scalar.toInt .w64 .i32 bin.rhs :=
    toInt_word_i32 bin.rhs hb
  have y0 : Scalar.toInt .w64 .i32 bin.rhs ≠ 0 → bin.rhs ≠ 0 := fun hne hz => by
    rw [hz] at hne
    simp [toInt_i32] at hne
  have hite {f : BitVec Width.w64.bits → BitVec Width.w64.bits → BitVec Width.w64.bits}
    (hb0 : bin.rhs ≠ 0) :
    (if BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs) = 0 then 0
      else
        f (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
          (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs))) =
      f (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) :=
    ite_eq_right (word_i32_ne_zero hb hb0)
  rcases hop with hop | hop | hop
  all_goals
    rw [hop] at h ⊢
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    rotate_left
    · cases h
    rename_i hc
    rw [← Option.some.inj h]
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, hsgn, Scalar.bytes, hb64,
      hlt48, ↓reduceIte]
    rw [hcw]
    simp only [Scalar.ofInt, Scalar.size, Nat.reducePow]
    congr 2
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    rw [hite (f := BitVec.sdiv) (y0 hc.1), h_toNat_mod32, BitVec.toInt_sdiv, xa, xb]
    simp only [h64, Nat.reducePow, Int.bmod_def]
    split <;> omega
  · simp only [bne_iff_ne, ne_eq] at hc
    rw [hite (f := BitVec.srem) (y0 hc), h_toNat_mod32, BitVec.toInt_srem, xa, xb]
    rfl
  · have hsh :
      (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)).toNat % Width.w64.bits =
        bin.rhs :=
      word_i32_mod64 (by simpa [Scalar.shiftBits] using of_decide_eq_true hc)
    rw [hsh, h_toNat_mod32, BitVec.toInt_sshiftRight, xa]
    rfl

/-- On a 64-bit target the Flat code of a signed operation on two `Int32` words leaves the word of
the Core result. -/
private theorem binWord_i32_signed (bin : ScalarBinCase) (bounds : OperandBounds .w64 .i32 bin)
    (hs : bin.op.isSigned = true)
    (h : bin.op.applySigned .w64 .i32 bin.lhs bin.rhs = some bin.result) :
    binWord .w64 bin.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) =
      BitVec.ofNat Width.w64.bits ((binResult bin.op .i32).word .w64 (valNumber bin.result)) := by
  have h64 : Width.w64.bits = 64 := rfl
  have ha : bin.lhs < 2 ^ 32 := bounds.lhsLt
  have hb : bin.rhs < 2 ^ 32 := bounds.rhsLt
  cases hop : bin.op <;> simp only [hop, BinOp.isSigned] at hs <;> try cases hs
  case add =>
    rw [← hop]
    exact binWord_i32_arith bin (.inl hop) h
  case sub =>
    rw [← hop]
    exact binWord_i32_arith bin (.inr (.inl hop)) h
  case mul =>
    rw [← hop]
    exact binWord_i32_arith bin (.inr (.inr hop)) h
  case div =>
    rw [← hop]
    exact binWord_i32_divModShr bin bounds (.inl hop) h
  case mod =>
    rw [← hop]
    exact binWord_i32_divModShr bin bounds (.inr (.inl hop)) h
  case shr =>
    rw [← hop]
    exact binWord_i32_divModShr bin bounds (.inr (.inr hop)) h
  case lt | le =>
    rw [hop] at h
    have xa :
      (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs)).toInt =
        Scalar.toInt .w64 .i32 bin.lhs :=
      toInt_word_i32 bin.lhs ha
    have xb :
      (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)).toInt =
        Scalar.toInt .w64 .i32 bin.rhs :=
      toInt_word_i32 bin.rhs hb
    simp only [BinOp.applySigned, Option.some.injEq] at h
    rw [← h]
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed, ↓reduceIte,
      ne_eq, reduceCtorEq, not_false_eq_true, Scalar.word_of_ne]
    split <;> rename_i hc <;> (try rw [BitVec.slt_iff_toInt_lt, xa, xb] at hc) <;>
      (try rw [BitVec.sle_iff_toInt_le, xa, xb] at hc) <;>
      simp [hc] <;>
      exact BitVec.eq_of_toNat_eq (by simp [h64])

/-- On a 64-bit target the Flat code of `eq` or `ne` on two `Int32` words leaves the word of the
Core result. -/
private theorem binWord_i32_eq (bin : ScalarBinCase) (bounds : OperandBounds .w64 .i32 bin)
    (he : bin.op = .eq ∨ bin.op = .ne)
    (h : bin.op.applyNat .w64 .i32 bin.lhs bin.rhs = some bin.result) :
    binWord .w64 bin.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) =
      BitVec.ofNat Width.w64.bits ((binResult bin.op .i32).word .w64 (valNumber bin.result)) := by
  have h64 : Width.w64.bits = 64 := rfl
  have la := word_i32_lt bounds.lhsLt
  have lb := word_i32_lt bounds.rhsLt
  have hne :
    (Scalar.word .w64 .i32 bin.lhs = Scalar.word .w64 .i32 bin.rhs) ↔ bin.lhs = bin.rhs := by
    have ha : bin.lhs < 2 ^ 32 := bounds.lhsLt
    have hb : bin.rhs < 2 ^ 32 := bounds.rhsLt
    simp only [Scalar.word, h64]
    split <;> split <;> omega
  have heq :
    (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs) =
        BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) ↔
      bin.lhs = bin.rhs :=
    (ofNat_eq_iff (w := 64) _ _ la lb).trans hne
  rcases he with he | he <;>
    ( rw [he] at h ⊢
      simp only [BinOp.applyNat, Option.some.injEq] at h
      rw [← h]
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, ne_eq, reduceCtorEq,
        not_false_eq_true, Scalar.word_of_ne]
      by_cases hab : bin.lhs = bin.rhs)
  all_goals
    first
    | ( rw [hab]
        simp)
    | ( have hc :
          ¬(BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs) =
              BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) :=
          mt heq.mp hab
        simp [hab, hc])

private theorem canonWord_i32_and (w : BitVec Width.w64.bits) :
    canonWord .w64 .i32 (w &&& BitVec.ofNat Width.w64.bits (2 ^ 32 - 1)) =
      BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 (w.toNat % 2 ^ 32)) := by
  have hcw :
    canonWord .w64 .i32 (w &&& BitVec.ofNat Width.w64.bits (2 ^ 32 - 1)) =
      BitVec.ofNat Width.w64.bits
        (Scalar.word .w64 .i32 ((w &&& BitVec.ofNat Width.w64.bits (2 ^ 32 - 1)).toNat % 2 ^ 32)) :=
    canonWord_i32 _
  rw [hcw]
  congr 2
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (2 ^ 32 - 1) % 2 ^ Width.w64.bits = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]

/-- Bitwise operations on sign-extended 64-bit `Int32` words match Core. -/
private theorem binWord_i32_bits (bin : ScalarBinCase) (bounds : OperandBounds .w64 .i32 bin)
    (hop : bin.op = .band ∨ bin.op = .bor ∨ bin.op = .bxor)
    (h : bin.op.applyNat .w64 .i32 bin.lhs bin.rhs = some bin.result) :
    binWord .w64 bin.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) =
      BitVec.ofNat Width.w64.bits ((binResult bin.op .i32).word .w64 (valNumber bin.result)) := by
  have h64 : Width.w64.bits = 64 := rfl
  have wa := word_i32_mod bounds.lhsLt
  have wb := word_i32_mod bounds.rhsLt
  have la := word_i32_lt bounds.lhsLt
  have lb := word_i32_lt bounds.rhsLt
  rcases hop with hop | hop | hop <;>
    ( rw [hop] at h ⊢
      simp only [BinOp.applyNat, Scalar.result, Scalar.hasBits, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed,
        Scalar.bytes, Width.bytes, h64, ↓reduceIte, show (4 : Nat) < 8 from by decide]
      rw [show
          ∀ w : BitVec Width.w64.bits,
            canonWord .w64 .i32 w =
              BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 (w.toNat % 2 ^ 32))
          from canonWord_i32]
      refine congrArg (fun n => BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 n)) ?_)
  · rw [BitVec.toNat_and, Nat.and_mod_two_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
      Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb, wa, wb]
  · rw [BitVec.toNat_or, Nat.or_mod_two_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
      Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb, wa, wb]
  · rw [BitVec.toNat_xor, Nat.xor_mod_two_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
      Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb, wa, wb]

/-- Left shift and wrapping arithmetic on `Int32` on a 64-bit target. -/
private theorem binWord_i32_wrap (bin : ScalarBinCase) (bounds : OperandBounds .w64 .i32 bin)
    (hop : bin.op = .shl ∨ bin.op = .addW ∨ bin.op = .subW ∨ bin.op = .mulW)
    (h : bin.op.applyNat .w64 .i32 bin.lhs bin.rhs = some bin.result) :
    binWord .w64 bin.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) =
      BitVec.ofNat Width.w64.bits ((binResult bin.op .i32).word .w64 (valNumber bin.result)) := by
  have h64 : Width.w64.bits = 64 := rfl
  have wa := word_i32_mod bounds.lhsLt
  have wb := word_i32_mod bounds.rhsLt
  have la := word_i32_lt bounds.lhsLt
  have lb := word_i32_lt bounds.rhsLt
  have size : Scalar.size .w64 .i32 = 2 ^ 32 := rfl
  rcases hop with hop | hop | hop | hop <;>
    ( rw [hop] at h ⊢
      simp only [BinOp.applyNat, Scalar.result, Scalar.hasWrap, ↓reduceIte, Option.some.injEq,
        Bool.true_and] at h)
  case' inl =>
    split at h
    rotate_left
    · cases h
    simp only [Option.some.injEq] at h
  all_goals
    obtain ⟨n, hn, hres⟩ : ∃ n, _ = n ∧ Val.scalar .i32 n = bin.result := ⟨_, rfl, h⟩
    rw [← hres]
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed, Scalar.bytes,
      Width.bytes, h64, ↓reduceIte, show (4 : Nat) < 8 from by decide]
    try rw [canonWord_i32_and]
    try
      rw [show
          ∀ w : BitVec Width.w64.bits,
            canonWord .w64 .i32 w =
              BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 (w.toNat % 2 ^ 32))
          from canonWord_i32]
    refine congrArg (fun m => BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 m)) ?_
    rw [← hn]
  · have hmod64 :
      (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)).toNat % 64 = bin.rhs :=
      word_i32_mod64 (by simpa [Scalar.shiftBits] using of_decide_eq_true ‹_›)
    rw [size, hmod64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt la,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, wa,
      Nat.mul_mod_mod]
  · rw [size, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, wa, wb]
  · clear bounds
    rw [size, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb]
    simp only [Nat.reducePow] at wa wb la lb ⊢
    omega
  · rw [size, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, wa, wb]

/-- On a 64-bit target the Flat code of an operation on two `Int32` words leaves the word of
the Core result. -/
private theorem binWord_i32 (bin : ScalarBinCase) (bounds : OperandBounds .w64 .i32 bin)
    (h : bin.op.apply .w64 .i32 bin.lhs bin.rhs = some bin.result) :
    binWord .w64 bin.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.lhs))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 bin.rhs)) =
      BitVec.ofNat Width.w64.bits ((binResult bin.op .i32).word .w64 (valNumber bin.result)) := by
  by_cases hs : bin.op.isSigned = true
  · simp only [BinOp.apply, hs, Scalar.signed, Bool.and_self, ↓reduceIte] at h
    exact binWord_i32_signed bin bounds hs h
  simp only [BinOp.apply, Bool.eq_false_iff.mpr hs, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte] at h
  cases hop : bin.op <;> simp only [hop, BinOp.isSigned] at hs <;> try exact absurd trivial hs
  case eq =>
    rw [← hop]
    exact binWord_i32_eq bin bounds (Or.inl hop) h
  case ne =>
    rw [← hop]
    exact binWord_i32_eq bin bounds (Or.inr hop) h
  case band =>
    rw [← hop]
    exact binWord_i32_bits bin bounds (.inl hop) h
  case bor =>
    rw [← hop]
    exact binWord_i32_bits bin bounds (.inr (.inl hop)) h
  case bxor =>
    rw [← hop]
    exact binWord_i32_bits bin bounds (.inr (.inr hop)) h
  case shl =>
    rw [← hop]
    exact binWord_i32_wrap bin bounds (.inl hop) h
  case addW =>
    rw [← hop]
    exact binWord_i32_wrap bin bounds (.inr (.inl hop)) h
  case subW =>
    rw [← hop]
    exact binWord_i32_wrap bin bounds (.inr (.inr (.inl hop))) h
  case mulW =>
    rw [← hop]
    exact binWord_i32_wrap bin bounds (.inr (.inr (.inr hop))) h
  case mulHi => simp [hop, BinOp.applyNat, Scalar.result] at h

/-- On any full-word or unsigned type the Flat code of a binary operation is the operation, then
its mask. -/
private theorem binWord_of_ne {width : Width} {op : Core.BinOp} {ty : Scalar}
    (hfull : ¬(ty = .i32 ∧ width.bits = 64)) (a b : BitVec width.bits) :
    binWord width op ty a b =
      match binOpOf width op ty with
      | (fop, none) => fop.eval a b
      | (fop, some m) => fop.eval a b &&& BitVec.ofNat width.bits m := by
  unfold binWord
  split
  · rfl
  · rename_i fop m hm
    cases hs : ty.signed
    · rfl
    · rcases width.valid with hw | hw
      · obtain rfl | rfl := Scalar.signed_cases hs
        · cases op <;> simp [binOpOf, Scalar.bytes, Width.bytes, hw] at hm
        · cases op <;> simp [binOpOf, Scalar.bytes, Width.bytes, hw] at hm
      · obtain rfl : ty = .i64 := by
          rcases Scalar.signed_cases hs with rfl | rfl
          · rfl
          · exact absurd ⟨rfl, hw⟩ hfull
        cases op <;> simp [binOpOf, Scalar.bytes, Width.bytes, hw] at hm

/-- A signed scalar type that fits in one word and is not `Int32` on a 64-bit target is full-word. -/
private theorem full_signed_ty {width : Width} {ty : Scalar}
    (hfull : ¬(ty = .i32 ∧ width.bits = 64)) (small : ty.bytes width ≤ width.bytes)
    (hsgn : ty.signed = true) : ty = .i64 ∧ width.bits = 64 ∨ ty = .i32 ∧ width.bits = 32 := by
  rcases width.valid with hw | hw <;> rcases Scalar.signed_cases hsgn with rfl | rfl
  · simp [Scalar.bytes, Width.bytes, hw] at small
  · exact .inr ⟨rfl, hw⟩
  · exact .inl ⟨rfl, hw⟩
  · exact absurd ⟨rfl, hw⟩ hfull

/-- The Flat code of a signed operation on a full-word signed type (`Int64` on 64-bit or `Int32`
on 32-bit) leaves the Core result's number. -/
private theorem binWord_signed {width : Width} (bin : ScalarBinCase)
    (bounds : ScalarBinBounds width bin) (signed : (bin.ty.signed && bin.op.isSigned) = true)
    (h : bin.op.applySigned width bin.ty bin.lhs bin.rhs = some bin.result) :
    binWord width bin.op bin.ty (BitVec.ofNat width.bits bin.lhs)
        (BitVec.ofNat width.bits bin.rhs) =
      BitVec.ofNat width.bits (valNumber bin.result) := by
  have hsgn_and := Bool.and_eq_true_iff.mp signed
  have hty := full_signed_ty bounds.notNarrowSigned bounds.fitsWord hsgn_and.1
  have ha' : bin.lhs < 2 ^ width.bits :=
    Nat.lt_of_lt_of_le bounds.lhsLt (scalar_size_le bounds.fitsWord)
  have hb' : bin.rhs < 2 ^ width.bits :=
    Nat.lt_of_lt_of_le bounds.rhsLt (scalar_size_le bounds.fitsWord)
  rw [binWord_of_ne bounds.notNarrowSigned]
  have hb0 : bin.rhs ≠ 0 → ¬BitVec.ofNat width.bits bin.rhs = 0 := fun hne hz =>
    hne ((ofNat_eq_iff bin.rhs 0 hb' (Nat.two_pow_pos _)).1 hz)
  have hshift : bin.ty.shiftBits = width.bits := by
    rcases hty with ⟨ht, hw⟩ | ⟨ht, hw⟩ <;> simp [ht, Scalar.shiftBits, hw]
  have hlt : ¬(bin.ty.bytes width < width.bytes) := by
    rcases hty with ⟨ht, hw⟩ | ⟨ht, hw⟩ <;> simp [ht, Scalar.bytes, Width.bytes, hw]
  have hsgn : bin.ty.signed = true := hsgn_and.1
  cases hop : bin.op <;>
    simp only [hop, BinOp.isSigned, Bool.and_true, Bool.and_false, reduceCtorEq] at signed <;>
    simp only [hop, BinOp.applySigned, Scalar.result] at h <;>
    (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;>
    (try rw [← Option.some.inj h]) <;>
    simp only [binOpOf, Flat.BinOp.eval, valNumber, hlt, hsgn, ↓reduceIte, ofNat_ofInt_full hty,
      BitVec.ofInt_add, BitVec.ofInt_mul, ← ofNat_eq_ofInt_full hty bin.lhs ha',
      ← ofNat_eq_ofInt_full hty bin.rhs hb']
  case lt |
    le =>
    simp only [BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, toInt_ofNat_full hty bin.lhs ha',
      toInt_ofNat_full hty bin.rhs hb']
    split <;> rename_i hc <;> simp [hc]
  case div.isTrue hc | mod.isTrue
    hc =>
    have hbne : ¬BitVec.ofNat width.bits bin.rhs = 0 :=
      hb0 fun hz => by
        rw [hz] at hc
        simp [Scalar.toInt] at hc
    simp only [hbne, ↓reduceIte]
    first
    | ( apply BitVec.eq_of_toInt_eq
        simp [BitVec.toInt_sdiv, BitVec.toInt_ofInt, toInt_ofNat_full hty bin.lhs ha',
          toInt_ofNat_full hty bin.rhs hb']
        done)
    |
      rw [← toInt_ofNat_full hty bin.lhs ha', ← toInt_ofNat_full hty bin.rhs hb', ←
        BitVec.toInt_srem, BitVec.ofInt_toInt]
  case shr.isTrue
    hc =>
    have hc : bin.rhs < width.bits := by simpa [hshift] using of_decide_eq_true hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hc, ←
      toInt_ofNat_full hty bin.lhs ha', ← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]
  case sub =>
    exact
      BitVec.eq_of_toInt_eq
        (by
          simp [BitVec.toInt_sub, BitVec.toInt_ofInt, toInt_ofNat_full hty bin.lhs ha',
            toInt_ofNat_full hty bin.rhs hb'])

/-- Wrapping arithmetic on single-word types whose words are their numbers matches Core. -/
private theorem binWord_number_wrap {width : Width} (bin : ScalarBinCase)
    (bounds : ScalarBinBounds width bin) (hop : bin.op = .addW ∨ bin.op = .subW ∨ bin.op = .mulW)
    (h : bin.op.applyNat width bin.ty bin.lhs bin.rhs = some bin.result) :
    binWord width bin.op bin.ty (BitVec.ofNat width.bits bin.lhs)
        (BitVec.ofNat width.bits bin.rhs) =
      BitVec.ofNat width.bits (valNumber bin.result) := by
  have small : bin.ty.bytes width ≤ width.bytes := bounds.fitsWord
  have ha : bin.lhs < bin.ty.size width := bounds.lhsLt
  have hb : bin.rhs < bin.ty.size width := bounds.rhsLt
  have ha' : bin.lhs < 2 ^ width.bits := Nat.lt_of_lt_of_le ha (scalar_size_le small)
  have hb' : bin.rhs < 2 ^ width.bits := Nat.lt_of_lt_of_le hb (scalar_size_le small)
  rw [binWord_of_ne bounds.notNarrowSigned]
  rcases hop with hop | hop | hop <;>
    ( rw [hop] at h ⊢
      simp only [BinOp.applyNat, Scalar.result] at h
      split at h
      · rename_i hc
        rw [← Option.some.inj h]
        simp only [binOpOf, Flat.BinOp.eval, valNumber]
        rcases width.valid with hw | hw <;> cases hty : bin.ty <;>
          simp only [hty, Scalar.hasWrap, reduceCtorEq] at hc <;>
          simp only [hty, Scalar.bytes, Width.bytes, Scalar.size, hw, Nat.mul_one, ↓reduceIte,
            Nat.lt_irrefl, show (1 : Nat) < 8 from by decide, show (4 : Nat) < 8 from by decide,
            show (1 : Nat) < 4 from by decide] at small ha hb ⊢ <;>
          (try omega) <;>
          (first
            | rw [BitVec.ofNat_add_ofNat]
            | rw [BitVec.ofNat_mul_ofNat]
            | rw [ofNat_sub bin.lhs bin.rhs ha' hb']) <;>
          (try rw [hw] at ha' hb' ⊢) <;>
          first
          | rw [ofNat_mod]
          | ( rw [mask_ofNat _ 8 (by omega)]
              try
                congr 1
                omega)
          | ( rw [mask_ofNat _ 32 (by omega)]
              try
                congr 1
                omega)
      · cases h)

/-- Unsigned shifts on single-word types whose words are their numbers match Core. -/
private theorem binWord_number_shift {width : Width} (bin : ScalarBinCase)
    (bounds : ScalarBinBounds width bin)
    (hop : bin.op = .shl ∨ (bin.op = .shr ∧ bin.ty.signed = false))
    (h : bin.op.applyNat width bin.ty bin.lhs bin.rhs = some bin.result) :
    binWord width bin.op bin.ty (BitVec.ofNat width.bits bin.lhs)
        (BitVec.ofNat width.bits bin.rhs) =
      BitVec.ofNat width.bits (valNumber bin.result) := by
  have small : bin.ty.bytes width ≤ width.bytes := bounds.fitsWord
  have ha' : bin.lhs < 2 ^ width.bits := Nat.lt_of_lt_of_le bounds.lhsLt (scalar_size_le small)
  have hb' : bin.rhs < 2 ^ width.bits := Nat.lt_of_lt_of_le bounds.rhsLt (scalar_size_le small)
  rw [binWord_of_ne bounds.notNarrowSigned]
  rcases hop with hop | ⟨hop, unsigned⟩ <;>
    ( rw [hop] at h ⊢
      simp only [BinOp.applyNat, Scalar.result] at h
      split at h
      · rename_i hc
        rw [← Option.some.inj h]
        simp only [binOpOf, Flat.BinOp.eval, valNumber]
        try simp only [unsigned, Bool.false_eq_true, ↓reduceIte]
        rcases width.valid with hw | hw <;> cases hty : bin.ty <;>
          simp only [hty, Scalar.hasWrap, Scalar.shiftBits, Bool.false_and, reduceCtorEq,
            Bool.true_and] at hc
        all_goals
          have hbw := of_decide_eq_true hc
          rw [hw] at ha' hb' ⊢
          simp only [hty, Scalar.bytes, Width.bytes, Scalar.size, hw, Nat.mul_one, ↓reduceIte,
            Nat.lt_irrefl, show (1 : Nat) < 8 from by decide, show (4 : Nat) < 8 from by decide,
            show (1 : Nat) < 4 from by decide] at small ⊢
          first
          | omega
          | ( simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb']
              try
                have hbm32 : bin.rhs % 32 = bin.rhs := Nat.mod_eq_of_lt (by omega)
                rw [hbm32]
              try
                have hbm64 : bin.rhs % 64 = bin.rhs := Nat.mod_eq_of_lt (by omega)
                rw [hbm64]
              first
              | ( rw [ofNat_shiftLeft]
                  first
                  | rw [ofNat_mod]
                  | rw [mask_ofNat _ 8 (by omega)]
                  | rw [mask_ofNat _ 32 (by omega)])
              | rw [ofNat_shiftRight bin.lhs bin.rhs ha'])
      · cases h)

/-- Comparisons on single-word types whose words are their numbers match Core. -/
private theorem binWord_number_cmp {width : Width} (bin : ScalarBinCase)
    (bounds : ScalarBinBounds width bin)
    (hop : bin.op = .eq ∨ bin.op = .ne ∨ (bin.op = .lt ∨ bin.op = .le) ∧ bin.ty.signed = false)
    (h : bin.op.applyNat width bin.ty bin.lhs bin.rhs = some bin.result) :
    binWord width bin.op bin.ty (BitVec.ofNat width.bits bin.lhs)
        (BitVec.ofNat width.bits bin.rhs) =
      BitVec.ofNat width.bits (valNumber bin.result) := by
  have ha' : bin.lhs < 2 ^ width.bits :=
    Nat.lt_of_lt_of_le bounds.lhsLt (scalar_size_le bounds.fitsWord)
  have hb' : bin.rhs < 2 ^ width.bits :=
    Nat.lt_of_lt_of_le bounds.rhsLt (scalar_size_le bounds.fitsWord)
  rw [binWord_of_ne bounds.notNarrowSigned]
  rcases hop with hop | hop | ⟨hop | hop, unsigned⟩
  · rw [hop] at h ⊢
    simp only [BinOp.applyNat, Option.some.injEq] at h
    rw [← h]
    simp only [binOpOf, Flat.BinOp.eval, valNumber]
    by_cases hab : bin.lhs = bin.rhs <;> simp [hab, ofNat_eq_iff bin.lhs bin.rhs ha' hb']
  · rw [hop] at h ⊢
    simp only [BinOp.applyNat, Option.some.injEq] at h
    rw [← h]
    simp only [binOpOf, Flat.BinOp.eval, valNumber]
    by_cases hab : bin.lhs = bin.rhs <;> simp [hab, ofNat_eq_iff bin.lhs bin.rhs ha' hb']
  · rw [hop] at h ⊢
    simp only [BinOp.applyNat, Option.some.injEq] at h
    rw [← h]
    simp only [binOpOf, Flat.BinOp.eval, valNumber, unsigned, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    by_cases hab : bin.lhs < bin.rhs <;> simp [hab]
  · rw [hop] at h ⊢
    simp only [BinOp.applyNat, Option.some.injEq] at h
    rw [← h]
    simp only [binOpOf, Flat.BinOp.eval, valNumber, unsigned, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    by_cases hab : bin.lhs ≤ bin.rhs <;> simp [hab]

/-- When `ty` is not `Int32` on 64-bit, `binOpOf`'s optional signed-narrow mask is always `none`. -/
private theorem signed_narrow_mask_none {width : Width} {ty : Scalar}
    (hfull : ¬(ty = .i32 ∧ width.bits = 64)) (small : ty.bytes width ≤ width.bytes) (k : Nat) :
    (if ty.signed = true then (if Scalar.bytes width ty < width.bytes then some k else none)
      else (none : Option Nat)) =
      none := by
  rcases width.valid with hw | hw <;> cases ty <;>
    simp only [Scalar.signed, Scalar.bytes, Width.bytes, hw, Bool.false_eq_true,
      ↓reduceIte] at small ⊢ <;>
    first
    | rfl
    | omega
    | exact absurd ⟨rfl, hw⟩ hfull

/-- Unsigned division, remainder, and `mulHi` on single-word types whose words are their numbers. -/
private theorem binWord_number_divMulHi {width : Width} (bin : ScalarBinCase)
    (bounds : ScalarBinBounds width bin)
    (hop : (bin.op = .div ∨ bin.op = .mod) ∧ bin.ty.signed = false ∨ bin.op = .mulHi)
    (h : bin.op.applyNat width bin.ty bin.lhs bin.rhs = some bin.result) :
    binWord width bin.op bin.ty (BitVec.ofNat width.bits bin.lhs)
        (BitVec.ofNat width.bits bin.rhs) =
      BitVec.ofNat width.bits (valNumber bin.result) := by
  have small : bin.ty.bytes width ≤ width.bytes := bounds.fitsWord
  have ha' : bin.lhs < 2 ^ width.bits := Nat.lt_of_lt_of_le bounds.lhsLt (scalar_size_le small)
  have hb' : bin.rhs < 2 ^ width.bits := Nat.lt_of_lt_of_le bounds.rhsLt (scalar_size_le small)
  rw [binWord_of_ne bounds.notNarrowSigned]
  have hb0 : bin.rhs ≠ 0 → ¬BitVec.ofNat width.bits bin.rhs = 0 := fun hne hz =>
    hne ((ofNat_eq_iff bin.rhs 0 hb' (Nat.two_pow_pos _)).1 hz)
  rcases hop with ⟨hop | hop, unsigned⟩ | hop
  · rw [hop] at h ⊢
    simp only [BinOp.applyNat, Scalar.result] at h
    split at h
    · rename_i hc
      rw [← Option.some.inj h]
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      simp only [binOpOf, Flat.BinOp.eval, valNumber, unsigned, Bool.false_eq_true, ↓reduceIte,
        hb0 hc.2, ofNat_div bin.lhs bin.rhs ha' hb']
    · cases h
  · rw [hop] at h ⊢
    simp only [BinOp.applyNat, Scalar.result] at h
    split at h
    · rename_i hc
      rw [← Option.some.inj h]
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      simp only [binOpOf, Flat.BinOp.eval, valNumber, unsigned, Bool.false_eq_true, ↓reduceIte,
        hb0 hc.2, ofNat_umod bin.lhs bin.rhs ha' hb']
    · cases h
  · rw [hop] at h ⊢
    simp only [BinOp.applyNat, Scalar.result] at h
    split at h
    · rename_i hc
      rw [← Option.some.inj h]
      cases hty : bin.ty <;> simp only [hty, reduceCtorEq, beq_iff_eq] at hc
      rcases width.valid with hw | hw
      · simp [hty, Scalar.bytes, Width.bytes, hw] at small
      · rw [hw] at ha' hb' ⊢
        simp only [binOpOf, Flat.BinOp.eval, valNumber, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha',
          Nat.mod_eq_of_lt hb', Scalar.size]
    · cases h

/-- Plain arithmetic and bitwise operations on single-word types whose words are their numbers
match Core. -/
private theorem binWord_number_plain {width : Width} (bin : ScalarBinCase)
    (bounds : ScalarBinBounds width bin)
    (hop :
      bin.op = .add ∨
        bin.op = .sub ∨ bin.op = .mul ∨ bin.op = .band ∨ bin.op = .bor ∨ bin.op = .bxor)
    (h : bin.op.applyNat width bin.ty bin.lhs bin.rhs = some bin.result) :
    binWord width bin.op bin.ty (BitVec.ofNat width.bits bin.lhs)
        (BitVec.ofNat width.bits bin.rhs) =
      BitVec.ofNat width.bits (valNumber bin.result) := by
  have hfull : ¬(bin.ty = .i32 ∧ width.bits = 64) := bounds.notNarrowSigned
  have small : bin.ty.bytes width ≤ width.bytes := bounds.fitsWord
  have ha' : bin.lhs < 2 ^ width.bits := Nat.lt_of_lt_of_le bounds.lhsLt (scalar_size_le small)
  have hb' : bin.rhs < 2 ^ width.bits := Nat.lt_of_lt_of_le bounds.rhsLt (scalar_size_le small)
  rcases hop with hop | hop | hop | hop | hop | hop
  all_goals
    rw [hop] at h ⊢
    rw [binWord_of_ne hfull]
    simp only [BinOp.applyNat, Scalar.result] at h
    split at h
    rotate_left
    · cases h
    rw [← Option.some.inj h]
    simp only [binOpOf, Flat.BinOp.eval, valNumber, signed_narrow_mask_none hfull small]
  · exact BitVec.ofNat_add_ofNat bin.lhs bin.rhs
  · rename_i hc
    rw [ofNat_sub bin.lhs bin.rhs ha' hb', ← ofNat_mod]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [show bin.lhs + 2 ^ width.bits - bin.rhs = (bin.lhs - bin.rhs) + 2 ^ width.bits by omega,
      Nat.add_mod_right, ofNat_mod]
  · exact BitVec.ofNat_mul_ofNat bin.lhs bin.rhs
  · exact BitVec.ofNat_and.symm
  · exact BitVec.ofNat_or.symm
  · exact BitVec.ofNat_xor.symm

/-- A binary operation's Flat code on any single-word type not sign-extended, whose words are its
numbers, leaves the Core result's number. -/
private theorem binWord_number {width : Width} (bin : ScalarBinCase)
    (bounds : ScalarBinBounds width bin)
    (h : bin.op.apply width bin.ty bin.lhs bin.rhs = some bin.result) :
    binWord width bin.op bin.ty (BitVec.ofNat width.bits bin.lhs)
        (BitVec.ofNat width.bits bin.rhs) =
      BitVec.ofNat width.bits (valNumber bin.result) := by
  by_cases signed : (bin.ty.signed && bin.op.isSigned) = true
  · exact binWord_signed bin bounds signed (by simpa [BinOp.apply, signed] using h)
  rw [BinOp.apply_of_nat (by simpa using signed)] at h
  have unsigned : ∀ {op}, bin.op = op → op.isSigned = true → bin.ty.signed = false := fun eq hs =>
    by simpa [eq, hs] using signed
  cases hop : bin.op
  case add => simpa only [hop] using binWord_number_plain bin bounds (.inl hop) h
  case sub => simpa only [hop] using binWord_number_plain bin bounds (.inr (.inl hop)) h
  case mul => simpa only [hop] using binWord_number_plain bin bounds (.inr (.inr (.inl hop))) h
  case band =>
    simpa only [hop] using binWord_number_plain bin bounds (.inr (.inr (.inr (.inl hop)))) h
  case bor =>
    simpa only [hop] using binWord_number_plain bin bounds (.inr (.inr (.inr (.inr (.inl hop))))) h
  case bxor =>
    simpa only [hop] using binWord_number_plain bin bounds (.inr (.inr (.inr (.inr (.inr hop))))) h
  case addW => simpa only [hop] using binWord_number_wrap bin bounds (.inl hop) h
  case subW => simpa only [hop] using binWord_number_wrap bin bounds (.inr (.inl hop)) h
  case mulW => simpa only [hop] using binWord_number_wrap bin bounds (.inr (.inr hop)) h
  case shl => simpa only [hop] using binWord_number_shift bin bounds (.inl hop) h
  case shr =>
    simpa only [hop] using binWord_number_shift bin bounds (.inr ⟨hop, unsigned hop rfl⟩) h
  case eq => simpa only [hop] using binWord_number_cmp bin bounds (.inl hop) h
  case ne => simpa only [hop] using binWord_number_cmp bin bounds (.inr (.inl hop)) h
  case lt =>
    simpa only [hop] using
      binWord_number_cmp bin bounds (.inr (.inr ⟨.inl hop, unsigned hop rfl⟩)) h
  case le =>
    simpa only [hop] using
      binWord_number_cmp bin bounds (.inr (.inr ⟨.inr hop, unsigned hop rfl⟩)) h
  case div =>
    simpa only [hop] using binWord_number_divMulHi bin bounds (.inl ⟨.inl hop, unsigned hop rfl⟩) h
  case mod =>
    simpa only [hop] using binWord_number_divMulHi bin bounds (.inl ⟨.inr hop, unsigned hop rfl⟩) h
  case mulHi => simpa only [hop] using binWord_number_divMulHi bin bounds (.inr hop) h

/-- A binary operation's Flat code on the operands' words leaves the word of the Core result for
any single-word scalar. -/
public theorem binWord_correct {width : Width} (bin : ScalarBinCase)
    (small : bin.ty.bytes width ≤ width.bytes) (bounds : OperandBounds width bin.ty bin)
    (h : bin.op.apply width bin.ty bin.lhs bin.rhs = some bin.result) :
    binWord width bin.op bin.ty (BitVec.ofNat width.bits (bin.ty.word width bin.lhs))
        (BitVec.ofNat width.bits (bin.ty.word width bin.rhs)) =
      BitVec.ofNat width.bits ((binResult bin.op bin.ty).word width (valNumber bin.result)) := by
  by_cases hty : bin.ty = .i32 ∧ width.bits = 64
  · obtain ⟨htyEq, hw⟩ := hty
    obtain rfl : width = .w64 := by
      cases width
      subst hw
      rfl
    rw [htyEq] at bounds h ⊢
    exact binWord_i32 bin bounds h
  have h1 : bin.ty.word width bin.lhs = bin.lhs := by
    by_cases h32 : bin.ty = .i32
    · have hw : width.bits = 32 := by
        rcases width.valid with hw | hw
        · exact hw
        · exact absurd ⟨h32, hw⟩ hty
      simp [h32, Scalar.word, hw]
    · exact Scalar.word_of_ne width h32 bin.lhs
  have h2 : bin.ty.word width bin.rhs = bin.rhs := by
    by_cases h32 : bin.ty = .i32
    · have hw : width.bits = 32 := by
        rcases width.valid with hw | hw
        · exact hw
        · exact absurd ⟨h32, hw⟩ hty
      simp [h32, Scalar.word, hw]
    · exact Scalar.word_of_ne width h32 bin.rhs
  have h3 : (binResult bin.op bin.ty).word width (valNumber bin.result) = valNumber bin.result := by
    by_cases h32 : binResult bin.op bin.ty = .i32
    · have hw : width.bits = 32 := by
        rcases width.valid with hw | hw
        · exact hw
        · cases hop : bin.op <;> simp [hop, binResult] at h32 <;> exact absurd ⟨h32, hw⟩ hty
      rw [h32]
      simp [Scalar.word, hw]
    · exact Scalar.word_of_ne width h32 _
  rw [h1, h2, h3]
  exact binWord_number bin ⟨bounds, hty, small⟩ h

/-- Setting a slot to the value it holds leaves the frame as it was. -/
public theorem Frame.set_same {w : Nat} (frame : Flat.Frame w) (r : Nat) :
    frame.set r (frame.slots r) = frame := by
  simp only [Flat.Frame.set]
  congr
  funext k
  split <;> simp_all

/-- Setting a slot twice keeps the second value. -/
@[simp]
public theorem Frame.set_set {w : Nat} (frame : Flat.Frame w) (r : Nat) (x y : BitVec w) :
    (frame.set r x).set r y = frame.set r y := by
  simp only [Flat.Frame.set]
  congr
  funext k
  split <;> rfl

/-- Running `canonOf` sets its slot to `canonWord` of the word it holds. -/
private theorem exec_canonOf {width : Width} (ctx : Flat.Ctx width.bits) (fuel r : Nat) (s : Scalar)
    (st : Flat.State width.bits) :
    Flat.exec ctx (fuel + 2) (canonOf width s r) st =
      .normal { st with frame := st.frame.set r (canonWord width s (st.frame.slots r)) } := by
  unfold canonOf canonWord
  split
  · split
    · simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.Frame.set, ↓reduceIte,
        Flat.State.mk.injEq, Flat.Outcome.normal.injEq, Flat.Frame.mk.injEq, and_true]
      funext k
      by_cases hk : k = r <;> simp [hk]
    · simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.BinOp.eval]
  · simp [Flat.exec, Flat.execSimple, Frame.set_same]

/-- Masking a word to its low `k` bits leaves the number of those bits. -/
private theorem mask_word {w : Nat} (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    x &&& BitVec.ofNat w (2 ^ k - 1) = BitVec.ofNat w (x.toNat % 2 ^ k) := by
  have hp : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
  have := Nat.two_pow_pos k
  exact
    BitVec.eq_of_toNat_eq
      (by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega),
          Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ this) hp)])

/-- A scalar that is not a narrow signed one has its number as its word, modulo the word: only an
`Int32` has a word apart from its number, and on a 32-bit target it fills the word. -/
public theorem ofNat_word_of_wide {width : Width} {s : Scalar} {n : Nat} (hn : n < s.size width)
    (wide : (s.signed && decide (s.bytes width < width.bytes)) = false) :
    BitVec.ofNat width.bits (s.word width n) = BitVec.ofNat width.bits n := by
  by_cases hs : s = .i32
  · subst hs
    have h32 : width.bits = 32 := by
      rcases width.valid with h | h
      · exact h
      · simp only [h, Scalar.bytes, Width.bytes, Scalar.signed, Bool.true_and] at wide
        exact absurd wide (by decide)
    exact
      BitVec.eq_of_toNat_eq
        (by
          simp only [BitVec.toNat_ofNat, h32, Scalar.word, Scalar.size] at hn ⊢
          split <;> omega)
  · rw [Scalar.word_of_ne width hs]

/-- Flat execution context, fuel, and starting state for scalar code lemmas. This is data. -/
public structure FlatRun (width : Width) where
  /-- Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- base fuel budget -/
  fuel : Nat
  /-- starting Flat state -/
  state : Flat.State width.bits

/-- Parameters of a single-word Flat binary operation instruction. This is data. -/
public structure BinInstr where
  /-- Core binary operator -/
  op : Core.BinOp
  /-- operand scalar type -/
  ty : Scalar
  /-- destination slot -/
  dst : Nat
  /-- left operand -/
  lhs : Flat.Operand
  /-- right operand -/
  rhs : Flat.Operand

/-- Running `canonOf` on a slot whose low bytes hold a scalar's number sets the slot to the
scalar's word: a narrow unsigned scalar is masked, an `Int32` on a 64-bit target is sign-extended,
and a scalar that fills the word is its word already. -/
public theorem exec_canonOf_word {width : Width} (run : FlatRun width) (s : Scalar) (r : Nat)
    {n : Nat} (low : (run.state.frame.slots r).toNat % 2 ^ (8 * s.bytes width) = n) :
    Flat.exec run.ctx (run.fuel + 2) (canonOf width s r) run.state =
      .normal
        { run.state with
          frame := run.state.frame.set r (BitVec.ofNat width.bits (s.word width n)) } := by
  rcases run with ⟨ctx, fuel, st⟩
  have bytes : width.bits = 8 * width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  unfold canonOf
  split
  · rename_i narrow
    split
    · rename_i sg
      have wb : width.bytes ≤ 8 := by rcases width.valid with h | h <;> simp [Width.bytes, h]
      obtain rfl : s = .i32 := by
        cases s <;> simp only [Scalar.signed, Bool.false_eq_true, Scalar.bytes] at sg narrow ⊢
        omega
      obtain ⟨bits, h | rfl⟩ := width
      · simp [Scalar.bytes, Width.bytes, h] at narrow
      simp only [Scalar.bytes, Nat.reduceMul, Nat.reducePow] at low
      simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.Frame.set, ↓reduceIte,
        Scalar.bytes, Nat.reduceMul, Nat.reduceSub, sext_eval, low, Flat.Outcome.normal.injEq,
        Flat.State.mk.injEq, Flat.Frame.mk.injEq, and_true]
      funext k
      by_cases hk : k = r <;> simp [hk, show ({ bits := 64, valid := _ } : Width) = .w64 from rfl]
    · have hs : s ≠ .i32 := by
        rintro rfl
        simp [Scalar.signed] at *
      simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.BinOp.eval,
        Scalar.word_of_ne width hs]
      rw [mask_word _ _
          (by
            have := narrow
            omega),
        low]
  · rename_i full
    have lt := (st.frame.slots r).isLt
    have pow : 2 ^ width.bits ≤ 2 ^ (8 * s.bytes width) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at low
    have sz : 2 ^ (8 * s.bytes width) ≤ s.size width := by
      cases s <;> rcases width.valid with h | h <;>
        simp [Scalar.size, Scalar.bytes, Width.bytes, h] at full ⊢ <;>
        omega
    have nlt : n < 2 ^ width.bits := by
      rw [← low]
      exact lt
    have word : BitVec.ofNat width.bits (s.word width n) = st.frame.slots r := by
      rw [ofNat_word_of_wide (Nat.lt_of_lt_of_le nlt (Nat.le_trans pow sz))
          (by simp [show ¬(s.bytes width < width.bytes) by omega])]
      exact BitVec.eq_of_toNat_eq (by simp [← low])
    simp [Flat.exec, Flat.execSimple, word, Frame.set_same]

/-- Running `binCode` sets its destination slot to `binWord` of the operands' words. -/
public theorem exec_binCode {width : Width} (run : FlatRun width) (instr : BinInstr) :
    Flat.exec run.ctx (run.fuel + 3) (binCode width instr.op instr.ty instr.dst instr.lhs instr.rhs)
        run.state =
      .normal
        { run.state with
          frame :=
            run.state.frame.set instr.dst
              (binWord width instr.op instr.ty (instr.lhs.eval run.state.frame)
                (instr.rhs.eval run.state.frame)) } := by
  rcases hm : binOpOf width instr.op instr.ty with ⟨fop, _ | m⟩
  · simp [binCode, binWord, hm, Flat.exec, Flat.execSimple]
  · simp only [binCode, binWord, hm, Flat.exec, Flat.execSimple]
    split
    · rw [exec_canonOf]
      simp [Flat.Frame.set]
      funext k
      by_cases hk : k = instr.dst <;> simp [hk]
    · simp [Flat.exec, Flat.execSimple, Flat.Frame.set, Flat.Operand.eval, Flat.BinOp.eval]
      funext k
      by_cases hk : k = instr.dst <;> simp [hk]

end Millipede.Lower
