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

@[expose] public section

namespace Millipede.Lower

open Millipede.Core

/-- The number of a scalar value, and 0 for any other value. -/
def valNumber : Val → Nat
  | .scalar _ n => n
  | _ => 0

/-- The type of a binary operation's result: `Bool` for a comparison, else the operands'. -/
def binResult (op : Core.BinOp) (ty : Scalar) : Scalar :=
  match op with
  | .eq | .ne | .lt | .le => .bool
  | _ => ty

/-- The word that `canonOf` leaves on a 64-bit target from a word whose low bytes are a scalar's:
the word itself, masked for a narrow unsigned type, or sign-extended for a narrow signed one. -/
def canonWord (s : Scalar) (x : BitVec 64) : BitVec 64 :=
  if s.bytes .w64 < Width.bytes .w64 then
    if s.signed then
      let k := Width.w64.bits - 8 * s.bytes .w64
      Flat.BinOp.eval .sar (Flat.BinOp.eval .shl x (BitVec.ofNat 64 k)) (BitVec.ofNat 64 k)
    else x &&& BitVec.ofNat 64 (2 ^ (8 * s.bytes .w64) - 1)
  else x

/-- The word that the Flat code of a binary operation leaves: the operation, then its mask or
sign extension. -/
def binWord (op : Core.BinOp) (ty : Scalar) (a b : BitVec 64) : BitVec 64 :=
  match binOpOf .w64 op ty with
  | (fop, none) => fop.eval a b
  | (fop, some m) =>
    if ty.signed then canonWord ty (fop.eval a b) else fop.eval a b &&& BitVec.ofNat 64 m

/-- Every scalar fits in a 64-bit word. -/
theorem scalar_size_le (ty : Scalar) : ty.size .w64 ≤ 2 ^ 64 := by
  cases ty <;> simp [Scalar.size, Width.w64]

/-- Two numbers below `2 ^ 64` are equal exactly when their words are. -/
theorem ofNat_eq_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat h,
    congrArg _⟩

/-- A word is its number modulo `2 ^ 64`. -/
theorem ofNat_mod (x : Nat) : BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

/-- Masking a word with `2 ^ k - 1` takes its number modulo `2 ^ k`. -/
theorem mask_ofNat (x k : Nat) (hk : k ≤ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x % 2 ^ k) := by
  have hp : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) hp)]

/-- Subtracting words wraps: it is the number plus `2 ^ 64` minus the subtrahend. -/
theorem ofNat_sub (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a + 2 ^ 64 - b) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Shifting a word left is shifting its number left, modulo the word. -/
theorem ofNat_shiftLeft (a b : Nat) : BitVec.ofNat 64 a <<< b = BitVec.ofNat 64 (a <<< b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- Shifting a word right is shifting its number right. -/
theorem ofNat_shiftRight (a b : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> b = BitVec.ofNat 64 (a >>> b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

/-- Dividing words divides their numbers. -/
theorem ofNat_div (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a / BitVec.ofNat 64 b = BitVec.ofNat 64 (a / b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

/-- The remainder of words is the remainder of their numbers. -/
theorem ofNat_umod (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a % BitVec.ofNat 64 b = BitVec.ofNat 64 (a % b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

/-! ## Signed words -/

/-- The integer a word stands for is the integer its `Int64` number stands for. -/
theorem toInt_ofNat_i64 (a : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).toInt = Scalar.toInt .w64 .i64 a := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Scalar.toInt]
  simp only [Scalar.signed, Scalar.size, Bool.true_and]
  by_cases h : 2 ^ 64 ≤ 2 * a
  · simp [h, show ¬ 2 * a < 2 ^ 64 by omega]
  · simp [h, show 2 * a < 2 ^ 64 by omega]

/-- The word of the `Int64` number that holds an integer is the integer modulo the word. -/
theorem ofNat_ofInt_i64 (i : Int) :
    BitVec.ofNat 64 (Scalar.ofInt .w64 .i64 i) = BitVec.ofInt 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [Scalar.ofInt, Scalar.size, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- The word of an `Int64` number is the integer it stands for, modulo the word. -/
theorem ofNat_eq_ofInt_i64 (a : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofInt 64 (Scalar.toInt .w64 .i64 a) := by
  rw [← toInt_ofNat_i64 a ha, BitVec.ofInt_toInt]

/-! ## Signed 32-bit words -/

/-- Shifting a word left by 32 and back arithmetically gives the `Int32` word of its low 32
bits. -/
theorem sext_word (w : BitVec 64) :
    (w <<< 32).sshiftRight 32 = BitVec.ofNat 64 (Scalar.word .i32 (w.toNat % 4294967296)) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have := w.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Scalar.word, Int.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.reducePow]
  split <;> split <;> split <;> omega

/-- `canonWord` sign-extends an `Int32` from its low 32 bits. -/
theorem canonWord_i32 (w : BitVec 64) :
    canonWord .i32 w = BitVec.ofNat 64 (Scalar.word .i32 (w.toNat % 4294967296)) := by
  rw [← sext_word]; rfl

/-- The Flat code of `canonOf` on a 64-bit target sign-extends an `Int32` from its low 32 bits. -/
theorem sext_eval (w : BitVec 64) :
    Flat.BinOp.sar.eval (Flat.BinOp.shl.eval w (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32) =
      BitVec.ofNat 64 (Scalar.word .i32 (w.toNat % 4294967296)) :=
  canonWord_i32 w

/-- The word of a scalar's number is the integer it stands for, modulo the word. -/
theorem ofNat_word (s : Scalar) (n : Nat) :
    BitVec.ofNat 64 (s.word n) = BitVec.ofInt 64 (s.toInt .w64 n) := by
  apply BitVec.eq_of_toNat_eq
  have := Scalar.word_emod .w64 s n
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- The integer an `Int32`'s number stands for. -/
theorem toInt_i32 (w : Width) (a : Nat) :
    Scalar.toInt w .i32 a = if a < 2147483648 then (a : Int) else a - 4294967296 := by
  simp only [Scalar.toInt, Scalar.signed, Bool.true_and, decide_eq_true_eq]
  by_cases h : a < 2147483648
  · simp only [show ¬Scalar.size w .i32 ≤ 2 * a from by simp only [Scalar.size]; omega, h,
      ↓reduceIte]
  · simp only [show Scalar.size w .i32 ≤ 2 * a from by simp only [Scalar.size]; omega, h,
      ↓reduceIte]; rfl

/-- The integer an `Int32`'s word stands for is the integer its number stands for. -/
theorem toInt_word_i32 (a : Nat) (ha : a < 4294967296) :
    (BitVec.ofNat 64 (Scalar.word .i32 a)).toInt = Scalar.toInt .w64 .i32 a := by
  rw [BitVec.toInt_eq_toNat_cond, toInt_i32]
  simp only [BitVec.toNat_ofNat, Scalar.word]
  split <;> split <;> omega

/-- The low 32 bits of a word's number. -/
theorem toNat_mod32 (w : BitVec 64) : w.toNat % 4294967296 = (w.toInt % 4294967296).toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; have := w.isLt; split <;> omega

private theorem word_i32_mod {a : Nat} (ha : a < 4294967296) :
    Scalar.word .i32 a % 4294967296 = a := by simp only [Scalar.word]; split <;> omega

private theorem word_i32_lt {a : Nat} (ha : a < 4294967296) :
    Scalar.word .i32 a < 18446744073709551616 := by simp only [Scalar.word]; split <;> omega

private theorem word_i32_ne_zero {b : Nat} (hb : b < 4294967296) (hb0 : b ≠ 0) :
    BitVec.ofNat 64 (Scalar.word .i32 b) ≠ 0 := fun hz => by
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_i32_lt hb)] at h
  simp only [Scalar.word] at h
  split at h <;> simp at h; omega

private theorem word_i32_mod64 {b : Nat} (hb : b < 32) :
    (BitVec.ofNat 64 (Scalar.word .i32 b)).toNat % 64 = b := by
  have lb : b < 4294967296 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_i32_lt lb)]; simp only [Scalar.word]
  split <;> omega

/-- On a 64-bit target the Flat code of an operation on two `Int32` words leaves the word of
the Core result: the plain arithmetic fits, so its word is its integer's; the comparisons read the
words as integers; and every other operation is sign-extended from its low 32 bits, which are the
Core result's number. -/
theorem binWord_i32 (op : Core.BinOp) (a b : Nat) (v : Val)
    (ha : a < 4294967296) (hb : b < 4294967296) (h : op.apply .w64 .i32 a b = some v) :
    binWord op .i32 (BitVec.ofNat 64 (Scalar.word .i32 a))
      (BitVec.ofNat 64 (Scalar.word .i32 b)) =
      BitVec.ofNat 64 ((binResult op .i32).word (valNumber v)) := by
  have wa := word_i32_mod ha
  have wb := word_i32_mod hb
  have la := word_i32_lt ha
  have lb := word_i32_lt hb
  have xa := toInt_word_i32 a ha
  have xb := toInt_word_i32 b hb
  have hne : (Scalar.word .i32 a = Scalar.word .i32 b) ↔ a = b := by
    simp only [Scalar.word]; split <;> split <;> omega
  have b0 : b ≠ 0 → BitVec.ofNat 64 (Scalar.word .i32 b) ≠ 0 := word_i32_ne_zero hb
  have y0 : Scalar.toInt .w64 .i32 b ≠ 0 → b ≠ 0 := fun h hz => by
    subst hz; simp [toInt_i32] at h
  have size : Scalar.size .w64 .i32 = 4294967296 := rfl
  cases op <;> simp only [BinOp.apply, BinOp.isSigned, Scalar.signed, Bool.and_self,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  case sub =>
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval]
      rename_i hc
      rw [ofNat_word, ofNat_word, ofNat_word, Scalar.toInt_ofInt hc,
        Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
    · cases h
  case add | mul =>
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval]
      rename_i hc
      rw [ofNat_word, ofNat_word, ofNat_word, Scalar.toInt_ofInt hc]
      simp only [BitVec.ofInt_add, BitVec.ofInt_mul]
    · cases h
  -- the division, remainder and right shift are made canonical from their low 32 bits
  case div =>
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    · obtain rfl := Option.some.inj h
      rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed,
        Scalar.bytes, ↓reduceIte, canonWord_i32, show (4 : Nat) < 8 from by decide, Scalar.ofInt,
        Scalar.size, Nat.reducePow]
      congr 2; simp only [b0 (y0 hc.1), ↓reduceIte]
      rw [toNat_mod32, BitVec.toInt_sdiv, xa, xb, Int.bmod_def]; split <;> omega
    · cases h
  case mod =>
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    · obtain rfl := Option.some.inj h
      rename_i hc; simp only [bne_iff_ne, ne_eq] at hc
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed,
        Scalar.bytes, ↓reduceIte, canonWord_i32, show (4 : Nat) < 8 from by decide, Scalar.ofInt,
        Scalar.size, Nat.reducePow]
      congr 2; simp only [b0 (y0 hc), ↓reduceIte]
      rw [toNat_mod32, BitVec.toInt_srem, xa, xb]; rfl
    · cases h
  case shr =>
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    · obtain rfl := Option.some.inj h
      rename_i hc
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed,
        Scalar.bytes, ↓reduceIte, canonWord_i32, show (4 : Nat) < 8 from by decide, Scalar.ofInt,
        Scalar.size, Nat.reducePow]
      congr 2
      rw [word_i32_mod64 (by simpa [Scalar.shiftBits] using of_decide_eq_true hc),
        toNat_mod32, BitVec.toInt_sshiftRight, xa]; rfl
    · cases h
  -- the comparisons read the words as the integers they stand for
  case lt | le =>
    simp only [BinOp.applySigned, Option.some.injEq] at h; subst h
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed,
      ↓reduceIte, BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, xa, xb, ne_eq,
      reduceCtorEq, not_false_eq_true, Scalar.word_of_ne]
    split <;> rename_i hc <;> simp only [hc, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true] <;> rfl
  case eq | ne =>
    simp only [BinOp.applyNat, Option.some.injEq] at h; subst h
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, ofNat_eq_iff _ _ la lb, hne,
      ne_eq, reduceCtorEq, not_false_eq_true, Scalar.word_of_ne]
    by_cases hab : a = b <;> simp [hab]
  -- the wrapping, shift and bitwise operations are made canonical from their low 32 bits,
  -- which are the operands' low 32 bits combined; the result's number is kept as a variable,
  -- since the kernel unfolds its arithmetic on the literal size when it is compared by defeq
  all_goals
    simp only [BinOp.applyNat, Scalar.result, Scalar.hasWrap, Scalar.hasBits, ↓reduceIte,
      Option.some.injEq, Bool.true_and] at h
  case mulHi => simp at h
  case shl =>
    split at h
    · obtain ⟨n, hn, rfl⟩ : ∃ n, _ = n ∧ Val.scalar .i32 n = v := ⟨_, rfl, Option.some.inj h⟩
      rename_i hc
      have wb' := word_i32_mod64 (by simpa [Scalar.shiftBits] using of_decide_eq_true hc)
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed,
        Scalar.bytes, ↓reduceIte, canonWord_i32, show (4 : Nat) < 8 from by decide]
      refine congrArg (fun n => BitVec.ofNat 64 (Scalar.word .i32 n)) ?_
      rw [← hn, size, wb', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt la,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, wa,
        Nat.mul_mod_mod]
    · cases h
  all_goals
    obtain ⟨n, hn, rfl⟩ : ∃ n, _ = n ∧ Val.scalar .i32 n = v := ⟨_, rfl, h⟩
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed,
      Scalar.bytes, ↓reduceIte, canonWord_i32, show (4 : Nat) < 8 from by decide]
    refine congrArg (fun n => BitVec.ofNat 64 (Scalar.word .i32 n)) ?_
    rw [← hn]
  case addW =>
    rw [size, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb]; omega
  case subW =>
    rw [size, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb]; omega
  case mulW =>
    rw [size, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, wa, wb]
  all_goals
    rw [show (4294967296 : Nat) = 2 ^ 32 from rfl]
    first
      | rw [BitVec.toNat_and, Nat.and_mod_two_pow]
      | rw [BitVec.toNat_or, Nat.or_mod_two_pow]
      | rw [BitVec.toNat_xor, Nat.xor_mod_two_pow]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb,
      ← show (4294967296 : Nat) = 2 ^ 32 from rfl, wa, wb]

/-- On any type but `Int32` the Flat code of a binary operation is the operation, then its mask:
the other signed type, `Int64`, fills the word and needs neither. -/
theorem binWord_of_ne {op : Core.BinOp} {ty : Scalar} (hty : ty ≠ .i32) (a b : BitVec 64) :
    binWord op ty a b = match binOpOf .w64 op ty with
      | (fop, none) => fop.eval a b
      | (fop, some m) => fop.eval a b &&& BitVec.ofNat 64 m := by
  unfold binWord; split
  · rfl
  · rename_i fop m hm
    cases hs : ty.signed
    · rfl
    · obtain rfl : ty = .i64 := by
        cases ty <;> simp only [Scalar.signed, Bool.false_eq_true] at hs <;>
          first | rfl | exact absurd rfl hty
      cases op <;> simp [binOpOf, Scalar.bytes] at hm

/-- On a 64-bit target the Flat code of a signed operation on two `Int64` numbers leaves the Core
result's number: the plain arithmetic wraps as the word does, and the division, remainder, shift
and comparisons read the words as integers. -/
theorem binWord_signed (op : Core.BinOp) (ty : Scalar) (a b : Nat) (v : Val)
    (ha : a < ty.size .w64) (hb : b < ty.size .w64) (signed : (ty.signed && op.isSigned) = true)
    (hty : ty ≠ .i32) (h : op.applySigned .w64 ty a b = some v) :
    binWord op ty (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (valNumber v) := by
  -- the other signed type is `Int64`, whose words are its numbers
  rw [binWord_of_ne hty]
  obtain rfl : ty = .i64 := by
    cases ty <;> simp only [Scalar.signed, Bool.and_eq_true, Bool.false_eq_true,
      false_and] at signed <;> first | exact absurd rfl hty | rfl
  simp only [Scalar.size] at ha hb
  have hb0 : b ≠ 0 → ¬BitVec.ofNat 64 b = 0 :=
    fun hne hz => hne ((ofNat_eq_iff b 0 hb (by decide)).1 hz)
  have hy : Scalar.toInt .w64 .i64 b = 0 → b = 0 := by
    rw [← toInt_ofNat_i64 b hb]; intro hz
    exact (ofNat_eq_iff b 0 hb (by decide)).1 (BitVec.toInt_inj.1 (by simpa using hz))
  cases op <;> simp only [BinOp.isSigned, Bool.and_true, Bool.and_false, reduceCtorEq] at signed <;>
    simp only [BinOp.applySigned, Scalar.result] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;> (try obtain rfl := Option.some.inj h) <;>
    simp only [binOpOf, Flat.BinOp.eval, valNumber, Scalar.signed, Scalar.bytes, Nat.lt_irrefl,
      ↓reduceIte,
      ofNat_ofInt_i64, BitVec.ofInt_add, BitVec.ofInt_mul,
      ← ofNat_eq_ofInt_i64 a ha, ← ofNat_eq_ofInt_i64 b hb]
  -- the comparisons read the words as the integers they stand for
  case lt | le =>
    simp only [BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, toInt_ofNat_i64 a ha,
      toInt_ofNat_i64 b hb]
    split <;> rename_i hc <;> simp [hc]
  -- a division by a nonzero divisor gives the quotient's integer modulo the word
  case div.isTrue hc =>
    have hb0' : ¬BitVec.ofNat 64 b = 0 := hb0 fun hz => by subst hz; simp [Scalar.toInt] at hc
    simp only [hb0', ↓reduceIte]
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_sdiv, BitVec.toInt_ofInt, toInt_ofNat_i64 a ha, toInt_ofNat_i64 b hb]
  -- the remainder and the shift give the integers the words stand for
  case mod.isTrue hc =>
    have hb0' : ¬BitVec.ofNat 64 b = 0 := hb0 fun hz => by subst hz; simp [Scalar.toInt] at hc
    simp only [hb0', ↓reduceIte]
    rw [← toInt_ofNat_i64 a ha, ← toInt_ofNat_i64 b hb, ← BitVec.toInt_srem,
      BitVec.ofInt_toInt]
  case shr.isTrue hc =>
    have hc : b < 64 := of_decide_eq_true hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, ← toInt_ofNat_i64 a ha,
      ← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]
  -- subtraction wraps as the word does
  case sub =>
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_sub, BitVec.toInt_ofInt, toInt_ofNat_i64 a ha, toInt_ofNat_i64 b hb]

/-- On a 64-bit target a binary operation's Flat code on any type but `Int32`, whose words are its
numbers, leaves the Core result's number. -/
theorem binWord_number (op : Core.BinOp) (ty : Scalar) (a b : Nat) (v : Val) (hty : ty ≠ .i32)
    (ha : a < ty.size .w64) (hb : b < ty.size .w64) (h : op.apply .w64 ty a b = some v) :
    binWord op ty (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (valNumber v) := by
  -- a signed operation on a signed type is `binWord_signed`
  by_cases signed : (ty.signed && op.isSigned) = true
  · simp only [BinOp.apply, signed, ↓reduceIte] at h
    exact binWord_signed op ty a b v ha hb signed hty h
  rw [BinOp.apply_of_nat (by simpa using signed)] at h
  rw [binWord_of_ne hty]
  -- an `Int64` fills the word, so it has no mask
  have hmask : ∀ k : Nat, (if ty.signed = true then
      (if Scalar.bytes .w64 ty < 8 then some k else none) else (none : Option Nat)) = none :=
    fun k => by
    cases ty <;> simp only [Scalar.signed, Scalar.bytes, Bool.false_eq_true, ↓reduceIte] <;>
      first | rfl | exact absurd rfl hty
  have unsigned : op.isSigned = true → ty.signed = false := by
    intro hop; simpa [hop] using signed
  have hs := scalar_size_le ty
  have ha' : a < 2 ^ 64 := by omega
  have hb' : b < 2 ^ 64 := by omega
  have hb0 : b ≠ 0 → ¬BitVec.ofNat 64 b = 0 :=
    fun hne hz => hne ((ofNat_eq_iff b 0 hb' (by decide)).1 hz)
  -- each case: the obligation that makes the operation defined, then its word lemma
  cases op <;> simp only [BinOp.applyNat, Scalar.result] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;> (try obtain rfl := Option.some.inj h) <;>
    simp only [binOpOf, Flat.BinOp.eval, valNumber, hmask] <;>
    (try simp only [unsigned rfl, Bool.false_eq_true, ↓reduceIte])
  case add.isTrue | mul.isTrue | band.isTrue | bor.isTrue | bxor.isTrue =>
    first
      | exact BitVec.ofNat_add_ofNat a b | exact BitVec.ofNat_mul_ofNat a b
      | exact BitVec.ofNat_and.symm | exact BitVec.ofNat_or.symm | exact BitVec.ofNat_xor.symm
  case sub.isTrue hc =>
    rw [ofNat_sub a b ha' hb', ← ofNat_mod, ← ofNat_mod (a - b)]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    congr 1; omega
  case div.isTrue hc | mod.isTrue hc =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    simp only [hb0 hc.2, ↓reduceIte, ofNat_div a b ha' hb', ofNat_umod a b ha' hb']
  case addW.isTrue hc | subW.isTrue hc | mulW.isTrue hc =>
    cases ty <;> simp only [Scalar.hasWrap, reduceCtorEq] at hc <;>
      simp only [Scalar.bytes, Scalar.size, Nat.mul_one, ↓reduceIte, Nat.lt_irrefl,
        show (1 : Nat) < 8 from by decide, show (4 : Nat) < 8 from by decide] at ha hb ⊢ <;>
      first
        | (rw [BitVec.ofNat_add_ofNat, ofNat_mod]; done)
        | (rw [BitVec.ofNat_mul_ofNat, ofNat_mod]; done)
        | (rw [ofNat_sub a b ha' hb', ofNat_mod]; done)
        | (rw [BitVec.ofNat_add_ofNat, mask_ofNat _ 8 (by omega)]; done)
        | (rw [BitVec.ofNat_mul_ofNat, mask_ofNat _ 8 (by omega)]; done)
        | (rw [ofNat_sub a b ha' hb', mask_ofNat _ 8 (by omega)]; congr 1; omega)
        | (rw [BitVec.ofNat_add_ofNat, mask_ofNat _ 32 (by omega)]; done)
        | (rw [BitVec.ofNat_mul_ofNat, mask_ofNat _ 32 (by omega)]; done)
        | (rw [ofNat_sub a b ha' hb', mask_ofNat _ 32 (by omega)]; congr 1; omega)
  case mulHi.isTrue hc =>
    cases ty <;> simp only [reduceCtorEq, beq_iff_eq] at hc
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Scalar.size]
  case shl.isTrue hc =>
    cases ty <;> simp only [Scalar.hasWrap, Scalar.shiftBits, Bool.false_and, reduceCtorEq,
      Bool.true_and] at hc
    all_goals
      have hbw := of_decide_eq_true hc
      simp only [Scalar.bytes, Scalar.size, Nat.mul_one, ↓reduceIte, Nat.lt_irrefl,
        show (1 : Nat) < 8 from by decide, show (4 : Nat) < 8 from by decide, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt (show b < 64 by omega), ofNat_shiftLeft]
      first | rw [ofNat_mod] | rw [mask_ofNat _ 8 (by omega)] | rw [mask_ofNat _ 32 (by omega)]
  case shr.isTrue hc =>
    cases ty <;> simp only [Scalar.hasWrap, Scalar.shiftBits, Bool.false_and, reduceCtorEq,
      Bool.true_and] at hc
    all_goals
      have hb64 : b < 64 := by have := of_decide_eq_true hc; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hb64]
      rw [ofNat_shiftRight a b ha']
  case eq | ne => by_cases hab : a = b <;> simp [hab, ofNat_eq_iff a b ha' hb']
  case lt | le =>
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    by_cases hab : a < b <;> by_cases hab' : a ≤ b <;> simp [hab, hab']

/-- The result type of an operation on any type but `Int32` is not `Int32`. -/
theorem binResult_ne (op : Core.BinOp) {ty : Scalar} (hty : ty ≠ .i32) :
    binResult op ty ≠ .i32 := by
  cases op <;> simp [binResult, hty]

/-- On a 64-bit target a binary operation's Flat code on the operands' words leaves the word of
the Core result. -/
theorem binWord_correct (op : Core.BinOp) (ty : Scalar) (a b : Nat) (v : Val)
    (ha : a < ty.size .w64) (hb : b < ty.size .w64) (h : op.apply .w64 ty a b = some v) :
    binWord op ty (BitVec.ofNat 64 (ty.word a)) (BitVec.ofNat 64 (ty.word b)) =
      BitVec.ofNat 64 ((binResult op ty).word (valNumber v)) := by
  by_cases hty : ty = .i32
  · subst hty; exact binWord_i32 op a b v ha hb h
  rw [Scalar.word_of_ne hty, Scalar.word_of_ne hty, Scalar.word_of_ne (binResult_ne op hty)]
  exact binWord_number op ty a b v hty ha hb h

/-- Setting a slot to the value it holds leaves the frame as it was. -/
theorem Frame.set_same {w : Nat} (frame : Flat.Frame w) (r : Nat) :
    frame.set r (frame.slots r) = frame := by
  simp only [Flat.Frame.set]; congr; funext k; split; · next h => rw [h]
  · rfl

/-- Setting a slot twice keeps the second value. -/
@[simp] theorem Frame.set_set {w : Nat} (frame : Flat.Frame w) (r : Nat) (x y : BitVec w) :
    (frame.set r x).set r y = frame.set r y := by
  simp only [Flat.Frame.set]; congr; funext k; split <;> rfl

/-- Running `canonOf` sets its slot to `canonWord` of the word it holds. -/
theorem exec_canonOf (ctx : Flat.Ctx 64) (fuel : Nat) (s : Scalar) (r : Nat) (st : Flat.State 64) :
    Flat.exec ctx (fuel + 2) (canonOf .w64 s r) st =
      .normal { st with frame := st.frame.set r (canonWord s (st.frame.slots r)) } := by
  unfold canonOf canonWord
  split
  · split
    · simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval]
      simp only [Flat.Frame.set, ↓reduceIte, Flat.State.mk.injEq, Flat.Outcome.normal.injEq,
        Flat.Frame.mk.injEq, and_true]
      funext k; by_cases hk : k = r <;> simp [hk]
    · simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.BinOp.eval]
  · simp [Flat.exec, Flat.execSimple, Frame.set_same]

/-- Masking a word to its low `k` bits leaves the number of those bits. -/
theorem mask_word {w : Nat} (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    x &&& BitVec.ofNat w (2 ^ k - 1) = BitVec.ofNat w (x.toNat % 2 ^ k) := by
  have hp : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hk
  have := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega),
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) hp)]

/-- A scalar that is not a narrow signed one has its number as its word, modulo the word: only an
`Int32` has a word apart from its number, and on a 32-bit target it fills the word. -/
theorem ofNat_word_of_wide {width : Width} {s : Scalar} {n : Nat} (hn : n < s.size width)
    (wide : (s.signed && decide (s.bytes width < width.bytes)) = false) :
    BitVec.ofNat width.bits (s.word n) = BitVec.ofNat width.bits n := by
  by_cases hs : s = .i32
  · subst hs
    have h32 : width.bits = 32 := by
      rcases width.valid with h | h
      · exact h
      · simp only [h, Scalar.bytes, Width.bytes, Scalar.signed, Bool.true_and] at wide
        exact absurd wide (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, h32, Scalar.word]
    simp only [Scalar.size] at hn
    split <;> omega
  · rw [Scalar.word_of_ne hs]

/-- Running `canonOf` on a slot whose low bytes hold a scalar's number sets the slot to the
scalar's word: a narrow unsigned scalar is masked, an `Int32` on a 64-bit target is sign-extended,
and a scalar that fills the word is its word already. -/
theorem exec_canonOf_word {width : Width} (ctx : Flat.Ctx width.bits) (fuel : Nat) (s : Scalar)
    (r n : Nat) (st : Flat.State width.bits)
    (low : (st.frame.slots r).toNat % 2 ^ (8 * s.bytes width) = n) :
    Flat.exec ctx (fuel + 2) (canonOf width s r) st =
      .normal { st with frame := st.frame.set r (BitVec.ofNat width.bits (s.word n)) } := by
  have bytes : width.bits = 8 * width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  unfold canonOf
  split
  · rename_i narrow
    split
    · -- the narrow signed scalar is an `Int32`, on a 64-bit target
      rename_i sg
      have wb : width.bytes ≤ 8 := by rcases width.valid with h | h <;> simp [Width.bytes, h]
      obtain rfl : s = .i32 := by
        cases s <;> simp only [Scalar.signed, Bool.false_eq_true, Scalar.bytes] at sg narrow ⊢
        omega
      obtain ⟨bits, h | rfl⟩ := width
      · simp [Scalar.bytes, Width.bytes, h] at narrow
      simp only [Scalar.bytes, Nat.reduceMul, Nat.reducePow] at low
      simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.Frame.set, ↓reduceIte,
        Scalar.bytes, Nat.reduceMul, Nat.reduceSub, sext_eval, low]
      simp only [Flat.Outcome.normal.injEq, Flat.State.mk.injEq, Flat.Frame.mk.injEq,
        and_true]
      funext k; by_cases hk : k = r <;> simp [hk]
    · have hs : s ≠ .i32 := by rintro rfl; simp [Scalar.signed] at *
      simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.BinOp.eval,
        Scalar.word_of_ne hs]
      rw [mask_word _ _ (by have := narrow; omega), low]
  · -- a scalar that fills the word: the slot holds its number, which is its word modulo the word
    rename_i full
    have lt := (st.frame.slots r).isLt
    have pow : 2 ^ width.bits ≤ 2 ^ (8 * s.bytes width) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at low
    have word : BitVec.ofNat width.bits (s.word n) = st.frame.slots r := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, low]
      by_cases hs : s = .i32
      · subst hs
        have h32 : width.bits = 32 := by
          rcases width.valid with h | h
          · exact h
          · simp only [Scalar.bytes, Width.bytes, h] at full; omega
        have : n < 4294967296 := by
          have : (2 : Nat) ^ width.bits = 4294967296 := by rw [h32]
          omega
        rw [h32]; simp only [Scalar.word]; split <;> omega
      · rw [Scalar.word_of_ne hs, Nat.mod_eq_of_lt (by omega)]
    simp [Flat.exec, Flat.execSimple, word, Frame.set_same]

/-- Running `binCode` sets its destination slot to `binWord` of the operands' words. -/
theorem exec_binCode (ctx : Flat.Ctx 64) (fuel : Nat) (op : Core.BinOp) (ty : Scalar)
    (t : Nat) (a b : Flat.Operand) (st : Flat.State 64) :
    Flat.exec ctx (fuel + 3) (binCode .w64 op ty t a b) st =
      .normal { st with
        frame := st.frame.set t (binWord op ty (a.eval st.frame) (b.eval st.frame)) } := by
  rcases hm : binOpOf .w64 op ty with ⟨fop, _ | m⟩
  · simp [binCode, binWord, hm, Flat.exec, Flat.execSimple]
  · simp only [binCode, binWord, hm, Flat.exec, Flat.execSimple]
    split
    · rw [exec_canonOf]; simp [Flat.Frame.set]
      funext k; by_cases hk : k = t <;> simp [hk]
    · simp [Flat.exec, Flat.execSimple, Flat.Frame.set, Flat.Operand.eval, Flat.BinOp.eval]
      funext k; by_cases hk : k = t <;> simp [hk]

end Millipede.Lower
