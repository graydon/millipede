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

/-- Inputs for an `Int32` binary operation on a 64-bit target. This is data. -/
private structure I32BinCase where
  /-- the Core binary operator -/
  op : Core.BinOp
  /-- the left operand's natural number -/
  a : Nat
  /-- the right operand's natural number -/
  b : Nat
  /-- the Core result value -/
  v : Val

/-- Both operands of an `Int32` binary operation lie below `2 ^ 32`. This is proof-only evidence. -/
private structure I32BinBounds (c : I32BinCase) : Prop where
  /-- the left operand fits in 32 bits -/
  ha : c.a < 2 ^ 32
  /-- the right operand fits in 32 bits -/
  hb : c.b < 2 ^ 32

/-- Signed 32-bit addition, subtraction, and multiplication on 64-bit words match Core. -/
private theorem binWord_i32_arith (c : I32BinCase) (hop : c.op = .add ∨ c.op = .sub ∨ c.op = .mul)
    (h : c.op.applySigned .w64 .i32 c.a c.b = some c.v) :
    binWord .w64 c.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.a))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.b)) =
      BitVec.ofNat Width.w64.bits ((binResult c.op .i32).word .w64 (valNumber c.v)) := by
  have h64 : Width.w64.bits = 64 := rfl
  have h_ofNat :
    ∀ (s : Scalar) (n : Nat),
      BitVec.ofNat Width.w64.bits (s.word .w64 n) = BitVec.ofInt Width.w64.bits (s.toInt .w64 n) :=
    ofNat_word64
  rcases c with ⟨op, a, b, v⟩
  dsimp only at hop h ⊢
  rcases hop with rfl | rfl | rfl
  all_goals
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    rotate_left
    · cases h
    rename_i hc
    obtain rfl := Option.some.inj h
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval]
    rw [h_ofNat, h_ofNat, h_ofNat, Scalar.toInt_ofInt hc]
  · exact (BitVec.ofInt_add _ _).symm
  · exact BitVec.eq_of_toInt_eq (by simp [h64, BitVec.toInt_sub, BitVec.toInt_ofInt])
  · exact (BitVec.ofInt_mul _ _).symm

/-- Signed division, remainder, and arithmetic right shift on sign-extended 64-bit `Int32` words. -/
private theorem binWord_i32_divModShr (c : I32BinCase) (bnds : I32BinBounds c)
    (hop : c.op = .div ∨ c.op = .mod ∨ c.op = .shr)
    (h : c.op.applySigned .w64 .i32 c.a c.b = some c.v) :
    binWord .w64 c.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.a))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.b)) =
      BitVec.ofNat Width.w64.bits ((binResult c.op .i32).word .w64 (valNumber c.v)) := by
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
  rcases c with ⟨op, a, b, v⟩
  have ha : a < 2 ^ 32 := bnds.ha
  have hb : b < 2 ^ 32 := bnds.hb
  clear bnds
  dsimp only at hop h ⊢
  have xa :
    (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 a)).toInt = Scalar.toInt .w64 .i32 a :=
    toInt_word_i32 a ha
  have xb :
    (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b)).toInt = Scalar.toInt .w64 .i32 b :=
    toInt_word_i32 b hb
  have y0 : Scalar.toInt .w64 .i32 b ≠ 0 → b ≠ 0 := fun hne hz => by
    subst hz
    simp [toInt_i32] at hne
  have hite {f : BitVec Width.w64.bits → BitVec Width.w64.bits → BitVec Width.w64.bits}
    (hb0 : b ≠ 0) :
    (if BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b) = 0 then 0
      else
        f (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 a))
          (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b))) =
      f (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 a))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b)) :=
    ite_eq_right (word_i32_ne_zero hb hb0)
  rcases hop with rfl | rfl | rfl
  all_goals
    simp only [BinOp.applySigned, Scalar.result] at h
    split at h
    rotate_left
    · cases h
    rename_i hc
    obtain rfl := Option.some.inj h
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
  · have hsh : (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b)).toNat % Width.w64.bits = b :=
      word_i32_mod64 (by simpa [Scalar.shiftBits] using of_decide_eq_true hc)
    rw [hsh, h_toNat_mod32, BitVec.toInt_sshiftRight, xa]
    rfl

/-- On a 64-bit target the Flat code of a signed operation on two `Int32` words leaves the word of
the Core result. -/
private theorem binWord_i32_signed (c : I32BinCase) (bnds : I32BinBounds c)
    (hs : c.op.isSigned = true) (h : c.op.applySigned .w64 .i32 c.a c.b = some c.v) :
    binWord .w64 c.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.a))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.b)) =
      BitVec.ofNat Width.w64.bits ((binResult c.op .i32).word .w64 (valNumber c.v)) := by
  have h64 : Width.w64.bits = 64 := rfl
  rcases c with ⟨op, a, b, v⟩
  have ha : a < 2 ^ 32 := bnds.ha
  have hb : b < 2 ^ 32 := bnds.hb
  dsimp only at hs h ⊢
  cases op <;> simp only [BinOp.isSigned] at hs <;> try cases hs
  case add => exact binWord_i32_arith ⟨.add, a, b, v⟩ (.inl rfl) h
  case sub => exact binWord_i32_arith ⟨.sub, a, b, v⟩ (.inr (.inl rfl)) h
  case mul => exact binWord_i32_arith ⟨.mul, a, b, v⟩ (.inr (.inr rfl)) h
  case div => exact binWord_i32_divModShr ⟨.div, a, b, v⟩ bnds (.inl rfl) h
  case mod => exact binWord_i32_divModShr ⟨.mod, a, b, v⟩ bnds (.inr (.inl rfl)) h
  case shr => exact binWord_i32_divModShr ⟨.shr, a, b, v⟩ bnds (.inr (.inr rfl)) h
  case lt | le =>
    clear bnds
    have xa :
      (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 a)).toInt = Scalar.toInt .w64 .i32 a :=
      toInt_word_i32 a ha
    have xb :
      (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b)).toInt = Scalar.toInt .w64 .i32 b :=
      toInt_word_i32 b hb
    simp only [BinOp.applySigned, Option.some.injEq] at h
    subst h
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed, ↓reduceIte,
      ne_eq, reduceCtorEq, not_false_eq_true, Scalar.word_of_ne]
    split <;> rename_i hc <;> (try rw [BitVec.slt_iff_toInt_lt, xa, xb] at hc) <;>
      (try rw [BitVec.sle_iff_toInt_le, xa, xb] at hc) <;>
      simp [hc] <;>
      exact BitVec.eq_of_toNat_eq (by simp [h64])

/-- On a 64-bit target the Flat code of `eq` or `ne` on two `Int32` words leaves the word of the
Core result. -/
private theorem binWord_i32_eq (c : I32BinCase) (bnds : I32BinBounds c)
    (he : c.op = .eq ∨ c.op = .ne) (h : c.op.applyNat .w64 .i32 c.a c.b = some c.v) :
    binWord .w64 c.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.a))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.b)) =
      BitVec.ofNat Width.w64.bits ((binResult c.op .i32).word .w64 (valNumber c.v)) := by
  have h64 : Width.w64.bits = 64 := rfl
  rcases c with ⟨op, a, b, v⟩
  have la := word_i32_lt bnds.ha
  have lb := word_i32_lt bnds.hb
  clear bnds
  dsimp only at he h ⊢
  have hne : (Scalar.word .w64 .i32 a = Scalar.word .w64 .i32 b) ↔ a = b := by
    simp only [Scalar.word, h64]
    split <;> split <;> omega
  have heq :
    (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 a) =
        BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b)) ↔
      a = b :=
    (ofNat_eq_iff (w := 64) _ _ la lb).trans hne
  rcases he with rfl | rfl <;>
    ( simp only [BinOp.applyNat, Option.some.injEq] at h
      subst h
      simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, ne_eq, reduceCtorEq,
        not_false_eq_true, Scalar.word_of_ne]
      by_cases hab : a = b)
  all_goals
    first
    | ( subst hab
        simp)
    | ( have hc :
          ¬(BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 a) =
              BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b)) :=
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
private theorem binWord_i32_bits (c : I32BinCase) (bnds : I32BinBounds c)
    (hop : c.op = .band ∨ c.op = .bor ∨ c.op = .bxor)
    (h : c.op.applyNat .w64 .i32 c.a c.b = some c.v) :
    binWord .w64 c.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.a))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.b)) =
      BitVec.ofNat Width.w64.bits ((binResult c.op .i32).word .w64 (valNumber c.v)) := by
  have h64 : Width.w64.bits = 64 := rfl
  rcases c with ⟨op, a, b, v⟩
  have ha : a < 2 ^ 32 := bnds.ha
  have hb : b < 2 ^ 32 := bnds.hb
  clear bnds
  dsimp only at hop h ⊢
  have wa := word_i32_mod ha
  have wb := word_i32_mod hb
  have la := word_i32_lt ha
  have lb := word_i32_lt hb
  rcases hop with rfl | rfl | rfl <;>
    ( simp only [BinOp.applyNat, Scalar.result, Scalar.hasBits, ↓reduceIte, Option.some.injEq] at h
      subst h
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
private theorem binWord_i32_wrap (c : I32BinCase) (bnds : I32BinBounds c)
    (hop : c.op = .shl ∨ c.op = .addW ∨ c.op = .subW ∨ c.op = .mulW)
    (h : c.op.applyNat .w64 .i32 c.a c.b = some c.v) :
    binWord .w64 c.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.a))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.b)) =
      BitVec.ofNat Width.w64.bits ((binResult c.op .i32).word .w64 (valNumber c.v)) := by
  rcases c with ⟨op, a, b, v⟩
  have h64 : Width.w64.bits = 64 := rfl
  have wa := word_i32_mod bnds.ha
  have wb := word_i32_mod bnds.hb
  have la := word_i32_lt bnds.ha
  have lb := word_i32_lt bnds.hb
  have size : Scalar.size .w64 .i32 = 2 ^ 32 := rfl
  clear bnds
  dsimp only at wa wb la lb hop h ⊢
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [BinOp.applyNat, Scalar.result, Scalar.hasWrap, ↓reduceIte, Option.some.injEq,
      Bool.true_and] at h
  case' inl =>
    split at h
    rotate_left
    · cases h
    simp only [Option.some.injEq] at h
  all_goals
    obtain ⟨n, hn, rfl⟩ : ∃ n, _ = n ∧ Val.scalar .i32 n = v := ⟨_, rfl, h⟩
    simp only [binWord, binOpOf, binResult, valNumber, Flat.BinOp.eval, Scalar.signed, Scalar.bytes,
      Width.bytes, h64, ↓reduceIte, show (4 : Nat) < 8 from by decide]
    try rw [canonWord_i32_and]
    try
      rw [show
          ∀ w : BitVec Width.w64.bits,
            canonWord .w64 .i32 w =
              BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 (w.toNat % 2 ^ 32))
          from canonWord_i32]
    refine congrArg (fun n => BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 n)) ?_
    rw [← hn]
  · have hmod64 : (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 b)).toNat % 64 = b :=
      word_i32_mod64 (by simpa [Scalar.shiftBits] using of_decide_eq_true ‹_›)
    rw [size, hmod64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt la,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, wa,
      Nat.mul_mod_mod]
  · rw [size, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb]
    simp only [Nat.reducePow]
    omega
  · rw [size, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb]
    simp only [Nat.reducePow]
    omega
  · rw [size, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt la,
      Nat.mod_eq_of_lt lb, Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, wa, wb]

/-- On a 64-bit target the Flat code of an operation on two `Int32` words leaves the word of
the Core result. -/
private theorem binWord_i32 (c : I32BinCase) (bnds : I32BinBounds c)
    (h : c.op.apply .w64 .i32 c.a c.b = some c.v) :
    binWord .w64 c.op .i32 (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.a))
        (BitVec.ofNat Width.w64.bits (Scalar.word .w64 .i32 c.b)) =
      BitVec.ofNat Width.w64.bits ((binResult c.op .i32).word .w64 (valNumber c.v)) := by
  by_cases hs : c.op.isSigned = true
  · simp only [BinOp.apply, hs, Scalar.signed, Bool.and_self, ↓reduceIte] at h
    exact binWord_i32_signed c bnds hs h
  rcases c with ⟨op, a, b, v⟩
  dsimp only at hs h ⊢
  simp only [BinOp.apply, Bool.eq_false_iff.mpr hs, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte] at h
  cases op <;> simp only [BinOp.isSigned] at hs <;> try exact absurd trivial hs
  case eq => exact binWord_i32_eq ⟨.eq, a, b, v⟩ bnds (Or.inl rfl) h
  case ne => exact binWord_i32_eq ⟨.ne, a, b, v⟩ bnds (Or.inr rfl) h
  case band => exact binWord_i32_bits ⟨.band, a, b, v⟩ bnds (.inl rfl) h
  case bor => exact binWord_i32_bits ⟨.bor, a, b, v⟩ bnds (.inr (.inl rfl)) h
  case bxor => exact binWord_i32_bits ⟨.bxor, a, b, v⟩ bnds (.inr (.inr rfl)) h
  case shl => exact binWord_i32_wrap ⟨.shl, a, b, v⟩ bnds (.inl rfl) h
  case addW => exact binWord_i32_wrap ⟨.addW, a, b, v⟩ bnds (.inr (.inl rfl)) h
  case subW => exact binWord_i32_wrap ⟨.subW, a, b, v⟩ bnds (.inr (.inr (.inl rfl))) h
  case mulW => exact binWord_i32_wrap ⟨.mulW, a, b, v⟩ bnds (.inr (.inr (.inr rfl))) h
  case mulHi => simp [BinOp.applyNat, Scalar.result] at h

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

/-- Inputs for a binary operation on any single-word scalar type. This is data. -/
private structure ScalarBinCase where
  /-- the Core binary operator -/
  op : Core.BinOp
  /-- the operand scalar type -/
  ty : Scalar
  /-- the left operand's natural number -/
  a : Nat
  /-- the right operand's natural number -/
  b : Nat
  /-- the Core result value -/
  v : Val

/-- Side conditions for a single-word binary operation that is not 32-bit signed on 64-bit. This
is proof-only evidence. -/
private structure ScalarBinBounds (width : Width) (c : ScalarBinCase) : Prop where
  /-- the type is not `Int32` on a 64-bit target -/
  hfull : ¬(c.ty = .i32 ∧ width.bits = 64)
  /-- the scalar fits in one machine word -/
  small : c.ty.bytes width ≤ width.bytes
  /-- the left operand lies below the scalar's modulus -/
  ha : c.a < c.ty.size width
  /-- the right operand lies below the scalar's modulus -/
  hb : c.b < c.ty.size width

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
private theorem binWord_signed {width : Width} (c : ScalarBinCase) (bnds : ScalarBinBounds width c)
    (signed : (c.ty.signed && c.op.isSigned) = true)
    (h : c.op.applySigned width c.ty c.a c.b = some c.v) :
    binWord width c.op c.ty (BitVec.ofNat width.bits c.a) (BitVec.ofNat width.bits c.b) =
      BitVec.ofNat width.bits (valNumber c.v) := by
  rcases c with ⟨op, ty, a, b, v⟩
  have hsgn_and := Bool.and_eq_true_iff.mp signed
  have hty := full_signed_ty bnds.hfull bnds.small hsgn_and.1
  have ha' : a < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.ha (scalar_size_le bnds.small)
  have hb' : b < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.hb (scalar_size_le bnds.small)
  rw [binWord_of_ne bnds.hfull]
  clear bnds
  dsimp only at signed h hsgn_and hty ⊢
  have hb0 : b ≠ 0 → ¬BitVec.ofNat width.bits b = 0 := fun hne hz =>
    hne ((ofNat_eq_iff b 0 hb' (Nat.two_pow_pos _)).1 hz)
  have hshift : ty.shiftBits = width.bits := by
    rcases hty with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;> simp [Scalar.shiftBits, hw]
  have hlt : ¬(ty.bytes width < width.bytes) := by
    rcases hty with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;> simp [Scalar.bytes, Width.bytes, hw]
  have hsgn : ty.signed = true := hsgn_and.1
  cases op <;> simp only [BinOp.isSigned, Bool.and_true, Bool.and_false, reduceCtorEq] at signed <;>
    simp only [BinOp.applySigned, Scalar.result] at h <;>
    (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;>
    (try obtain rfl := Option.some.inj h) <;>
    simp only [binOpOf, Flat.BinOp.eval, valNumber, hlt, hsgn, ↓reduceIte, ofNat_ofInt_full hty,
      BitVec.ofInt_add, BitVec.ofInt_mul, ← ofNat_eq_ofInt_full hty a ha',
      ← ofNat_eq_ofInt_full hty b hb']
  case lt |
    le =>
    simp only [BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, toInt_ofNat_full hty a ha',
      toInt_ofNat_full hty b hb']
    split <;> rename_i hc <;> simp [hc]
  case div.isTrue hc | mod.isTrue
    hc =>
    have hbne : ¬BitVec.ofNat width.bits b = 0 :=
      hb0 fun hz => by
        subst hz
        simp [Scalar.toInt] at hc
    simp only [hbne, ↓reduceIte]
    first
    | ( apply BitVec.eq_of_toInt_eq
        simp [BitVec.toInt_sdiv, BitVec.toInt_ofInt, toInt_ofNat_full hty a ha',
          toInt_ofNat_full hty b hb']
        done)
    |
      rw [← toInt_ofNat_full hty a ha', ← toInt_ofNat_full hty b hb', ← BitVec.toInt_srem,
        BitVec.ofInt_toInt]
  case shr.isTrue
    hc =>
    have hc : b < width.bits := by simpa [hshift] using of_decide_eq_true hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hc, ← toInt_ofNat_full hty a ha',
      ← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]
  case sub =>
    exact
      BitVec.eq_of_toInt_eq
        (by
          simp [BitVec.toInt_sub, BitVec.toInt_ofInt, toInt_ofNat_full hty a ha',
            toInt_ofNat_full hty b hb'])

/-- Wrapping arithmetic on single-word types whose words are their numbers matches Core. -/
private theorem binWord_number_wrap {width : Width} (c : ScalarBinCase)
    (bnds : ScalarBinBounds width c) (hop : c.op = .addW ∨ c.op = .subW ∨ c.op = .mulW)
    (h : c.op.applyNat width c.ty c.a c.b = some c.v) :
    binWord width c.op c.ty (BitVec.ofNat width.bits c.a) (BitVec.ofNat width.bits c.b) =
      BitVec.ofNat width.bits (valNumber c.v) := by
  rcases c with ⟨op, ty, a, b, v⟩
  have small : ty.bytes width ≤ width.bytes := bnds.small
  have ha : a < ty.size width := bnds.ha
  have hb : b < ty.size width := bnds.hb
  have hfull : ¬(ty = .i32 ∧ width.bits = 64) := bnds.hfull
  clear bnds
  dsimp only at hop h ⊢
  have ha' : a < 2 ^ width.bits := Nat.lt_of_lt_of_le ha (scalar_size_le small)
  have hb' : b < 2 ^ width.bits := Nat.lt_of_lt_of_le hb (scalar_size_le small)
  rw [binWord_of_ne hfull]
  rcases hop with rfl | rfl | rfl <;>
    ( simp only [BinOp.applyNat, Scalar.result] at h
      split at h
      · rename_i hc
        obtain rfl := Option.some.inj h
        simp only [binOpOf, Flat.BinOp.eval, valNumber]
        rcases width.valid with hw | hw <;> cases ty <;>
          simp only [Scalar.hasWrap, reduceCtorEq] at hc <;>
          simp only [Scalar.bytes, Width.bytes, Scalar.size, hw, Nat.mul_one, ↓reduceIte,
            Nat.lt_irrefl, show (1 : Nat) < 8 from by decide, show (4 : Nat) < 8 from by decide,
            show (1 : Nat) < 4 from by decide] at small ha hb ⊢ <;>
          (try omega) <;>
          (first
            | rw [BitVec.ofNat_add_ofNat]
            | rw [BitVec.ofNat_mul_ofNat]
            | rw [ofNat_sub a b ha' hb']) <;>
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
private theorem binWord_number_shift {width : Width} (c : ScalarBinCase)
    (bnds : ScalarBinBounds width c) (hop : c.op = .shl ∨ (c.op = .shr ∧ c.ty.signed = false))
    (h : c.op.applyNat width c.ty c.a c.b = some c.v) :
    binWord width c.op c.ty (BitVec.ofNat width.bits c.a) (BitVec.ofNat width.bits c.b) =
      BitVec.ofNat width.bits (valNumber c.v) := by
  rcases c with ⟨op, ty, a, b, v⟩
  have small : ty.bytes width ≤ width.bytes := bnds.small
  have ha' : a < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.ha (scalar_size_le small)
  have hb' : b < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.hb (scalar_size_le small)
  have hfull : ¬(ty = .i32 ∧ width.bits = 64) := bnds.hfull
  clear bnds
  dsimp only at hop h ⊢
  rw [binWord_of_ne hfull]
  rcases hop with rfl | ⟨rfl, unsigned⟩ <;>
    ( simp only [BinOp.applyNat, Scalar.result] at h
      split at h
      · rename_i hc
        obtain rfl := Option.some.inj h
        simp only [binOpOf, Flat.BinOp.eval, valNumber]
        try simp only [unsigned, Bool.false_eq_true, ↓reduceIte]
        rcases width.valid with hw | hw <;> cases ty <;>
          simp only [Scalar.hasWrap, Scalar.shiftBits, Bool.false_and, reduceCtorEq,
            Bool.true_and] at hc
        all_goals
          have hbw := of_decide_eq_true hc
          rw [hw] at ha' hb' ⊢
          simp only [Scalar.bytes, Width.bytes, Scalar.size, hw, Nat.mul_one, ↓reduceIte,
            Nat.lt_irrefl, show (1 : Nat) < 8 from by decide, show (4 : Nat) < 8 from by decide,
            show (1 : Nat) < 4 from by decide] at small ⊢
          first
          | omega
          | ( simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb']
              try
                have hbm32 : b % 32 = b := Nat.mod_eq_of_lt (by omega)
                rw [hbm32]
              try
                have hbm64 : b % 64 = b := Nat.mod_eq_of_lt (by omega)
                rw [hbm64]
              first
              | ( rw [ofNat_shiftLeft]
                  first
                  | rw [ofNat_mod]
                  | rw [mask_ofNat _ 8 (by omega)]
                  | rw [mask_ofNat _ 32 (by omega)])
              | rw [ofNat_shiftRight a b ha'])
      · cases h)

/-- Comparisons on single-word types whose words are their numbers match Core. -/
private theorem binWord_number_cmp {width : Width} (c : ScalarBinCase)
    (bnds : ScalarBinBounds width c)
    (hop : c.op = .eq ∨ c.op = .ne ∨ (c.op = .lt ∨ c.op = .le) ∧ c.ty.signed = false)
    (h : c.op.applyNat width c.ty c.a c.b = some c.v) :
    binWord width c.op c.ty (BitVec.ofNat width.bits c.a) (BitVec.ofNat width.bits c.b) =
      BitVec.ofNat width.bits (valNumber c.v) := by
  rcases c with ⟨op, ty, a, b, v⟩
  have ha' : a < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.ha (scalar_size_le bnds.small)
  have hb' : b < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.hb (scalar_size_le bnds.small)
  have hfull : ¬(ty = .i32 ∧ width.bits = 64) := bnds.hfull
  clear bnds
  simp only at hop h ⊢
  rw [binWord_of_ne hfull]
  rcases hop with rfl | rfl | ⟨rfl | rfl, unsigned⟩
  · simp only [BinOp.applyNat, Option.some.injEq] at h
    subst h
    simp only [binOpOf, Flat.BinOp.eval, valNumber]
    by_cases hab : a = b <;> simp [hab, ofNat_eq_iff a b ha' hb']
  · simp only [BinOp.applyNat, Option.some.injEq] at h
    subst h
    simp only [binOpOf, Flat.BinOp.eval, valNumber]
    by_cases hab : a = b <;> simp [hab, ofNat_eq_iff a b ha' hb']
  · simp only [BinOp.applyNat, Option.some.injEq] at h
    subst h
    simp only [binOpOf, Flat.BinOp.eval, valNumber, unsigned, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    by_cases hab : a < b <;> simp [hab]
  · simp only [BinOp.applyNat, Option.some.injEq] at h
    subst h
    simp only [binOpOf, Flat.BinOp.eval, valNumber, unsigned, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    by_cases hab : a ≤ b <;> simp [hab]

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
private theorem binWord_number_divMulHi {width : Width} (c : ScalarBinCase)
    (bnds : ScalarBinBounds width c)
    (hop : (c.op = .div ∨ c.op = .mod) ∧ c.ty.signed = false ∨ c.op = .mulHi)
    (h : c.op.applyNat width c.ty c.a c.b = some c.v) :
    binWord width c.op c.ty (BitVec.ofNat width.bits c.a) (BitVec.ofNat width.bits c.b) =
      BitVec.ofNat width.bits (valNumber c.v) := by
  rcases c with ⟨op, ty, a, b, v⟩
  have hfull : ¬(ty = .i32 ∧ width.bits = 64) := bnds.hfull
  have small : ty.bytes width ≤ width.bytes := bnds.small
  have ha' : a < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.ha (scalar_size_le small)
  have hb' : b < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.hb (scalar_size_le small)
  clear bnds
  simp only at hop h ⊢
  rw [binWord_of_ne hfull]
  have hb0 : b ≠ 0 → ¬BitVec.ofNat width.bits b = 0 := fun hne hz =>
    hne ((ofNat_eq_iff b 0 hb' (Nat.two_pow_pos _)).1 hz)
  rcases hop with ⟨rfl | rfl, unsigned⟩ | rfl
  · simp only [BinOp.applyNat, Scalar.result] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      simp only [binOpOf, Flat.BinOp.eval, valNumber, unsigned, Bool.false_eq_true, ↓reduceIte,
        hb0 hc.2, ofNat_div a b ha' hb']
    · cases h
  · simp only [BinOp.applyNat, Scalar.result] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      simp only [binOpOf, Flat.BinOp.eval, valNumber, unsigned, Bool.false_eq_true, ↓reduceIte,
        hb0 hc.2, ofNat_umod a b ha' hb']
    · cases h
  · simp only [BinOp.applyNat, Scalar.result] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      cases ty <;> simp only [reduceCtorEq, beq_iff_eq] at hc
      rcases width.valid with hw | hw
      · simp [Scalar.bytes, Width.bytes, hw] at small
      · rw [hw] at ha' hb' ⊢
        simp only [binOpOf, Flat.BinOp.eval, valNumber, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha',
          Nat.mod_eq_of_lt hb', Scalar.size]
    · cases h

/-- A binary operation's Flat code on any single-word type not sign-extended (`¬(ty = .i32 ∧
width.bits = 64)`), whose words are its numbers, leaves the Core result's number. -/
private theorem binWord_number {width : Width} (c : ScalarBinCase) (bnds : ScalarBinBounds width c)
    (h : c.op.apply width c.ty c.a c.b = some c.v) :
    binWord width c.op c.ty (BitVec.ofNat width.bits c.a) (BitVec.ofNat width.bits c.b) =
      BitVec.ofNat width.bits (valNumber c.v) := by
  by_cases signed : (c.ty.signed && c.op.isSigned) = true
  · exact binWord_signed c bnds signed (by simpa [BinOp.apply, signed] using h)
  rw [BinOp.apply_of_nat (by simpa using signed)] at h
  rcases c with ⟨op, ty, a, b, v⟩
  have hfull : ¬(ty = .i32 ∧ width.bits = 64) := bnds.hfull
  have small : ty.bytes width ≤ width.bytes := bnds.small
  have ha' : a < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.ha (scalar_size_le small)
  have hb' : b < 2 ^ width.bits := Nat.lt_of_lt_of_le bnds.hb (scalar_size_le small)
  simp only at signed h ⊢
  have unsigned : op.isSigned = true → ty.signed = false := fun hop => by simpa [hop] using signed
  cases op
  case addW => exact binWord_number_wrap ⟨.addW, ty, a, b, v⟩ bnds (.inl rfl) h
  case subW => exact binWord_number_wrap ⟨.subW, ty, a, b, v⟩ bnds (.inr (.inl rfl)) h
  case mulW => exact binWord_number_wrap ⟨.mulW, ty, a, b, v⟩ bnds (.inr (.inr rfl)) h
  case shl => exact binWord_number_shift ⟨.shl, ty, a, b, v⟩ bnds (.inl rfl) h
  case shr => exact binWord_number_shift ⟨.shr, ty, a, b, v⟩ bnds (.inr ⟨rfl, unsigned rfl⟩) h
  case eq => exact binWord_number_cmp ⟨.eq, ty, a, b, v⟩ bnds (.inl rfl) h
  case ne => exact binWord_number_cmp ⟨.ne, ty, a, b, v⟩ bnds (.inr (.inl rfl)) h
  case lt =>
    exact binWord_number_cmp ⟨.lt, ty, a, b, v⟩ bnds (.inr (.inr ⟨.inl rfl, unsigned rfl⟩)) h
  case le =>
    exact binWord_number_cmp ⟨.le, ty, a, b, v⟩ bnds (.inr (.inr ⟨.inr rfl, unsigned rfl⟩)) h
  case div =>
    exact binWord_number_divMulHi ⟨.div, ty, a, b, v⟩ bnds (.inl ⟨.inl rfl, unsigned rfl⟩) h
  case mod =>
    exact binWord_number_divMulHi ⟨.mod, ty, a, b, v⟩ bnds (.inl ⟨.inr rfl, unsigned rfl⟩) h
  case mulHi => exact binWord_number_divMulHi ⟨.mulHi, ty, a, b, v⟩ bnds (.inr rfl) h
  all_goals
    clear bnds
    rw [binWord_of_ne hfull]
    simp only [BinOp.applyNat, Scalar.result] at h
    split at h
    rotate_left
    · cases h
    obtain rfl := Option.some.inj h
    simp only [binOpOf, Flat.BinOp.eval, valNumber, signed_narrow_mask_none hfull small]
  case neg.add.isTrue => exact BitVec.ofNat_add_ofNat a b
  case neg.mul.isTrue => exact BitVec.ofNat_mul_ofNat a b
  case neg.band.isTrue => exact BitVec.ofNat_and.symm
  case neg.bor.isTrue => exact BitVec.ofNat_or.symm
  case neg.bxor.isTrue => exact BitVec.ofNat_xor.symm
  case neg.sub.isTrue hc =>
    rw [ofNat_sub a b ha' hb', ← ofNat_mod]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [show a + 2 ^ width.bits - b = (a - b) + 2 ^ width.bits by omega, Nat.add_mod_right,
      ofNat_mod]

/-- The result type of an operation on any type but `Int32` is not `Int32`. -/
private theorem binResult_ne (op : Core.BinOp) {ty : Scalar} (hty : ty ≠ .i32) :
    binResult op ty ≠ .i32 := by cases op <;> simp [binResult, hty]

/-- A binary operation's Flat code on the operands' words leaves the word of the Core result for
any single-word scalar. -/
-- readability-allow: binders (public API called positionally by Compile/LowerSimValueProofs.lean)
public theorem binWord_correct {width : Width} (op : Core.BinOp) (ty : Scalar) (a b : Nat) (v : Val)
    (small : ty.bytes width ≤ width.bytes) (ha : a < ty.size width) (hb : b < ty.size width)
    (h : op.apply width ty a b = some v) :
    binWord width op ty (BitVec.ofNat width.bits (ty.word width a))
        (BitVec.ofNat width.bits (ty.word width b)) =
      BitVec.ofNat width.bits ((binResult op ty).word width (valNumber v)) := by
  by_cases hty : ty = .i32 ∧ width.bits = 64
  · obtain ⟨rfl, hw⟩ := hty
    obtain rfl : width = .w64 := by
      cases width
      subst hw
      rfl
    exact binWord_i32 ⟨op, a, b, v⟩ ⟨ha, hb⟩ h
  have h1 : ty.word width a = a := by
    by_cases h32 : ty = .i32
    · subst h32
      have hw : width.bits = 32 := by
        rcases width.valid with hw | hw
        · exact hw
        · exact absurd ⟨rfl, hw⟩ hty
      simp [Scalar.word, hw]
    · exact Scalar.word_of_ne width h32 a
  have h2 : ty.word width b = b := by
    by_cases h32 : ty = .i32
    · subst h32
      have hw : width.bits = 32 := by
        rcases width.valid with hw | hw
        · exact hw
        · exact absurd ⟨rfl, hw⟩ hty
      simp [Scalar.word, hw]
    · exact Scalar.word_of_ne width h32 b
  have h3 : (binResult op ty).word width (valNumber v) = valNumber v := by
    by_cases h32 : binResult op ty = .i32
    · have hw : width.bits = 32 := by
        rcases width.valid with hw | hw
        · exact hw
        · cases op <;> simp [binResult] at h32 <;> exact absurd ⟨h32, hw⟩ hty
      rw [h32]
      simp [Scalar.word, hw]
    · exact Scalar.word_of_ne width h32 _
  rw [h1, h2, h3]
  exact binWord_number ⟨op, ty, a, b, v⟩ ⟨hty, small, ha, hb⟩ h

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

/-- Running `canonOf` on a slot whose low bytes hold a scalar's number sets the slot to the
scalar's word: a narrow unsigned scalar is masked, an `Int32` on a 64-bit target is sign-extended,
and a scalar that fills the word is its word already. -/
-- readability-allow: binders (public API called positionally by five LowerSim* modules)
public theorem exec_canonOf_word {width : Width} (ctx : Flat.Ctx width.bits) (fuel : Nat)
    (s : Scalar) (r n : Nat) (st : Flat.State width.bits)
    (low : (st.frame.slots r).toNat % 2 ^ (8 * s.bytes width) = n) :
    Flat.exec ctx (fuel + 2) (canonOf width s r) st =
      .normal { st with frame := st.frame.set r (BitVec.ofNat width.bits (s.word width n)) } := by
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
-- readability-allow: binders (public API called positionally by Compile/LowerSimValueProofs.lean)
public theorem exec_binCode {width : Width} (ctx : Flat.Ctx width.bits) (fuel : Nat)
    (op : Core.BinOp) (ty : Scalar) (t : Nat) (a b : Flat.Operand) (st : Flat.State width.bits) :
    Flat.exec ctx (fuel + 3) (binCode width op ty t a b) st =
      .normal
        { st with
          frame := st.frame.set t (binWord width op ty (a.eval st.frame) (b.eval st.frame)) } := by
  rcases hm : binOpOf width op ty with ⟨fop, _ | m⟩
  · simp [binCode, binWord, hm, Flat.exec, Flat.execSimple]
  · simp only [binCode, binWord, hm, Flat.exec, Flat.execSimple]
    split
    · rw [exec_canonOf]
      simp [Flat.Frame.set]
      funext k
      by_cases hk : k = t <;> simp [hk]
    · simp [Flat.exec, Flat.execSimple, Flat.Frame.set, Flat.Operand.eval, Flat.BinOp.eval]
      funext k
      by_cases hk : k = t <;> simp [hk]

end Millipede.Lower
