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

/-- The word that the Flat code of a binary operation leaves: the operation, then its mask. -/
def binWord (op : Core.BinOp) (ty : Scalar) (a b : BitVec 64) : BitVec 64 :=
  match binOpOf .w64 op ty with
  | (fop, none) => fop.eval a b
  | (fop, some m) => fop.eval a b &&& BitVec.ofNat 64 m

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

/-- On a 64-bit target the Flat code of a signed operation on two `Int64` numbers leaves the Core
result's number: the plain arithmetic wraps as the word does, and the division, remainder, shift
and comparisons read the words as integers. -/
theorem binWord_signed (op : Core.BinOp) (ty : Scalar) (a b : Nat) (v : Val)
    (ha : a < ty.size .w64) (hb : b < ty.size .w64) (signed : (ty.signed && op.isSigned) = true)
    (h : op.applySigned .w64 ty a b = some v) :
    binWord op ty (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (valNumber v) := by
  -- the only signed type is `Int64`, whose words are its numbers
  obtain rfl : ty = .i64 := by cases ty <;> simp_all [Scalar.signed]
  simp only [Scalar.size] at ha hb
  have hb0 : b ≠ 0 → ¬BitVec.ofNat 64 b = 0 :=
    fun hne hz => hne ((ofNat_eq_iff b 0 hb (by decide)).1 hz)
  have hy : Scalar.toInt .w64 .i64 b = 0 → b = 0 := by
    rw [← toInt_ofNat_i64 b hb]; intro hz
    exact (ofNat_eq_iff b 0 hb (by decide)).1 (BitVec.toInt_inj.1 (by simpa using hz))
  cases op <;> simp only [BinOp.isSigned, Bool.and_true, Bool.and_false, reduceCtorEq] at signed <;>
    simp only [BinOp.applySigned, Scalar.result] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;> (try obtain rfl := Option.some.inj h) <;>
    simp only [binWord, binOpOf, Flat.BinOp.eval, valNumber, Scalar.signed, ↓reduceIte,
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

/-- On a 64-bit target a binary operation's Flat code leaves the Core result's number. -/
theorem binWord_correct (op : Core.BinOp) (ty : Scalar) (a b : Nat) (v : Val)
    (ha : a < ty.size .w64) (hb : b < ty.size .w64) (h : op.apply .w64 ty a b = some v) :
    binWord op ty (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (valNumber v) := by
  -- a signed operation on a signed type is `binWord_signed`
  by_cases signed : (ty.signed && op.isSigned) = true
  · simp only [BinOp.apply, signed, ↓reduceIte] at h
    exact binWord_signed op ty a b v ha hb signed h
  rw [BinOp.apply_of_nat (by simpa using signed)] at h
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
    simp only [binWord, binOpOf, Flat.BinOp.eval, valNumber] <;>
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
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hb64,
        ofNat_shiftRight a b ha']
  case eq | ne => by_cases hab : a = b <;> simp [hab, ofNat_eq_iff a b ha' hb']
  case lt | le =>
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    by_cases hab : a < b <;> by_cases hab' : a ≤ b <;> simp [hab, hab'] <;> omega

/-- Running `binCode` sets its destination slot to `binWord` of the operands' words. -/
theorem exec_binCode (ctx : Flat.Ctx 64) (fuel : Nat) (op : Core.BinOp) (ty : Scalar)
    (t : Nat) (a b : Flat.Operand) (st : Flat.State 64) :
    Flat.exec ctx (fuel + 2) (binCode .w64 op ty t a b) st =
      .normal { st with
        frame := st.frame.set t (binWord op ty (a.eval st.frame) (b.eval st.frame)) } := by
  rcases hm : binOpOf .w64 op ty with ⟨fop, _ | m⟩ <;>
    simp [binCode, binWord, hm, Flat.exec, Flat.execSimple, Flat.Frame.set, Flat.Operand.eval]
  -- the mask reads back the slot it masks
  all_goals (funext k; by_cases hk : k = t <;> simp [hk, Flat.BinOp.eval])

end Millipede.Lower
