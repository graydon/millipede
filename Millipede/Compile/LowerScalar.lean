module

public import Millipede.Compile.Lower
public import Millipede.Compile.FlatSem
public import Millipede.Core.Sem

/-!
# The scalar operations of lower

The first piece of the simulation behind `Lower.Statement`: the Flat code that `lower` emits for
a Core binary operation computes the operation. `binWord_correct` says that on a 64-bit target,
for operands of the operation's type, whenever the Core operation is defined its result is the
word that the Flat operation followed by its mask leaves. `exec_binCode` says that running the
emitted code `binCode` puts that word in its destination slot. Each case of `binWord_correct`
rests on a lemma about `BitVec.ofNat`, such as `mask_ofNat` for the masks of byte arithmetic and
`ofNat_sub` for subtraction, which wraps in the word.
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
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · intro h; rw [h]

/-- A word is its number modulo `2 ^ 64`. -/
theorem ofNat_mod (x : Nat) : BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]

/-- Masking a word with `2 ^ k - 1` takes its number modulo `2 ^ k`. -/
theorem mask_ofNat (x k : Nat) (hk : k ≤ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x % 2 ^ k) := by
  have hp : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) hp)).symm

/-- Subtracting words wraps: it is the number plus `2 ^ 64` minus the subtrahend. -/
theorem ofNat_sub (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a + 2 ^ 64 - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Shifting a word left is shifting its number left, modulo the word. -/
theorem ofNat_shiftLeft (a b : Nat) : BitVec.ofNat 64 a <<< b = BitVec.ofNat 64 (a <<< b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- Shifting a word right is shifting its number right. -/
theorem ofNat_shiftRight (a b : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> b = BitVec.ofNat 64 (a >>> b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)).symm

/-- Dividing words divides their numbers. -/
theorem ofNat_div (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a / BitVec.ofNat 64 b = BitVec.ofNat 64 (a / b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)).symm

/-- The remainder of words is the remainder of their numbers. -/
theorem ofNat_umod (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a % BitVec.ofNat 64 b = BitVec.ofNat 64 (a % b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)).symm

/-- The Flat code of a Core binary operation computes it: when the operands are of the
operation's type and the operation is defined, the word the code leaves is the result's number.
The proof takes the operations one by one, each with the lemma about words that it needs. -/
theorem binWord_correct (op : Core.BinOp) (ty : Scalar) (a b : Nat) (v : Val)
    (ha : a < ty.size .w64) (hb : b < ty.size .w64) (h : op.apply .w64 ty a b = some v) :
    binWord op ty (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (valNumber v) := by
  have hs := scalar_size_le ty
  have ha' : a < 2 ^ 64 := by omega
  have hb' : b < 2 ^ 64 := by omega
  have hb0 : b ≠ 0 → ¬BitVec.ofNat 64 b = 0 := fun hne hz => hne <| by
    have := congrArg BitVec.toNat hz
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb'] using this
  -- each case: the obligation that makes  defined, then the matching word lemma
  cases op <;> simp only [BinOp.apply, Scalar.result] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;> (try obtain rfl := Option.some.inj h) <;>
    simp only [binWord, binOpOf, Flat.BinOp.eval, valNumber]
  case add.isTrue => exact BitVec.ofNat_add_ofNat a b
  case sub.isTrue hc =>
    rw [ofNat_sub a b ha' hb', ← ofNat_mod, ← ofNat_mod (a - b)]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    congr 1; omega
  case mul.isTrue => exact BitVec.ofNat_mul_ofNat a b
  case div.isTrue hc =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    simp only [hb0 hc.2, ↓reduceIte, ofNat_div a b ha' hb']
  case mod.isTrue hc =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    simp only [hb0 hc.2, ↓reduceIte, ofNat_umod a b ha' hb']
  case addW.isTrue hc =>
    cases ty <;> simp only [Scalar.hasWrap, reduceCtorEq] at hc <;>
      simp only [Scalar.bytes, Scalar.size, Nat.mul_one, ↓reduceIte, Nat.lt_irrefl,
        show (1 : Nat) < 8 from by decide]
    · rw [BitVec.ofNat_add_ofNat, ofNat_mod]
    · rw [BitVec.ofNat_add_ofNat, mask_ofNat _ 8 (by omega)]
  case subW.isTrue hc =>
    cases ty <;> simp only [Scalar.hasWrap, reduceCtorEq] at hc <;>
      simp only [Scalar.bytes, Scalar.size, Nat.mul_one, ↓reduceIte, Nat.lt_irrefl,
        show (1 : Nat) < 8 from by decide] at ha hb ⊢
    · rw [ofNat_sub a b ha' hb', ofNat_mod]
    · rw [ofNat_sub a b ha' hb', mask_ofNat _ 8 (by omega)]
      congr 1; omega
  case mulW.isTrue hc =>
    cases ty <;> simp only [Scalar.hasWrap, reduceCtorEq] at hc <;>
      simp only [Scalar.bytes, Scalar.size, Nat.mul_one, ↓reduceIte, Nat.lt_irrefl,
        show (1 : Nat) < 8 from by decide]
    · rw [BitVec.ofNat_mul_ofNat, ofNat_mod]
    · rw [BitVec.ofNat_mul_ofNat, mask_ofNat _ 8 (by omega)]
  case band.isTrue => exact BitVec.ofNat_and.symm
  case bor.isTrue => exact BitVec.ofNat_or.symm
  case bxor.isTrue => exact BitVec.ofNat_xor.symm
  case shl.isTrue hc =>
    cases ty <;> simp only [Scalar.hasWrap, Scalar.shiftBits, Bool.false_and, reduceCtorEq,
      Bool.true_and] at hc
    · have hb64 : b < 64 := of_decide_eq_true hc
      simp only [Scalar.bytes, Scalar.size, ↓reduceIte, Nat.lt_irrefl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hb64, ofNat_shiftLeft]
      rw [ofNat_mod]
    · have hb8 : b < 8 := of_decide_eq_true hc
      simp only [Scalar.bytes, Scalar.size, Nat.mul_one, ↓reduceIte,
        show (1 : Nat) < 8 from by decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb',
        Nat.mod_eq_of_lt (show b < 64 by omega), ofNat_shiftLeft]
      rw [mask_ofNat _ 8 (by omega)]
  case shr.isTrue hc =>
    cases ty <;> simp only [Scalar.hasWrap, Scalar.shiftBits, Bool.false_and, reduceCtorEq,
      Bool.true_and] at hc
    all_goals
      have hb64 : b < 64 := by have := of_decide_eq_true hc; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hb64,
        ofNat_shiftRight a b ha']
  case eq | ne =>
    by_cases hab : a = b
    · simp [hab]
    · have hne : ¬BitVec.ofNat 64 a = BitVec.ofNat 64 b :=
        fun e => hab ((ofNat_eq_iff a b ha' hb').mp e)
      simp [hab, hne]
  case lt | le =>
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    by_cases hab : a < b <;> by_cases hab' : a ≤ b <;> simp [hab, hab'] <;> omega
/-- Running the code `binCode` for a binary operation sets its destination slot to the word
`binWord` gives for the operands' words, and changes nothing else. -/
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
