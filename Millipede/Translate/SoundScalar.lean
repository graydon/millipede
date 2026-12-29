module

public import Millipede.Translate.Term

/-!
# The soundness of the signed and 32-bit operations

The lemmas here relate the operations of the normal form on `Int64` and `UInt32` to Core's
operations on their numbers, which `binK_some` and `unK_some` in `Millipede.Translate.Sound` read.
An `Int64`'s number is its two's-complement pattern, so `toInt_i64` says that Core reads the
integer the `Int64` stands for, and `nat_ofInt_bv` that the pattern of a result is the number that
holds its integer. `binK_some_signed` covers every binary operation on `Int64` and `Int32`.
-/

namespace Millipede.Typed

open Millipede.Core (Val Width BinOp UnOp Scalar)

/-- The number a Core scalar value holds for a Lean value of a scalar type. -/
@[expose] public def _root_.Millipede.Core.Scalar.nat : (s : Core.Scalar) → s.code.lean → Nat
  | .u64, x => (x : UInt64).toNat
  | .u8, x => (x : UInt8).toNat
  | .bool, x => if (x : Bool) then 1 else 0
  | .usize, x => (x : usize)
  | .i64, x => (x : Int64).toBitVec.toNat
  | .u32, x => (x : UInt32).toNat
  | .i32, x => (x : Int32).toBitVec.toNat

private theorem toInt_bv (width : Width) {s : Core.Scalar} {n : Nat} (hs : s.signed = true)
    (hsz : s.size width = 2 ^ n) (x : BitVec n) : Scalar.toInt width s x.toNat = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  simp only [Scalar.toInt, hs, Bool.true_and, hsz]
  by_cases h : 2 ^ n ≤ 2 * x.toNat
  · simp [h, show ¬2 * x.toNat < 2 ^ n by omega]
  · simp [h, show 2 * x.toNat < 2 ^ n by omega]

private theorem shift_bv {n : Nat} {x : BitVec n} (hpow : 2 * 2 ^ (n - 1) = 2 ^ n)
    (hmsb : (BitVec.ofNat n n).msb = false) (h0 : 0 ≤ x.toInt) (hlt : x.toInt < n) :
    x.toNat < n ∧ x.smod (BitVec.ofNat n n) = x := by
  have hlt' := x.isLt
  have hint := BitVec.toInt_eq_toNat_cond x
  have hn : x.toNat < n := by split at hint <;> omega
  refine ⟨hn, ?_⟩
  have xmsb : x.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.smod_eq, xmsb, hmsb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hn]

private theorem toNat_bv_of_nonneg {n : Nat} {x : BitVec n} (h : 0 ≤ x.toInt) :
    x.toNat = x.toInt.toNat := by
  have := BitVec.toInt_eq_toNat_cond x; split at this <;> omega

private theorem nat_ofInt_bv (width : Width) {s : Core.Scalar} {n : Nat}
    (hsz : s.size width = 2 ^ n) {x : BitVec n} {i : Int} (h : x = BitVec.ofInt n i) :
    x.toNat = Scalar.ofInt width s i := by
  rw [h, BitVec.toNat_ofInt, Scalar.ofInt, hsz]

private theorem toInt_i64 (width : Width) (x : Int64) :
    Scalar.toInt width .i64 x.toBitVec.toNat = x.toInt := by
  rw [← Int64.toInt_toBitVec]; exact toInt_bv width (s := .i64) rfl rfl x.toBitVec

private theorem toInt_i32 (width : Width) (x : Int32) :
    Scalar.toInt width .i32 x.toBitVec.toNat = x.toInt := by
  rw [← Int32.toInt_toBitVec]; exact toInt_bv width (s := .i32) rfl rfl x.toBitVec

/-- An operation on two signed words (`Int64` or `Int32`) in the normal form agrees with Core's
on their numbers. -/
public theorem binK_some_signed {A : Type} {op : BinOp} {s : Core.Scalar}
    (hs : s = .i64 ∨ s = .i32) {a b : s.code.lean}
    {k : (binResult op s).code.lean → Option A} {r : A} (width : Width)
    (h : binK op s a b k = some r) :
    ∃ x, op.apply width s (s.nat a) (s.nat b) = some ((binResult op s).code.val x) ∧
      k x = some r := by
  rcases hs with rfl | rfl <;> cases op <;> simp only [binK] at h
  all_goals
    first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
    | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
        refine ⟨x, ?_, hk⟩
        clear h hk k
        simp only [Op.sadd, Op.ssub, Op.smul, Op.sdiv, Op.smod, Op.sshl, Op.sshr] at hx
        split at hx <;>
          simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
            Option.some.injEq] at hx
        subst hx)
  all_goals
    simp only [BinOp.apply, BinOp.applySigned, BinOp.applyNat, BinOp.isSigned, Scalar.signed,
      Scalar.nat, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, toInt_i64,
      toInt_i32, Scalar.result, Code.val, Data.toVal, Scalar.hasWrap, Scalar.hasBits,
      Signed.toInt_i64, Signed.min_i64, Signed.max_i64, Signed.toInt_i32, Signed.min_i32,
      Signed.max_i32] at *
  case inl.add.isTrue hc | inl.sub.isTrue hc | inl.mul.isTrue hc | inl.div.isTrue hc
     | inr.add.isTrue hc | inr.sub.isTrue hc | inr.mul.isTrue hc | inr.div.isTrue hc =>
    rw [ite_eq_left (by
      simp only [Scalar.fits_i64, Scalar.minInt_i64, Scalar.fits_i32, Scalar.minInt_i32] at *
      simp <;> omega)]
    congr 2; refine (nat_ofInt_bv width rfl ?_).symm
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_ofInt, Int64.toBitVec_div, Int32.toBitVec_div, BitVec.toInt_sdiv]
  case inl.mod.isTrue hc | inr.mod.isTrue hc =>
    rw [ite_eq_left (by simpa using hc)]
    congr 2; refine (nat_ofInt_bv width rfl ?_).symm
    first | rw [Int64.toBitVec_mod] | rw [Int32.toBitVec_mod]
    rw [← BitVec.ofInt_toInt (x := BitVec.srem _ _), BitVec.toInt_srem]
    simp only [Int64.toInt_toBitVec, Int32.toInt_toBitVec]
  case inl.shl.isTrue hc | inl.shr.isTrue hc | inr.shl.isTrue hc | inr.shr.isTrue hc =>
    obtain ⟨hn, hsmod⟩ :=
      shift_bv (x := b.toBitVec) rfl rfl
        (by (first | rw [Int64.toInt_toBitVec] | rw [Int32.toInt_toBitVec]); exact hc.1)
        (by (first | rw [Int64.toInt_toBitVec] | rw [Int32.toInt_toBitVec]); exact hc.2)
    simp only [Bool.true_and, Scalar.shiftBits, hn, decide_true, ↓reduceIte]
    congr 2
    first
    | (simp [Int64.toBitVec_shiftLeft, Int32.toBitVec_shiftLeft, hsmod, BitVec.toNat_shiftLeft,
        Scalar.size]; done)
    | (refine (nat_ofInt_bv width rfl ?_).symm
       simp only [Int64.toBitVec_shiftRight, Int32.toBitVec_shiftRight, BitVec.sshiftRight']
       first
       | rw [show (64 : BitVec 64) = 64#64 from rfl]
       | rw [show (32 : BitVec 32) = 32#32 from rfl]
       rw [hsmod, ← BitVec.ofInt_toInt (x := BitVec.sshiftRight _ _), BitVec.toInt_sshiftRight]
       first | rw [Int64.toInt_toBitVec] | rw [Int32.toInt_toBitVec])
  case inl.addW | inl.subW | inl.mulW | inl.band | inl.bor | inl.bxor
     | inr.addW | inr.subW | inr.mulW | inr.band | inr.bor | inr.bxor =>
    congr 2
    all_goals simp [BitVec.toNat_sub, Scalar.size]
    all_goals omega
  case inl.eq | inl.ne | inr.eq | inr.ne =>
    congr 2
    all_goals
      rw [Bool.eq_iff_iff]
      simp [beq_iff_eq, bne_iff_ne, BitVec.toNat_inj, Int64.toBitVec_inj, Int32.toBitVec_inj]
  case inl.lt | inl.le | inr.lt | inr.le =>
    simp [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le,
      Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le]

private theorem toInt_unsigned {width : Width} {s : Core.Scalar} (h : s.signed = false) (n : Nat) :
    s.toInt width n = n := by simp [Scalar.toInt, h]

/-- Every target's word holds `2^32` values. -/
public theorem pow32_le (width : Width) : 4294967296 ≤ 2 ^ width.bits :=
  Effect.pow_bits_ge width

private theorem conv_unsigned {width : Width} {s t : Core.Scalar} {n : Nat} {i : Int}
    (ts : t.signed = false) (sb : s ≠ .bool) (tb : t ≠ .bool) (toInt : s.toInt width n = i)
    (nonneg : 0 ≤ i) (lt : i < t.size width) :
    (UnOp.conv t).apply width s n = some (.scalar t i.toNat) := by
  have hmod : i % (t.size width : Int) = i := Int.emod_eq_of_lt nonneg lt
  simp only [UnOp.apply, toInt, Scalar.fits, Scalar.minInt, Scalar.maxInt, ts, Scalar.ofInt, hmod]
  simp [sb, tb, nonneg]
  omega

private theorem conv_signed {width : Width} {s t : Core.Scalar} {n : Nat} {i : Int}
    (sb : s ≠ .bool) (tb : t ≠ .bool) (toInt : s.toInt width n = i)
    (hfit : t.fits width i = true) :
    (UnOp.conv t).apply width s n = some (.scalar t (Scalar.ofInt width t i)) := by
  simp [UnOp.apply, toInt, sb, tb, hfit]

/-- A conversion that keeps the integer, in the normal form, agrees with Core's on the numbers. -/
public theorem unK_conv {A : Type} {t : Core.Scalar} {s : Core.Scalar} {a : s.code.lean}
    {k : (unResult (.conv t) s).code.lean → Option A} {r : A} (width : Width)
    (h : unK (.conv t) s a k = some r) :
    ∃ x,
      (UnOp.conv t).apply width s (s.nat a) = some ((unResult (.conv t) s).code.val x) ∧
        k x = some r := by
  cases s <;> cases t <;> simp only [unK] at h
  all_goals
    first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
    | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
        refine ⟨x, ?_, hk⟩
        clear h hk k
        simp only [Op.wordToI64, Op.i64ToWord, Op.i64ToUsize, Op.usizeToI64, Op.wordToU32,
          Op.i64ToI32, Op.usizeToU32, Op.i64ToU32, Op.i32ToU32, Op.u32ToI32, Op.wordToI32,
          Op.usizeToI32, Op.i32ToWord, Op.i32ToUsize, Op.u32ToU8, Op.i32ToU8, Op.i64ToU8] at hx
        split at hx <;>
          simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
            Option.some.injEq] at hx
        subst hx)
  all_goals simp only [Core.Scalar.nat, Code.val, Data.toVal]
  case u32.u64 | u64.u32.isTrue | u8.u32 | u32.usize | usize.u32.isTrue | u32.u8.isTrue =>
    have := pow32_le width; (try have := a.toNat_lt)
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_unsigned rfl _) (by omega)
      (by simp only [Scalar.size]; first | omega | exact_mod_cast (by omega : a.toNat < _))]
    simp; try omega
  case u64.i64.isTrue | usize.i64.isTrue | u8.i64 | u32.i64
     | u8.i32 | u32.i32.isTrue | u64.i32.isTrue | usize.i32.isTrue =>
    (try have := a.toNat_lt); (try simp only [sizeMax] at *)
    rw [conv_signed (by decide) (by decide) (toInt_unsigned rfl _)
      (by simp only [Scalar.fits_i64, Scalar.fits_i32]; simp; omega)]
    simp only [Option.some.injEq, Val.scalar.injEq, true_and]
    refine (nat_ofInt_bv width rfl ?_).symm; apply BitVec.eq_of_toNat_eq
    first
    | (simp; done)
    | (simp only [Int64.toBitVec_ofNat', Int32.toBitVec_ofNat', BitVec.toNat_ofNat,
         BitVec.toNat_ofInt, UInt32.toBitVec_toInt32, UInt32.toNat_toBitVec,
         UInt64.toNat_toUInt32]; omega)
  case i64.u64.isTrue hc | i64.usize.isTrue hc | i64.u32.isTrue hc | i64.u8.isTrue hc
     | i32.u32.isTrue hc | i32.u64.isTrue hc | i32.u8.isTrue hc | i32.usize.isTrue hc =>
    have := pow32_le width; (try have := Int64.toInt_lt a); (try have := Int32.toInt_lt a)
    (try simp only [sizeMax] at hc)
    have hnn : 0 ≤ a.toInt := by first | exact hc | exact hc.1
    rw [conv_unsigned rfl (by decide) (by decide)
      (by first | exact toInt_i64 width a | exact toInt_i32 width a) hnn
      (by simp only [Scalar.size]; omega)]
    all_goals
      (try simp only [Val.u64, Val.u8]); congr 2
      try simp only [UInt64.toNat_toUInt32, UInt64.toNat_toUInt8, UInt32.toNat_toUInt64,
        UInt32.toNat_toUInt8]
      first
      | (rw [show a.toUInt64.toNat = a.toBitVec.toNat from rfl,
          toNat_bv_of_nonneg (by rwa [Int64.toInt_toBitVec]), Int64.toInt_toBitVec]; try omega)
      | (rw [show a.toUInt32.toNat = a.toBitVec.toNat from rfl,
          toNat_bv_of_nonneg (by rwa [Int32.toInt_toBitVec]), Int32.toInt_toBitVec]; try omega)
  case i32.i64 | i64.i32.isTrue =>
    (try have := Int32.le_toInt a); (try have := Int32.toInt_lt a)
    rw [conv_signed (by decide) (by decide)
      (by first | exact toInt_i32 width a | exact toInt_i64 width a)
      (by simp only [Scalar.fits_i64, Scalar.fits_i32]; simp; omega)]
    congr 2

/-- A conversion that wraps, in the normal form, agrees with Core's on the numbers. -/
public theorem unK_convW {A : Type} {t : Core.Scalar} {s : Core.Scalar} {a : s.code.lean}
    {k : (unResult (.convW t) s).code.lean → Option A} {r : A} (width : Width)
    (h : unK (.convW t) s a k = some r) :
    ∃ x,
      (UnOp.convW t).apply width s (s.nat a) = some ((unResult (.convW t) s).code.val x) ∧
        k x = some r := by
  cases s <;> cases t <;> simp only [unK] at h
  all_goals
    first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
  all_goals
    simp only [UnOp.apply, Scalar.hasWrap, Bool.and_self, ↓reduceIte, Core.Scalar.nat, Code.val,
      Data.toVal, Option.some.injEq, Val.scalar.injEq, true_and]
  case u64.i64 | u64.u32 =>
    have := a.toNat_lt; simp [Scalar.ofInt, Scalar.toInt, Scalar.signed, Scalar.size]; omega
  case i64.u64 | i32.u32 =>
    first
    | (rw [toInt_i64, show a.toUInt64.toNat = a.toBitVec.toNat from rfl, ← Int64.toInt_toBitVec]
       exact (BitVec.toNat_ofInt (n := 64) (i := a.toBitVec.toInt)).symm.trans
         (congrArg BitVec.toNat BitVec.ofInt_toInt))
    | (rw [toInt_i32, show a.toUInt32.toNat = a.toBitVec.toNat from rfl, ← Int32.toInt_toBitVec]
       exact (BitVec.toNat_ofInt (n := 32) (i := a.toBitVec.toInt)).symm.trans
         (congrArg BitVec.toNat BitVec.ofInt_toInt))
  case i64.i32 | u32.i32 =>
    first | rw [toInt_i64] | rw [toInt_unsigned rfl]
    refine (nat_ofInt_bv width rfl ?_).symm
    first
    | (apply BitVec.eq_of_toInt_eq
       rw [Int32.toInt_toBitVec, Int64.toInt_toInt32, BitVec.toInt_ofInt])
    | (apply BitVec.eq_of_toNat_eq; simp)

end Millipede.Typed
