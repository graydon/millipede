module

public import Millipede.Translate.Term

/-!
# The soundness of the signed and 32-bit operations

The lemmas here relate the operations of the normal form on `Int64` and `UInt32` to Core's
operations on their numbers, which `binK_some` and `unK_some` in `Millipede.Translate.Sound` read.
An `Int64`'s number is its two's-complement pattern, so `toInt_i64` says that Core reads the
integer the `Int64` stands for, and `nat_ofInt_i64` that the pattern of a result is the number that
holds its integer. `binK_some_i64` covers every binary operation on `Int64`.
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
  unfold Scalar.toInt
  simp only [hs, Bool.true_and, hsz]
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
  have xmsb : x.msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.smod_eq, xmsb, hmsb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hn]

private theorem toNat_bv_of_nonneg {n : Nat} {x : BitVec n} (h : 0 ≤ x.toInt) :
    x.toNat = x.toInt.toNat := by
  have := BitVec.toInt_eq_toNat_cond x; split at this <;> omega

/-- The integer an `Int64`'s number stands for is the `Int64`'s integer. -/
private theorem toInt_i64 (width : Width) (x : Int64) :
    Scalar.toInt width .i64 x.toBitVec.toNat = x.toInt := by
  rw [← Int64.toInt_toBitVec]; exact toInt_bv width (s := .i64) rfl rfl x.toBitVec

/-- The number of an `Int64` whose bits are an integer's modulo the word is the number that holds
the integer. -/
private theorem nat_ofInt_i64 (width : Width) {x : Int64} {i : Int} (h : x.toBitVec = BitVec.ofInt 64 i) :
    x.toBitVec.toNat = Scalar.ofInt width .i64 i := by
  rw [h, BitVec.toNat_ofInt]; rfl

/-- The bits of an `Int64` are its integer modulo the word. -/
private theorem toBitVec_i64 (x : Int64) : x.toBitVec = BitVec.ofInt 64 x.toInt := by
  rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

/-- A shift count between 0 and 63 is its own number, and taken modulo 64 it is unchanged. -/
private theorem shift_i64 {b : Int64} (h : 0 ≤ b.toInt ∧ b.toInt < 64) :
    b.toBitVec.toNat < 64 ∧ b.toBitVec.smod (64#64) = b.toBitVec := by
  rw [← Int64.toInt_toBitVec] at h; exact shift_bv rfl rfl h.1 h.2

/-- An operation on two `Int64`s in the normal form agrees with Core's on their numbers. -/
public theorem binK_some_i64 {A : Type} {op : BinOp} {a b : Int64}
    {k : (binResult op .i64).code.lean → Option A} {r : A} (width : Width)
    (h : binK op .i64 a b k = some r) :
    ∃ x,
      op.apply width .i64 a.toBitVec.toNat b.toBitVec.toNat =
          some ((binResult op .i64).code.val x) ∧
        k x = some r := by
  -- each case is a Lean operation, one through `Op` with its obligation, or no operation
  cases op <;> simp only [binK] at h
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
      Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, toInt_i64, Scalar.result,
      Code.val, Data.toVal, Scalar.hasWrap, Scalar.hasBits, Signed.toInt_i64, Signed.min_i64,
      Signed.max_i64] at *
  -- the plain arithmetic holds when it fits, and wraps as the bits do
  case add.isTrue hc | sub.isTrue hc | mul.isTrue hc | div.isTrue
    hc =>
    rw [ite_eq_left (by simp only [Scalar.fits_i64, Scalar.minInt_i64] at * <;> simp <;> omega)]
    congr 2
    refine (nat_ofInt_i64 width ?_).symm
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_ofInt, Int64.toBitVec_div, BitVec.toInt_sdiv]
  case mod.isTrue hc =>
    rw [ite_eq_left (by simpa using hc)]
    congr 2
    refine (nat_ofInt_i64 width ?_).symm
    rw [Int64.toBitVec_mod, ← BitVec.ofInt_toInt (x := a.toBitVec.srem _), BitVec.toInt_srem,
      Int64.toInt_toBitVec, Int64.toInt_toBitVec]
  case shl.isTrue hc | shr.isTrue
    hc =>
    obtain ⟨hn, hsmod⟩ := shift_i64 hc
    simp only [Bool.true_and, Scalar.shiftBits, hn, decide_true, ↓reduceIte]
    congr 2
    first
    | (simp [Int64.toBitVec_shiftLeft, hsmod, BitVec.toNat_shiftLeft, Scalar.size]; done)
    | refine (nat_ofInt_i64 width ?_).symm
      simp only [Int64.toBitVec_shiftRight, BitVec.sshiftRight']
      rw [show (64 : BitVec 64) = 64#64 from rfl, hsmod, ←
        BitVec.ofInt_toInt (x := BitVec.sshiftRight _ _), BitVec.toInt_sshiftRight,
        Int64.toInt_toBitVec]
  case addW | subW | mulW | band | bor | bxor =>
    congr 2
    all_goals simp [BitVec.toNat_sub, Scalar.size]
    all_goals omega
  case eq | ne =>
    congr 2
    all_goals rw [Bool.eq_iff_iff];
              simp [beq_iff_eq, bne_iff_ne, BitVec.toNat_inj, Int64.toBitVec_inj]
  case lt | le => simp [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]

/-- The integer an `Int32`'s number stands for is the `Int32`'s integer. -/
private theorem toInt_i32 (width : Width) (x : Int32) :
    Scalar.toInt width .i32 x.toBitVec.toNat = x.toInt := by
  rw [← Int32.toInt_toBitVec]; exact toInt_bv width (s := .i32) rfl rfl x.toBitVec

/-- The number of an `Int32` whose bits are an integer's modulo the word is the number that holds
the integer. -/
private theorem nat_ofInt_i32 (width : Width) {x : Int32} {i : Int} (h : x.toBitVec = BitVec.ofInt 32 i) :
    x.toBitVec.toNat = Scalar.ofInt width .i32 i := by
  rw [h, BitVec.toNat_ofInt]; rfl

/-- The bits of an `Int32` are its integer modulo the word. -/
private theorem toBitVec_i32 (x : Int32) : x.toBitVec = BitVec.ofInt 32 x.toInt := by
  rw [← Int32.toInt_toBitVec, BitVec.ofInt_toInt]

/-- A shift count between 0 and 31 is its own number, and taken modulo 32 it is unchanged. -/
private theorem shift_i32 {b : Int32} (h : 0 ≤ b.toInt ∧ b.toInt < 32) :
    b.toBitVec.toNat < 32 ∧ b.toBitVec.smod (32#32) = b.toBitVec := by
  rw [← Int32.toInt_toBitVec] at h; exact shift_bv rfl rfl h.1 h.2

/-- An operation on two `Int32`s in the normal form agrees with Core's on their numbers. -/
public theorem binK_some_i32 {A : Type} {op : BinOp} {a b : Int32}
    {k : (binResult op .i32).code.lean → Option A} {r : A} (width : Width)
    (h : binK op .i32 a b k = some r) :
    ∃ x,
      op.apply width .i32 a.toBitVec.toNat b.toBitVec.toNat =
          some ((binResult op .i32).code.val x) ∧
        k x = some r := by
  -- each case is a Lean operation, one through `Op` with its obligation, or no operation
  cases op <;> simp only [binK] at h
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
      Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, toInt_i32, Scalar.result,
      Code.val, Data.toVal, Scalar.hasWrap, Scalar.hasBits, Signed.toInt_i32, Signed.min_i32,
      Signed.max_i32] at *
  -- the plain arithmetic holds when it fits, and wraps as the bits do
  case add.isTrue hc | sub.isTrue hc | mul.isTrue hc | div.isTrue
    hc =>
    rw [ite_eq_left (by simp only [Scalar.fits_i32, Scalar.minInt_i32] at * <;> simp <;> omega)]
    congr 2
    refine (nat_ofInt_i32 width ?_).symm
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_ofInt, Int32.toBitVec_div, BitVec.toInt_sdiv]
  case mod.isTrue hc =>
    rw [ite_eq_left (by simpa using hc)]
    congr 2
    refine (nat_ofInt_i32 width ?_).symm
    rw [Int32.toBitVec_mod, ← BitVec.ofInt_toInt (x := a.toBitVec.srem _), BitVec.toInt_srem,
      Int32.toInt_toBitVec, Int32.toInt_toBitVec]
  case shl.isTrue hc | shr.isTrue
    hc =>
    obtain ⟨hn, hsmod⟩ := shift_i32 hc
    simp only [Bool.true_and, Scalar.shiftBits, hn, decide_true, ↓reduceIte]
    congr 2
    first
    | (simp [Int32.toBitVec_shiftLeft, hsmod, BitVec.toNat_shiftLeft, Scalar.size]; done)
    | refine (nat_ofInt_i32 width ?_).symm
      simp only [Int32.toBitVec_shiftRight, BitVec.sshiftRight']
      rw [show (32 : BitVec 32) = 32#32 from rfl, hsmod, ←
        BitVec.ofInt_toInt (x := BitVec.sshiftRight _ _), BitVec.toInt_sshiftRight,
        Int32.toInt_toBitVec]
  case addW | subW | mulW | band | bor | bxor =>
    congr 2
    all_goals simp [BitVec.toNat_sub, Scalar.size]
    all_goals omega
  case eq | ne =>
    congr 2
    all_goals rw [Bool.eq_iff_iff];
              simp [beq_iff_eq, bne_iff_ne, BitVec.toNat_inj, Int32.toBitVec_inj]
  case lt | le => simp [Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le]

/-- An unsigned type's number is the integer it stands for. -/
private theorem toInt_unsigned {width : Width} {s : Core.Scalar} (h : s.signed = false) (n : Nat) :
    s.toInt width n = n := by simp [Scalar.toInt, h]

/-- Every target's word holds `2^32` values. -/
public theorem pow32_le (width : Width) : 4294967296 ≤ 2 ^ width.bits :=
  Effect.pow_bits_ge width

/-- A conversion that keeps the integer gives the number of the integer when the target holds it:
the integer itself, which is not negative, for an unsigned target. -/
private theorem conv_unsigned {width : Width} {s t : Core.Scalar} {n : Nat} {i : Int}
    (ts : t.signed = false) (sb : s ≠ .bool) (tb : t ≠ .bool) (toInt : s.toInt width n = i)
    (nonneg : 0 ≤ i) (lt : i < t.size width) :
    (UnOp.conv t).apply width s n = some (.scalar t i.toNat) := by
  have hmod : i % (t.size width : Int) = i := Int.emod_eq_of_lt nonneg lt
  simp only [UnOp.apply, toInt, Scalar.fits, Scalar.minInt, Scalar.maxInt, ts, Scalar.ofInt, hmod]
  simp [sb, tb, nonneg]
  omega

/-- A conversion to `Int64` gives the number that holds the integer when the integer fits. -/
private theorem conv_i64 {width : Width} {s : Core.Scalar} {n : Nat} {i : Int} (sb : s ≠ .bool)
    (toInt : s.toInt width n = i) (lo : -9223372036854775808 ≤ i) (hi : i ≤ 9223372036854775807) :
    (UnOp.conv .i64).apply width s n = some (.scalar .i64 (Scalar.ofInt width .i64 i)) := by
  simp only [UnOp.apply, toInt, Scalar.fits_i64]
  simp [sb, lo, hi]

/-- A conversion to `Int32` gives the number that holds the integer when the integer fits. -/
private theorem conv_i32 {width : Width} {s : Core.Scalar} {n : Nat} {i : Int} (sb : s ≠ .bool)
    (toInt : s.toInt width n = i) (lo : -2147483648 ≤ i) (hi : i ≤ 2147483647) :
    (UnOp.conv .i32).apply width s n = some (.scalar .i32 (Scalar.ofInt width .i32 i)) := by
  simp only [UnOp.apply, toInt, Scalar.fits_i32]
  simp [sb, lo, hi]

/-- The bits of an `Int64` cut to an `Int32` are its integer modulo `2^32`. -/
private theorem toBitVec_toInt32 (a : Int64) : a.toInt32.toBitVec = BitVec.ofInt 32 a.toInt := by
  apply BitVec.eq_of_toInt_eq
  rw [Int32.toInt_toBitVec, Int64.toInt_toInt32, BitVec.toInt_ofInt]

/-- The number of an `Int64` that is not negative is its integer. -/
private theorem toNat_i64_of_nonneg {a : Int64} (h : 0 ≤ a.toInt) : a.toBitVec.toNat = a.toInt.toNat := by
  rw [← Int64.toInt_toBitVec] at h; exact toNat_bv_of_nonneg h

/-- The bits of an `Int32` that is not negative are its integer. -/
private theorem toNat_i32_of_nonneg {a : Int32} (h : 0 ≤ a.toInt) : a.toBitVec.toNat = a.toInt.toNat := by
  rw [← Int32.toInt_toBitVec] at h; exact toNat_bv_of_nonneg h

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
  -- each conversion: the integer fits the target, whose number holds it
  case u64.i64.isTrue
    hc =>
    rw [conv_i64 (by decide) (toInt_unsigned rfl _) (by omega) (by omega)]
    congr 2; refine (nat_ofInt_i64 width ?_).symm
    apply BitVec.eq_of_toNat_eq; simp
  case usize.i64.isTrue
    hc =>
    rw [conv_i64 (by decide) (toInt_unsigned rfl _) (by omega)
        (by
          simp [sizeMax] at hc; omega)]
    simp only [Option.some.injEq, Val.scalar.injEq, true_and]
    refine (nat_ofInt_i64 width ?_).symm
    apply BitVec.eq_of_toNat_eq
    simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    simp only [sizeMax] at hc
    omega
  case i64.u64.isTrue
    hc =>
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_i64 width a) hc
        (by
          have := Int64.toInt_lt a; simp [Scalar.size]; omega)]
    simp only [Option.some.injEq, Val.scalar.injEq, true_and]
    rw [← toNat_i64_of_nonneg hc]; rfl
  case i64.usize.isTrue hc =>
    have h32 := pow32_le width
    have hle : a.toInt ≤ 4294967295 := by simpa [sizeMax] using hc.2
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_i64 width a) hc.1
        (by
          simp only [Scalar.size]; omega)]
  case
    u32.u64 =>
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_unsigned rfl _) (by omega)
        (by
          have := a.toNat_lt; simp [Scalar.size]; omega)]
    simp
  case u64.u32.isTrue
    hc =>
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_unsigned rfl _) (by omega)
        (by
          simp [Scalar.size]; omega)]
    simp; omega
  case
    i32.i64 =>
    rw [conv_i64 (by decide) (toInt_i32 width a)
        (by
          have := Int32.le_toInt a; omega)
        (by
          have := Int32.toInt_lt a; omega)]
    congr 2
  case i64.i32.isTrue hc =>
    rw [conv_i32 (by decide) (toInt_i64 width a) hc.1 hc.2]
    congr 2
  -- to an unsigned target from an unsigned source
  case
    u8.u32 =>
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_unsigned rfl _) (by omega)
        (by
          have := a.toNat_lt; simp [Scalar.size]; omega)]
    simp
  case u32.usize =>
    have := pow32_le width; have := a.toNat_lt
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_unsigned rfl _) (by omega)
        (by
          simp only [Scalar.size]; exact_mod_cast (by omega : a.toNat < 2 ^ width.bits))]
    simp
  case usize.u32.isTrue hc | u32.u8.isTrue
    hc =>
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_unsigned rfl _) (by omega)
        (by
          simp [Scalar.size]; omega)]
    simp; omega
  -- to an unsigned target from a signed source that is not negative
  case i64.u32.isTrue hc | i64.u8.isTrue
    hc =>
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_i64 width a) hc.1
        (by
          simp only [Scalar.size]; omega)]
    simp only [Option.some.injEq, Val.scalar.injEq, true_and]
    (try rw [UInt64.toNat_toUInt32]); (try rw [UInt64.toNat_toUInt8])
    rw [show a.toUInt64.toNat = a.toBitVec.toNat from rfl, toNat_i64_of_nonneg hc.1]; omega
  -- to an unsigned target from an `Int32` that is not negative
  case i32.u32.isTrue hc | i32.u64.isTrue
    hc =>
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_i32 width a) hc
        (by
          have := Int32.toInt_lt a; simp only [Scalar.size]; omega)]
    simp only [Option.some.injEq, Val.scalar.injEq, true_and]
    (try rw [UInt32.toNat_toUInt64])
    rw [show a.toUInt32.toNat = a.toBitVec.toNat from rfl, toNat_i32_of_nonneg hc]
  case i32.u8.isTrue
    hc =>
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_i32 width a) hc.1
        (by
          simp only [Scalar.size]; omega)]
    simp only [Option.some.injEq, Val.scalar.injEq, true_and]
    rw [UInt32.toNat_toUInt8, show a.toUInt32.toNat = a.toBitVec.toNat from rfl,
      toNat_i32_of_nonneg hc.1];
    omega
  case i32.usize.isTrue hc =>
    have := pow32_le width; have := Int32.toInt_lt a
    rw [conv_unsigned rfl (by decide) (by decide) (toInt_i32 width a) hc
        (by
          simp only [Scalar.size]; omega)]
  -- to a signed target from an unsigned source
  case u8.i32 =>
    have := a.toNat_lt
    rw [conv_i32 (by decide) (toInt_unsigned rfl _) (by omega) (by omega)]
    congr 2; refine (nat_ofInt_i32 width ?_).symm; apply BitVec.eq_of_toNat_eq; simp
  case u32.i32.isTrue hc | u64.i32.isTrue hc | usize.i32.isTrue
    hc =>
    rw [conv_i32 (by decide) (toInt_unsigned rfl _) (by omega) (by omega)]
    simp only [Option.some.injEq, Val.scalar.injEq, true_and]
    refine (nat_ofInt_i32 width ?_).symm
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, UInt32.toBitVec_toInt32, UInt32.toNat_toBitVec,
      UInt64.toNat_toUInt32, Int32.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega
  case u8.i64 | u32.i64 =>
    have := a.toNat_lt
    rw [conv_i64 (by decide) (toInt_unsigned rfl _) (by omega) (by omega)]
    congr 2; refine (nat_ofInt_i64 width ?_).symm; apply BitVec.eq_of_toNat_eq; simp

/-- A conversion that wraps gives the number of the integer modulo the target's size. -/
private theorem convW_eq {width : Width} {s t : Core.Scalar} {n : Nat} (hs : s.hasWrap = true)
    (ht : t.hasWrap = true) :
    (UnOp.convW t).apply width s n = some (.scalar t (t.ofInt width (s.toInt width n))) := by
  simp [UnOp.apply, hs, ht]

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
  all_goals rw [convW_eq rfl rfl]
  all_goals
    simp only [Core.Scalar.nat, Code.val, Data.toVal, Option.some.injEq, Val.scalar.injEq, true_and]
  -- each wrap: the integer modulo the target's size is the number of the Lean conversion
  case u64.i64 =>
    simp only [Scalar.ofInt, Scalar.toInt, Scalar.signed, Scalar.size]
    have := a.toNat_lt; simp; omega
  case
    i64.u64 =>
    rw [toInt_i64, show a.toUInt64.toNat = a.toBitVec.toNat from rfl, toBitVec_i64 a,
      BitVec.toNat_ofInt]
    rfl
  case u64.u32 =>
    simp [Scalar.ofInt, Scalar.toInt, Scalar.signed, Scalar.size]
    omega
  case i64.i32 =>
    rw [toInt_i64]; exact (nat_ofInt_i32 width (toBitVec_toInt32 a)).symm
  case u32.i32 =>
    rw [toInt_unsigned rfl]; refine (nat_ofInt_i32 width ?_).symm
    apply BitVec.eq_of_toNat_eq; simp
  case
    i32.u32 =>
    rw [toInt_i32, show a.toUInt32.toNat = a.toBitVec.toNat from rfl, toBitVec_i32 a,
      BitVec.toNat_ofInt]
    rfl

end Millipede.Typed
