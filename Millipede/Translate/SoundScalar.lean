module

public import Millipede.Translate.Term

/-!
# Soundness of signed and 32-bit scalar operations

This module relates the normal form's operations on signed words and 32-bit integers to Core's
operations on their natural encodings. `Millipede.Translate.Sound` uses these theorems inside
`binK_wp` and `unK_wp` so that `Exp.sound` covers all scalar widths uniformly.

## Theorem map

- `BinKCall` and `UnKCall` bundle the operands, continuation, and expected answer of one scalar
  operation call.
- `toInt_bv`, `toNat_ofInt_eq_scalar`, and `shift_bv` bridge two's-complement `BitVec` values and
  Core's `Scalar.toInt` and `Scalar.ofInt`.
- `binK_some_signed` proves that every binary operation on `Int64` and `Int32` matches Core,
  delegating to `binK_signed_arith`, `binK_signed_shift`, and `binK_signed_total`.
- `unK_conv` and `unK_convW` prove that value-preserving and wrapping conversions match Core,
  delegating to `unK_conv_unsigned` and `unK_conv_signed`.
-/

namespace Millipede.Typed

open Millipede.Core (Val Width BinOp UnOp Scalar)

/-- The number a Core scalar value holds for a Lean value of a scalar type. -/
@[expose]
public def _root_.Millipede.Core.Scalar.nat : (s : Core.Scalar) → s.code.lean → Nat
  | .u64, x => (x : UInt64).toNat
  | .u8, x => (x : UInt8).toNat
  | .bool, x => if (x : Bool) then 1 else 0
  | .usize, x => (x : usize)
  | .i64, x => (x : Int64).toBitVec.toNat
  | .u32, x => (x : UInt32).toNat
  | .i32, x => (x : Int32).toBitVec.toNat

/-- Every target word holds at least `2^32` values. -/
public theorem pow32_le (width : Width) : 4294967296 ≤ 2 ^ width.bits :=
  Effect.pow_bits_ge width

/-- Continuation and expected answer for one scalar operation step. This is data. -/
public structure ScalarKont (α : Type) where
  /-- the continuation's result type -/
  answerTy : Type
  /-- the continuation receiving the operation's result -/
  kont : α → Option answerTy
  /-- the expected answer produced by the continuation -/
  answer : answerTy

/-- Operation and operand scalar type of one binary scalar operation. This is data. -/
public structure BinSpec where
  /-- the binary operation -/
  op : BinOp
  /-- the operand scalar type -/
  scalar : Core.Scalar

/-- Left and right operand values for a binary or checked operation on `scalar`. This is data. -/
public structure BinArgs (scalar : Core.Scalar) where
  /-- the left operand value -/
  lhs : scalar.code.lean
  /-- the right operand value -/
  rhs : scalar.code.lean

/-- Inputs and continuation of one binary scalar operation in `binK`. This is data. -/
public structure BinKCall where
  /-- the operation and operand scalar type -/
  spec : BinSpec
  /-- the left and right operand values -/
  args : BinArgs spec.scalar
  /-- the continuation receiving the operation's result -/
  cont : ScalarKont (binResult spec.op spec.scalar).code.lean

/-- `binK` evaluated `call` to `call.cont.answer`. -/
@[expose]
public def BinKCall.Ran (call : BinKCall) : Prop :=
  binK call.spec.op call.spec.scalar call.args.lhs call.args.rhs call.cont.kont =
    some call.cont.answer

/-- Core's binary operation produces a value that `call.cont.kont` carries to `call.cont.answer`. -/
@[expose]
public def BinKCall.Matches (call : BinKCall) (width : Width) : Prop :=
  ∃ x,
    call.spec.op.apply width call.spec.scalar (call.spec.scalar.nat call.args.lhs)
          (call.spec.scalar.nat call.args.rhs) =
        some ((binResult call.spec.op call.spec.scalar).code.val x) ∧
      call.cont.kont x = some call.cont.answer

/-- Operation and operand scalar type of one unary scalar operation. This is data. -/
public structure UnSpec where
  /-- the unary operation -/
  op : UnOp
  /-- the operand scalar type -/
  scalar : Core.Scalar

/-- Inputs and continuation of one unary scalar operation in `unK`. This is data. -/
public structure UnKCall where
  /-- the operation and operand scalar type -/
  spec : UnSpec
  /-- the operand value -/
  arg : spec.scalar.code.lean
  /-- the continuation receiving the operation's result -/
  cont : ScalarKont (unResult spec.op spec.scalar).code.lean

/-- `unK` evaluated `call` to `call.cont.answer`. -/
@[expose]
public def UnKCall.Ran (call : UnKCall) : Prop :=
  unK call.spec.op call.spec.scalar call.arg call.cont.kont = some call.cont.answer

/-- Core's unary operation produces a value that `call.cont.kont` carries to `call.cont.answer`. -/
@[expose]
public def UnKCall.Matches (call : UnKCall) (width : Width) : Prop :=
  ∃ x,
    call.spec.op.apply width call.spec.scalar (call.spec.scalar.nat call.arg) =
        some ((unResult call.spec.op call.spec.scalar).code.val x) ∧
      call.cont.kont x = some call.cont.answer

/-! ## Bitvector bridges -/

/-- Core's signed interpretation of a bitvector's natural value equals its `BitVec.toInt`. -/
private theorem toInt_bv (width : Width) {s : Core.Scalar} {n : Nat} (hs : s.signed = true)
    (hsz : s.size width = 2 ^ n) (x : BitVec n) : Scalar.toInt width s x.toNat = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  simp only [Scalar.toInt, hs, Bool.true_and, hsz]
  by_cases h : 2 ^ n ≤ 2 * x.toNat
  · simp [h, show ¬2 * x.toNat < 2 ^ n by omega]
  · simp [h, show 2 * x.toNat < 2 ^ n by omega]

/-- A non-negative signed shift count below the bit width is unchanged by `BitVec.smod` and fits
below `n` as a natural number. -/
private theorem shift_bv {n : Nat} {x : BitVec n} (hpow : 2 * 2 ^ (n - 1) = 2 ^ n)
    (hmsb : (BitVec.ofNat n n).msb = false) (h0 : 0 ≤ x.toInt) (hlt : x.toInt < n) :
    x.toNat < n ∧ x.smod (BitVec.ofNat n n) = x := by
  have hlt' := x.isLt
  have hint := BitVec.toInt_eq_toNat_cond x
  have hn : x.toNat < n := by split at hint <;> omega
  refine ⟨hn, ?_⟩
  have xmsb : x.msb = false := by
    rw [BitVec.msb_eq_decide]
    simp
    omega
  rw [BitVec.smod_eq, xmsb, hmsb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt hn]

/-- A bitvector with non-negative signed value has the same natural value as `x.toInt.toNat`. -/
private theorem toNat_bv_of_nonneg {n : Nat} {x : BitVec n} (h : 0 ≤ x.toInt) :
    x.toNat = x.toInt.toNat := by
  have hint := BitVec.toInt_eq_toNat_cond x
  split at hint <;> omega

/-- `BitVec.ofInt n i` encodes to the same natural number as `Scalar.ofInt width s i`. -/
private theorem toNat_ofInt_eq_scalar (width : Width) {s : Core.Scalar} {n : Nat} (i : Int)
    (hsz : s.size width = 2 ^ n) : (BitVec.ofInt n i).toNat = Scalar.ofInt width s i := by
  rw [BitVec.toNat_ofInt, Scalar.ofInt, hsz]

/-- Core interprets a signed scalar's natural encoding as its `BitVec.toInt`. -/
private theorem toInt_i64 (width : Width) (x : Int64) :
    Scalar.toInt width .i64 x.toBitVec.toNat = x.toInt :=
  (toInt_bv width (s := .i64) rfl rfl x.toBitVec).trans (Int64.toInt_toBitVec (x := x)).symm

/-- Core interprets an `Int32`'s natural encoding as `x.toInt`. -/
private theorem toInt_i32 (width : Width) (x : Int32) :
    Scalar.toInt width .i32 x.toBitVec.toNat = x.toInt :=
  (toInt_bv width (s := .i32) rfl rfl x.toBitVec).trans (Int32.toInt_toBitVec (x := x)).symm

/-- Core interprets an unsigned scalar's natural encoding as the same non-negative integer. -/
private theorem toInt_unsigned {width : Width} {s : Core.Scalar} (h : s.signed = false) (n : Nat) :
    s.toInt width n = n := by simp [Scalar.toInt, h]

/-! ## Signed binary operations -/

/-- Checked signed arithmetic on `Int64` and `Int32` agrees with Core's signed arithmetic. -/
private theorem binK_signed_arith (width : Width) {op : BinOp} {s : Core.Scalar}
    (hs : s = .i64 ∨ s = .i32) (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod) :
    ∀ {args : BinArgs s} {cont : ScalarKont (binResult op s).code.lean},
      BinKCall.Ran ⟨⟨op, s⟩, args, cont⟩ → BinKCall.Matches ⟨⟨op, s⟩, args, cont⟩ width := by
  intro args cont ran
  dsimp only [BinKCall.Ran, BinKCall.Matches] at ran ⊢
  rcases hs with rfl | rfl <;> rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    simp only [binK] at ran
  all_goals
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
    refine ⟨x, ?_, hk⟩
    clear ran hk cont
    simp only [Op.sadd, Op.ssub, Op.smul, Op.sdiv, Op.smod] at hx
    split at hx <;>
      simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw, Option.some.injEq] at hx
    subst hx
    simp only [BinOp.apply, BinOp.applySigned, BinOp.isSigned, Scalar.signed, Scalar.nat,
      Bool.and_true, ↓reduceIte, toInt_i64, toInt_i32, Scalar.result, Code.val, Data.toVal,
      Signed.toInt_i64, Signed.min_i64, Signed.max_i64, Signed.toInt_i32, Signed.min_i32,
      Signed.max_i32] at *
  case inl.inr.inr.inr.inr.isTrue hc | inr.inr.inr.inr.inr.isTrue
    hc =>
    rw [ite_eq_left (by simpa using hc)]
    congr 2
    rw [← toNat_ofInt_eq_scalar width _ rfl]
    apply congrArg BitVec.toNat
    first
    | rw [Int64.toBitVec_mod]
    | rw [Int32.toBitVec_mod]
    rw [← BitVec.ofInt_toInt (x := BitVec.srem _ _), BitVec.toInt_srem]
    simp only [Int64.toInt_toBitVec, Int32.toInt_toBitVec]
  all_goals
    rename_i hc
    rw [ite_eq_left
        (by
          simp only [Scalar.fits_i64, Scalar.minInt_i64, Scalar.fits_i32, Scalar.minInt_i32] at *
          simp <;> omega)]
    congr 2
    rw [← toNat_ofInt_eq_scalar width _ rfl]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_ofInt, Int64.toBitVec_div, Int32.toBitVec_div, BitVec.toInt_sdiv]

/-- Checked signed shifts on `Int64` and `Int32` agree with Core. -/
private theorem binK_signed_shift (width : Width) {op : BinOp} {s : Core.Scalar}
    (hs : s = .i64 ∨ s = .i32) (hop : op = .shl ∨ op = .shr) :
    ∀ {args : BinArgs s} {cont : ScalarKont (binResult op s).code.lean},
      BinKCall.Ran ⟨⟨op, s⟩, args, cont⟩ → BinKCall.Matches ⟨⟨op, s⟩, args, cont⟩ width := by
  intro args cont ran
  dsimp only [BinKCall.Ran, BinKCall.Matches] at ran ⊢
  rcases hs with rfl | rfl <;> rcases hop with rfl | rfl <;> simp only [binK] at ran
  all_goals
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
    refine ⟨x, ?_, hk⟩
    clear ran hk cont
    simp only [Op.sshl, Op.sshr] at hx
    split at hx <;>
      simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw, Option.some.injEq] at hx
    subst hx
    rename_i hc
    simp only [BinOp.apply, BinOp.applySigned, BinOp.applyNat, BinOp.isSigned, Scalar.signed,
      Scalar.nat, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, toInt_i64,
      toInt_i32, Scalar.result, Code.val, Data.toVal, Scalar.hasWrap, Signed.toInt_i64,
      Signed.toInt_i32] at *
    have ⟨h0, hlt⟩ := hc
    first
    | rw [← Int64.toInt_toBitVec] at h0 hlt
    | rw [← Int32.toInt_toBitVec] at h0 hlt
    obtain ⟨hn, hsmod⟩ := shift_bv (x := args.rhs.toBitVec) rfl rfl h0 hlt
    simp only [Scalar.shiftBits, hn, decide_true, ↓reduceIte]
    congr 2
  case inl.inl | inr.inl =>
    simp [Int64.toBitVec_shiftLeft, Int32.toBitVec_shiftLeft, hsmod, BitVec.toNat_shiftLeft,
      Scalar.size]
  case inl.inr | inr.inr =>
    rw [← toNat_ofInt_eq_scalar width _ rfl]
    apply congrArg BitVec.toNat
    simp only [Int64.toBitVec_shiftRight, Int32.toBitVec_shiftRight, BitVec.sshiftRight']
    first
    | rw [show (64 : BitVec 64) = 64#64 from rfl, hsmod]
    | rw [show (32 : BitVec 32) = 32#32 from rfl, hsmod]
    rw [← BitVec.ofInt_toInt (x := BitVec.sshiftRight _ _), BitVec.toInt_sshiftRight]
    simp only [Int64.toInt_toBitVec, Int32.toInt_toBitVec]

/-- Whether a binary operation on signed integers is total (wrapping, bitwise, or comparison). -/
private def _root_.Millipede.Core.BinOp.isSignedTotal : BinOp → Bool
  | .add | .sub | .mul | .div | .mod | .shl | .shr => false
  | _ => true

/-- Wrapping, bitwise, and comparison operations on `Int64` and `Int32` agree with Core. -/
private theorem binK_signed_total (width : Width) {op : BinOp} {s : Core.Scalar}
    (hs : s = .i64 ∨ s = .i32) (hop : op.isSignedTotal = true) :
    ∀ {args : BinArgs s} {cont : ScalarKont (binResult op s).code.lean},
      BinKCall.Ran ⟨⟨op, s⟩, args, cont⟩ → BinKCall.Matches ⟨⟨op, s⟩, args, cont⟩ width := by
  intro args cont ran
  dsimp only [BinKCall.Ran, BinKCall.Matches] at ran ⊢
  rcases hs with rfl | rfl <;> cases op <;> simp only [binK, reduceCtorEq] at ran
  all_goals try simp only [BinOp.isSignedTotal, Bool.false_eq_true] at hop
  all_goals
    first
    | contradiction
    | refine ⟨_, ?_, ran⟩
  all_goals
    clear ran cont hop
    simp only [BinOp.apply, BinOp.applySigned, BinOp.applyNat, BinOp.isSigned, Scalar.signed,
      Scalar.nat, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, toInt_i64,
      toInt_i32, Scalar.result, Code.val, Data.toVal, Scalar.hasWrap, Scalar.hasBits]
  case inl.addW | inl.subW | inl.mulW | inl.band | inl.bor | inl.bxor | inr.addW | inr.subW |
    inr.mulW | inr.band | inr.bor | inr.bxor =>
    congr 2
    all_goals simp [BitVec.toNat_sub, Scalar.size]
    all_goals omega
  case inl.eq | inl.ne | inr.eq | inr.ne =>
    congr 2
    all_goals
      rw [Bool.eq_iff_iff]
      simp [beq_iff_eq, bne_iff_ne, BitVec.toNat_inj, Int64.toBitVec_inj, Int32.toBitVec_inj]
  case inl.lt | inl.le | inr.lt | inr.le =>
    simp [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, Int32.lt_iff_toInt_lt,
      Int32.le_iff_toInt_le]

/-- An operation on two signed 64-bit or 32-bit words in the normal form agrees with Core's on
their numbers. -/
public theorem binK_some_signed (width : Width) (call : BinKCall)
    (signed : call.spec.scalar = .i64 ∨ call.spec.scalar = .i32) (ran : call.Ran) :
    call.Matches width := by
  rcases call with ⟨⟨op, scalar⟩, args, cont⟩
  dsimp only at signed
  cases op <;>
    first
    | exact binK_signed_arith width signed (by decide) ran
    | exact binK_signed_shift width signed (by decide) ran
    | exact binK_signed_total width signed (by decide) ran

/-! ## Scalar conversions -/

/-- Preconditions for a value-preserving conversion into an unsigned scalar target. This is
proof-only evidence. -/
private structure ConvUnsignedPre (width : Width) (src dst : Core.Scalar) (raw : Nat)
    (intVal : Int) : Prop where
  /-- Core interprets `raw` at `src` as `intVal` -/
  toIntEq : src.toInt width raw = intVal
  /-- the destination scalar is unsigned -/
  dstUnsigned : dst.signed = false
  /-- the source scalar is not `bool` -/
  srcNonBool : src ≠ .bool
  /-- the destination scalar is not `bool` -/
  dstNonBool : dst ≠ .bool
  /-- `intVal` is non-negative -/
  nonneg : 0 ≤ intVal
  /-- `intVal` fits below `dst.size width` -/
  ltSize : intVal < dst.size width

/-- A value-preserving conversion into an unsigned target yields `intVal.toNat` when in range. -/
private theorem conv_unsigned {width : Width} {src dst : Core.Scalar} {raw : Nat} {intVal : Int}
    (pre : ConvUnsignedPre width src dst raw intVal) :
    (UnOp.conv dst).apply width src raw = some (.scalar dst intVal.toNat) := by
  have hlt := pre.ltSize
  have hmod : intVal % (dst.size width : Int) = intVal := Int.emod_eq_of_lt pre.nonneg hlt
  simp only [UnOp.apply, pre.toIntEq, Scalar.fits, Scalar.minInt, Scalar.maxInt, pre.dstUnsigned,
    Scalar.ofInt, hmod]
  simp [pre.srcNonBool, pre.dstNonBool, pre.nonneg]
  omega

/-- A value-preserving conversion into a signed target yields `Scalar.ofInt` when in range. -/
private theorem conv_signed {width : Width} {src dst : Core.Scalar} {raw : Nat} {intVal : Int} :
    src.toInt width raw = intVal →
      src ≠ .bool →
      dst ≠ .bool →
      dst.fits width intVal = true →
      (UnOp.conv dst).apply width src raw = some (.scalar dst (Scalar.ofInt width dst intVal)) := by
  intro htoInt hsb hdb hfits
  simp [UnOp.apply, htoInt, hsb, hdb, hfits]

/-- Value-preserving conversion into an unsigned scalar target agrees with Core. -/
private theorem unK_conv_unsigned (width : Width) {scalar target : Core.Scalar}
    (ht : target.signed = false) :
    ∀ {arg : scalar.code.lean} {cont : ScalarKont target.code.lean},
      UnKCall.Ran ⟨⟨.conv target, scalar⟩, arg, cont⟩ →
        UnKCall.Matches ⟨⟨.conv target, scalar⟩, arg, cont⟩ width := by
  intro arg cont ran
  dsimp only [UnKCall.Ran, UnKCall.Matches] at ran ⊢
  cases scalar <;> cases target <;>
    simp only [Scalar.signed, unK, Bool.true_eq_false, reduceCtorEq] at ht ran
  all_goals
    first
    | contradiction
    | refine ⟨_, ?_, ran⟩
    | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
        refine ⟨x, ?_, hk⟩
        clear ran hk cont
        simp only [Op.wordToU32, Op.usizeToU32, Op.u32ToU8, Op.i64ToWord, Op.i64ToUsize,
          Op.i64ToU32, Op.i64ToU8, Op.i32ToU32, Op.i32ToWord, Op.i32ToUsize, Op.i32ToU8] at hx
        split at hx <;>
          simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
            Option.some.injEq] at hx
        subst hx)
  all_goals
    simp only [Core.Scalar.nat, Code.val, Data.toVal]
    have hpow := pow32_le width
  case i64.u64.isTrue hc | i64.usize.isTrue hc | i64.u32.isTrue hc | i64.u8.isTrue hc |
    i32.u64.isTrue hc | i32.usize.isTrue hc | i32.u32.isTrue hc | i32.u8.isTrue
    hc =>
    try have hlt64 := Int64.toInt_lt arg
    try have hlt32 := Int32.toInt_lt arg
    try simp only [sizeMax] at hc
    have hnn : 0 ≤ arg.toInt := by
      first
      | exact hc
      | exact hc.1
    rw [conv_unsigned
        ⟨by
          first
          | exact toInt_i64 width arg
          | exact toInt_i32 width arg,
          rfl, by simp, by simp, hnn, by simp only [Scalar.size] <;> omega⟩]
    all_goals
      try simp only [Val.u64, Val.u8]
      congr 2
      try
        simp only [UInt64.toNat_toUInt32, UInt64.toNat_toUInt8, UInt32.toNat_toUInt64,
          UInt32.toNat_toUInt8]
      first
      |
        rw [show arg.toUInt64.toNat = arg.toBitVec.toNat from rfl,
          toNat_bv_of_nonneg (by rwa [Int64.toInt_toBitVec]), Int64.toInt_toBitVec]
      |
        rw [show arg.toUInt32.toNat = arg.toBitVec.toNat from rfl,
          toNat_bv_of_nonneg (by rwa [Int32.toInt_toBitVec]), Int32.toInt_toBitVec]
      try omega
  all_goals
    try have hlt := arg.toNat_lt
    rw [conv_unsigned
        ⟨toInt_unsigned rfl _, rfl, by decide, by decide, Int.natCast_nonneg _,
          Int.ofNat_lt.mpr (by simp only [Scalar.size] <;> omega)⟩]
    simp
    try omega

/-- Value-preserving conversion into a signed scalar target agrees with Core. -/
private theorem unK_conv_signed (width : Width) {scalar target : Core.Scalar}
    (ht : target.signed = true) :
    ∀ {arg : scalar.code.lean} {cont : ScalarKont target.code.lean},
      UnKCall.Ran ⟨⟨.conv target, scalar⟩, arg, cont⟩ →
        UnKCall.Matches ⟨⟨.conv target, scalar⟩, arg, cont⟩ width := by
  intro arg cont ran
  dsimp only [UnKCall.Ran, UnKCall.Matches] at ran ⊢
  cases scalar <;> cases target <;>
    simp only [Scalar.signed, unK, Bool.false_eq_true, reduceCtorEq] at ht ran
  all_goals
    first
    | contradiction
    | refine ⟨_, ?_, ran⟩
    | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
        refine ⟨x, ?_, hk⟩
        clear ran hk cont
        simp only [Op.wordToI64, Op.usizeToI64, Op.u32ToI32, Op.wordToI32, Op.usizeToI32,
          Op.i64ToI32] at hx
        split at hx <;>
          simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
            Option.some.injEq] at hx
        subst hx)
  all_goals
    simp only [Core.Scalar.nat, Code.val, Data.toVal]
    try have hlt := arg.toNat_lt
    try have hlo := Int32.le_toInt arg
    try have hhi := Int32.toInt_lt arg
    try simp only [sizeMax] at *
    rw [conv_signed
        (by
          first
          | exact toInt_unsigned rfl _
          | exact toInt_i32 width arg
          | exact toInt_i64 width arg)
        (by decide) (by decide)
        (by
          simp only [Scalar.fits_i64, Scalar.fits_i32]
          simp
          omega)]
    simp only [Option.some.injEq, Val.scalar.injEq, true_and]
    rw [← toNat_ofInt_eq_scalar width _ rfl]
    apply congrArg BitVec.toNat
  case i64.i32.isTrue _ | i32.i64 =>
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_ofInt, BitVec.toInt_signExtend]
    try omega
  all_goals
    apply BitVec.eq_of_toNat_eq
    first
    | simp
    | ( simp only [Int64.toBitVec_ofNat', Int32.toBitVec_ofNat', BitVec.toNat_ofNat,
          BitVec.toNat_ofInt, UInt32.toBitVec_toInt32, UInt32.toNat_toBitVec, UInt64.toNat_toUInt32]
        omega)

/-- A value-preserving conversion in the normal form agrees with Core's on their numbers. -/
public theorem unK_conv (width : Width) {target : Core.Scalar} (call : UnKCall)
    (isConv : call.spec.op = .conv target) (ran : call.Ran) : call.Matches width := by
  rcases call with ⟨⟨op, scalar⟩, arg, cont⟩
  dsimp only at isConv
  subst isConv
  cases ht : target.signed
  · exact unK_conv_unsigned width ht ran
  · exact unK_conv_signed width ht ran

/-- A wrapping conversion in the normal form agrees with Core's on their numbers. -/
public theorem unK_convW (width : Width) {target : Core.Scalar} (call : UnKCall)
    (isConvW : call.spec.op = .convW target) (ran : call.Ran) : call.Matches width := by
  rcases call with ⟨⟨op, scalar⟩, arg, cont⟩
  dsimp only at isConvW
  subst isConvW
  dsimp only [UnKCall.Ran, UnKCall.Matches] at ran ⊢
  cases scalar <;> cases target <;> simp only [unK, reduceCtorEq] at ran
  all_goals
    first
    | contradiction
    | refine ⟨_, ?_, ran⟩
  all_goals
    clear ran cont
    simp only [UnOp.apply, Scalar.hasWrap, Bool.and_self, ↓reduceIte, Core.Scalar.nat, Code.val,
      Data.toVal, Option.some.injEq, Val.scalar.injEq, true_and]
  case u64.i64 | u64.u32 | u32.i32 =>
    have hlt := arg.toNat_lt
    simp [Scalar.ofInt, Scalar.toInt, Scalar.signed, Scalar.size]
    try omega
  case i64.u64 | i32.u32 =>
    first
    | ( rw [toInt_i64, show arg.toUInt64.toNat = arg.toBitVec.toNat from rfl, ←
          Int64.toInt_toBitVec]
        exact
          (BitVec.toNat_ofInt (n := 64) (i := arg.toBitVec.toInt)).symm.trans
            (congrArg BitVec.toNat BitVec.ofInt_toInt))
    | ( rw [toInt_i32, show arg.toUInt32.toNat = arg.toBitVec.toNat from rfl, ←
          Int32.toInt_toBitVec]
        exact
          (BitVec.toNat_ofInt (n := 32) (i := arg.toBitVec.toInt)).symm.trans
            (congrArg BitVec.toNat BitVec.ofInt_toInt))
  case i64.i32 =>
    rw [toInt_i64, ← toNat_ofInt_eq_scalar width _ rfl]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_toInt_eq
    rw [Int32.toInt_toBitVec, Int64.toInt_toInt32, BitVec.toInt_ofInt]

end Millipede.Typed
