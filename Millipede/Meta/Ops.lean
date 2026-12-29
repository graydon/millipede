module

public import Std.Tactic.Do
public import Std.WP
meta import Lean.Elab.Command

/-!
# The vocabulary of normal forms

The normal form of an `mp def` is an ordinary Lean function in the `Option` monad, where `none`
means that an obligation failed. This file holds the Lean types and operations that normal forms
are written with: the size type `usize`, the array type `Arr`, `Result`, the checked versions of
the partial operations, which return `none` when their obligation does not hold, and the range
that a Millipede loop runs over. It also declares the surface syntax that Millipede adds to Lean's
terms, such as `+%` and `&mut`.

Each checked operation is tagged `@[spec]`, so `vcgen` unfolds it to a test whose failing branch
turns the operation's obligation into a goal.
-/

namespace Millipede

/-! A size, length, index or offset has the type `usize`, which is another name for `Nat`, and
the obligations of size arithmetic keep its values at most `sizeMax`. The name resolves to the
constant `Nat` itself rather than to a definition that unfolds to it, so a comparison of sizes is
a comparison of natural numbers that `omega` reads. -/

public section

run_cmd
  Lean.modifyEnv (Lean.addAlias · `Millipede.usize ``Nat)

end

/-- The largest size that every target holds in a word, `2^32 - 1`. An obligation on a size
holds for every target when it holds for this bound. -/
@[expose]
public def sizeMax : Nat :=
  2 ^ 32 - 1

/-- `Arr α n`, the array of `n` elements of type `α`. -/
public abbrev Arr (α : Type) (n : Nat) :=
  Vector α n

@[expose] public section

/-- `Result ε α`, either `ok a` or `err e`. It is linear in Millipede, so a value of it must be
used exactly once. -/
inductive Result (ε α : Type) where
  /-- a result -/
  | ok (a : α)
  /-- an error -/
  | err (e : ε)
  deriving DecidableEq, Repr, Inhabited

export Result (ok err)

end

/-- A scalar type of Millipede, with its values read as natural numbers below `bound`. -/
public class Scalar (α : Type) where
  /-- the natural number a value stands for -/
  toNat : α → Nat
  /-- one more than the largest value of the type -/
  bound : Nat

public instance : Scalar UInt64 :=
  ⟨UInt64.toNat, 2 ^ 64⟩

public instance : Scalar UInt8 :=
  ⟨UInt8.toNat, 2 ^ 8⟩

public instance : Scalar usize :=
  ⟨id, sizeMax + 1⟩

public instance : Scalar UInt32 :=
  ⟨UInt32.toNat, 2 ^ 32⟩

/-- A signed scalar type of Millipede, with its values read as integers between `min` and
`max`. -/
public class Signed (α : Type) where
  /-- the integer a value stands for -/
  toInt : α → Int
  /-- the smallest integer of the type -/
  min : Int
  /-- the largest integer of the type -/
  max : Int

public instance : Signed Int64 :=
  ⟨Int64.toInt, -9223372036854775808, 9223372036854775807⟩

public instance : Signed Int32 :=
  ⟨Int32.toInt, -2147483648, 2147483647⟩

/-! Each checked operation is tagged `@[spec]`, so `vcgen` unfolds it to a test whose failing
branch makes the operation's obligation a goal. -/

namespace Op

/-- `a + b`, defined when the sum is below the type's bound. -/
@[spec, expose]
public def add {α : Type} [Scalar α] [Add α] (a b : α) : Option α :=
  if Scalar.toNat a + Scalar.toNat b < Scalar.bound α then pure (a + b) else throw ()

/-- `a - b`, defined when `b ≤ a`. -/
@[spec, expose]
public def sub {α : Type} [Scalar α] [Sub α] (a b : α) : Option α :=
  if Scalar.toNat b ≤ Scalar.toNat a then pure (a - b) else throw ()

/-- `a * b`, defined when the product is below the type's bound. -/
@[spec, expose]
public def mul {α : Type} [Scalar α] [Mul α] (a b : α) : Option α :=
  if Scalar.toNat a * Scalar.toNat b < Scalar.bound α then pure (a * b) else throw ()

/-- `a / b`, defined when `b` is not zero. -/
@[spec, expose]
public def div {α : Type} [Scalar α] [Div α] (a b : α) : Option α :=
  if Scalar.toNat b ≠ 0 then pure (a / b) else throw ()

/-- `a % b`, defined when `b` is not zero. -/
@[spec, expose]
public def mod {α : Type} [Scalar α] [Mod α] (a b : α) : Option α :=
  if Scalar.toNat b ≠ 0 then pure (a % b) else throw ()

/-- `a <<< b` on words and bytes, defined when the shift is below the width. -/
@[spec, expose]
public def shl {α : Type} [Scalar α] [HShiftLeft α α α] (width : Nat) (a b : α) : Option α :=
  if Scalar.toNat b < width then pure (a <<< b) else throw ()

/-- `a >>> b` on words and bytes, defined when the shift is below the width. -/
@[spec, expose]
public def shr {α : Type} [Scalar α] [HShiftRight α α α] (width : Nat) (a b : α) : Option α :=
  if Scalar.toNat b < width then pure (a >>> b) else throw ()

/-- `a + b` on a signed type, defined when the sum lies in the type. -/
@[spec, expose]
public def sadd {α : Type} [Signed α] [Add α] (a b : α) : Option α :=
  if
      Signed.min α ≤ Signed.toInt a + Signed.toInt b ∧
        Signed.toInt a + Signed.toInt b ≤ Signed.max α then
    pure (a + b)
  else throw ()

/-- `a - b` on a signed type, defined when the difference lies in the type. -/
@[spec, expose]
public def ssub {α : Type} [Signed α] [Sub α] (a b : α) : Option α :=
  if
      Signed.min α ≤ Signed.toInt a - Signed.toInt b ∧
        Signed.toInt a - Signed.toInt b ≤ Signed.max α then
    pure (a - b)
  else throw ()

/-- `a * b` on a signed type, defined when the product lies in the type. -/
@[spec, expose]
public def smul {α : Type} [Signed α] [Mul α] (a b : α) : Option α :=
  if
      Signed.min α ≤ Signed.toInt a * Signed.toInt b ∧
        Signed.toInt a * Signed.toInt b ≤ Signed.max α then
    pure (a * b)
  else throw ()

/-- `a / b` on a signed type, truncating toward zero, defined when `b` is not zero and the quotient
is not the one that overflows, the smallest integer divided by -1. -/
@[spec, expose]
public def sdiv {α : Type} [Signed α] [Div α] (a b : α) : Option α :=
  if Signed.toInt b ≠ 0 ∧ ¬(Signed.toInt a = Signed.min α ∧ Signed.toInt b = -1) then pure (a / b)
  else throw ()

/-- `a % b` on a signed type, whose sign is the dividend's, defined when `b` is not zero. -/
@[spec, expose]
public def smod {α : Type} [Signed α] [Mod α] (a b : α) : Option α :=
  if Signed.toInt b ≠ 0 then pure (a % b) else throw ()

/-- `a <<< b` on a signed type, defined when the shift is not negative and below the width. -/
@[spec, expose]
public def sshl {α : Type} [Signed α] [HShiftLeft α α α] (width : Nat) (a b : α) : Option α :=
  if 0 ≤ Signed.toInt b ∧ Signed.toInt b < width then pure (a <<< b) else throw ()

/-- `a >>> b` on a signed type, which shifts in copies of the sign bit, defined when the shift is
not negative and below the width. -/
@[spec, expose]
public def sshr {α : Type} [Signed α] [HShiftRight α α α] (width : Nat) (a b : α) : Option α :=
  if 0 ≤ Signed.toInt b ∧ Signed.toInt b < width then pure (a >>> b) else throw ()

/-- `x.toInt64` of a word, defined when the word is below `2^63`. -/
@[spec, expose]
public def wordToI64 (x : UInt64) : Option Int64 :=
  if x.toNat < 2 ^ 63 then pure x.toInt64 else throw ()

/-- `x.toUInt64` of an `Int64`, defined when it is not negative. -/
@[spec, expose]
public def i64ToWord (x : Int64) : Option UInt64 :=
  if 0 ≤ x.toInt then pure x.toUInt64 else throw ()

/-- `x.toUsize` of an `Int64`, defined when it is not negative and at most `sizeMax`. -/
@[spec, expose]
public def i64ToUsize (x : Int64) : Option usize :=
  if 0 ≤ x.toInt ∧ x.toInt ≤ sizeMax then pure x.toInt.toNat else throw ()

/-- `x.toInt64` of a size, defined when it is at most `sizeMax`, as every size of a run is. -/
@[spec, expose]
public def usizeToI64 (x : usize) : Option Int64 :=
  if x ≤ sizeMax then pure (Int64.ofNat x) else throw ()

/-- `x.toInt32` of an `Int64`, defined when it lies in `Int32`. -/
@[spec, expose]
public def i64ToI32 (x : Int64) : Option Int32 :=
  if -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 then pure x.toInt32 else throw ()

/-- `x.toUInt32` of a word, defined when the word is below `2^32`. -/
@[spec, expose]
public def wordToU32 (x : UInt64) : Option UInt32 :=
  if x.toNat < 2 ^ 32 then pure x.toUInt32 else throw ()

/-- `x.toInt32` of a word, defined when the word is below `2^31`. -/
@[spec, expose]
public def wordToI32 (x : UInt64) : Option Int32 :=
  if x.toNat < 2147483648 then pure x.toUInt32.toInt32 else throw ()

/-- `x.toUInt32` of an `Int64`, defined when it is not negative and below `2^32`. -/
@[spec, expose]
public def i64ToU32 (x : Int64) : Option UInt32 :=
  if 0 ≤ x.toInt ∧ x.toInt < 4294967296 then pure x.toUInt64.toUInt32 else throw ()

/-- `x.toUInt8` of an `Int64`, defined when it is not negative and below 256. -/
@[spec, expose]
public def i64ToU8 (x : Int64) : Option UInt8 :=
  if 0 ≤ x.toInt ∧ x.toInt < 256 then pure x.toUInt64.toUInt8 else throw ()

/-- `x.toUInt32` of an `Int32`, defined when it is not negative. -/
@[spec, expose]
public def i32ToU32 (x : Int32) : Option UInt32 :=
  if 0 ≤ x.toInt then pure x.toUInt32 else throw ()

/-- `x.toUInt64` of an `Int32`, defined when it is not negative. -/
@[spec, expose]
public def i32ToWord (x : Int32) : Option UInt64 :=
  if 0 ≤ x.toInt then pure x.toUInt32.toUInt64 else throw ()

/-- `x.toUsize` of an `Int32`, defined when it is not negative. -/
@[spec, expose]
public def i32ToUsize (x : Int32) : Option usize :=
  if 0 ≤ x.toInt then pure x.toInt.toNat else throw ()

/-- `x.toUInt8` of an `Int32`, defined when it is not negative and below 256. -/
@[spec, expose]
public def i32ToU8 (x : Int32) : Option UInt8 :=
  if 0 ≤ x.toInt ∧ x.toInt < 256 then pure x.toUInt32.toUInt8 else throw ()

/-- `x.toInt32` of a `UInt32`, defined when it is below `2^31`. -/
@[spec, expose]
public def u32ToI32 (x : UInt32) : Option Int32 :=
  if x.toNat < 2147483648 then pure x.toInt32 else throw ()

/-- `x.toUInt8` of a `UInt32`, defined when it is below 256. -/
@[spec, expose]
public def u32ToU8 (x : UInt32) : Option UInt8 :=
  if x.toNat < 256 then pure x.toUInt8 else throw ()

/-- `x.toUInt32` of a size, defined when the size is below `2^32`. -/
@[spec, expose]
public def usizeToU32 (x : usize) : Option UInt32 :=
  if x < 4294967296 then pure (UInt32.ofNat x) else throw ()

/-- `x.toInt32` of a size, defined when the size is below `2^31`. -/
@[spec, expose]
public def usizeToI32 (x : usize) : Option Int32 :=
  if x < 2147483648 then pure (Int32.ofNat x) else throw ()

/-- `x.toUsize` of a word, defined when the word is at most `sizeMax`. -/
@[spec, expose]
public def wordToUsize (x : UInt64) : Option usize :=
  if x.toNat ≤ sizeMax then pure x.toNat else throw ()

/-- `x.toUInt8` of a word, defined when the word is below 256. -/
@[spec, expose]
public def wordToU8 (x : UInt64) : Option UInt8 :=
  if x.toNat < 256 then pure x.toUInt8 else throw ()

/-- `x.toUInt8` of a size, defined when the size is below 256. -/
@[spec, expose]
public def usizeToU8 (x : usize) : Option UInt8 :=
  if x < 256 then pure x.toUInt8 else throw ()

/-- `x.toUInt64` of a size, defined when the size is at most `sizeMax`, as every size of a run
is. -/
@[spec, expose]
public def usizeToWord (x : usize) : Option UInt64 :=
  if x ≤ sizeMax then pure x.toUInt64 else throw ()

/-- `a[i]`, defined when `i` is in range. -/
@[spec, expose]
public def idx {α : Type} {n : Nat} (a : Arr α n) (i : usize) : Option α :=
  if h : i < n then pure a[i] else throw ()

/-- The array `a` with element `i` replaced by `v`, defined when `i` is in range. -/
@[spec, expose]
public def set {α : Type} {n : Nat} (a : Arr α n) (i : usize) (v : α) : Option (Arr α n) :=
  if h : i < n then pure (a.set i v) else throw ()

end Op

/-- `mulHi a b`, the high word of the unsigned product of two words, which is defined everywhere.
With `a * b`, which wraps to the low word, it gives the whole product of 128 bits. -/
@[expose]
public def mulHi (a b : UInt64) : UInt64 :=
  UInt64.ofNat (a.toNat * b.toNat / 2 ^ 64)

/-- `bitsToInt64 x`, the `Int64` whose two's-complement bits are the word's: a word of `2^63` or
more is read as a negative integer. -/
@[expose]
public def bitsToInt64 (x : UInt64) : Int64 :=
  x.toInt64

/-- `bitsToUInt64 x`, the word whose bits are the `Int64`'s two's-complement bits: a negative
integer `i` is read as `i + 2^64`. -/
@[expose]
public def bitsToUInt64 (x : Int64) : UInt64 :=
  x.toUInt64

/-- `bitsToInt32 x`, the `Int32` whose two's-complement bits are the `UInt32`'s. -/
@[expose]
public def bitsToInt32 (x : UInt32) : Int32 :=
  x.toInt32

/-- `bitsToUInt32 x`, the `UInt32` whose bits are the `Int32`'s two's-complement bits. -/
@[expose]
public def bitsToUInt32 (x : Int32) : UInt32 :=
  x.toUInt32

/-- The number of `mulHi a b` is the product's divided by `2^64`. -/
@[simp]
public theorem toNat_mulHi (a b : UInt64) : (mulHi a b).toNat = a.toNat * b.toNat / 2 ^ 64 :=
  UInt64.toNat_ofNat_of_lt' (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' a.toNat_lt b.toNat_lt))

/-- A product of two words is its high word times `2^64` plus its low word. -/
public theorem toNat_mul_wide (a b : UInt64) :
    a.toNat * b.toNat = (mulHi a b).toNat * 2 ^ 64 + (a * b).toNat := by
  rw [toNat_mulHi, UInt64.toNat_mul]
  omega

/-- The counter values of a loop `for i in lo...<hi`, from `lo` up to but not including `hi`.
The list is built by structural recursion on its length, so the kernel evaluates a loop over
it. -/
public structure Range (α : Type) where
  /-- the first value of the counter -/
  lo : α
  /-- the bound, which the counter stays below -/
  hi : α

/-- A type whose values a loop counter takes, with the successor that a loop steps by. -/
public class Counter (α : Type) extends Scalar α where
  /-- the value that stands for the natural number `n` -/
  ofNat : Nat → α
  /-- a number below some value of the type stands for itself -/
  toNat_ofNat : ∀ (n : Nat) (x : α), n < toNat x → toNat (ofNat n) = n

public instance : Counter UInt64 where
  ofNat := UInt64.ofNat
  toNat_ofNat _ x h := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h x.toNat_lt)

public instance : Counter UInt8 where
  ofNat := UInt8.ofNat
  toNat_ofNat _ x h := UInt8.toNat_ofNat_of_lt' (Nat.lt_trans h x.toNat_lt)

public instance : Counter usize where
  ofNat := id
  toNat_ofNat _ _ _ := rfl

public instance : Counter UInt32 where
  ofNat := UInt32.ofNat
  toNat_ofNat _ x h := UInt32.toNat_ofNat_of_lt' (Nat.lt_trans h x.toNat_lt)

/-- An `Int64` counts by its two's-complement pattern, which is how Core reads its number. -/
public instance : Scalar Int64 :=
  ⟨fun x => x.toBitVec.toNat, 2 ^ 64⟩

public instance : Counter Int64 where
  ofNat := Int64.ofNat
  toNat_ofNat n x h := by
    have := x.toBitVec.isLt
    simp only [Scalar.toNat] at h ⊢
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- An `Int32` counts by its two's-complement pattern, which is how Core reads its number. -/
public instance : Scalar Int32 :=
  ⟨fun x => x.toBitVec.toNat, 2 ^ 32⟩

public instance : Counter Int32 where
  ofNat := Int32.ofNat
  toNat_ofNat n x h := by
    have := x.toBitVec.isLt
    simp only [Scalar.toNat] at h ⊢
    rw [Int32.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

@[simp, grind =]
public theorem Scalar.toNat_u64 (x : UInt64) : Scalar.toNat x = x.toNat :=
  (rfl)

@[simp, grind =]
public theorem Scalar.toNat_u8 (x : UInt8) : Scalar.toNat x = x.toNat :=
  (rfl)

@[simp, grind =]
public theorem Scalar.toNat_usize (x : usize) : Scalar.toNat x = x :=
  (rfl)

@[simp, grind =]
public theorem Scalar.bound_u64 : Scalar.bound UInt64 = 2 ^ 64 :=
  (rfl)

@[simp, grind =]
public theorem Scalar.bound_u8 : Scalar.bound UInt8 = 2 ^ 8 :=
  (rfl)

@[simp, grind =]
public theorem Scalar.bound_usize : Scalar.bound usize = sizeMax + 1 :=
  (rfl)

@[simp, grind =]
public theorem Scalar.toNat_u32 (x : UInt32) : Scalar.toNat x = x.toNat :=
  (rfl)

@[simp, grind =]
public theorem Scalar.bound_u32 : Scalar.bound UInt32 = 2 ^ 32 :=
  (rfl)

@[simp, grind =]
public theorem Signed.toInt_i64 (x : Int64) : Signed.toInt x = x.toInt :=
  (rfl)

@[simp, grind =]
public theorem Signed.min_i64 : Signed.min Int64 = -9223372036854775808 :=
  (rfl)

@[simp, grind =]
public theorem Signed.max_i64 : Signed.max Int64 = 9223372036854775807 :=
  (rfl)

@[simp, grind =]
public theorem Signed.toInt_i32 (x : Int32) : Signed.toInt x = x.toInt :=
  (rfl)

@[simp, grind =]
public theorem Signed.min_i32 : Signed.min Int32 = -2147483648 :=
  (rfl)

@[simp, grind =]
public theorem Signed.max_i32 : Signed.max Int32 = 2147483647 :=
  (rfl)

/-- An `Int32`'s order is its integer's. -/
@[grind =]
public theorem Signed.le_i32 (a b : Int32) : (a ≤ b) = (a.toInt ≤ b.toInt) :=
  propext Int32.le_iff_toInt_le

/-- An `Int32`'s strict order is its integer's. -/
@[grind =]
public theorem Signed.lt_i32 (a b : Int32) : (a < b) = (a.toInt < b.toInt) :=
  propext Int32.lt_iff_toInt_lt

/-- An `Int64`'s order is its integer's, which `grind` reads where a body compares `Int64`s. -/
@[grind =]
public theorem Signed.le_i64 (a b : Int64) : (a ≤ b) = (a.toInt ≤ b.toInt) :=
  propext Int64.le_iff_toInt_le

/-- An `Int64`'s strict order is its integer's. -/
@[grind =]
public theorem Signed.lt_i64 (a b : Int64) : (a < b) = (a.toInt < b.toInt) :=
  propext Int64.lt_iff_toInt_lt

/-- A size or a numeral is its own integer as an `Int64`. -/
@[grind =]
public theorem Signed.toInt_ofNat_i64 {n : Nat} (h : n ≤ sizeMax) : (Int64.ofNat n).toInt = n := by
  have hs : sizeMax = 4294967295 := rfl
  rw [← Int64.toInt_toBitVec, BitVec.toInt_eq_toNat_cond, Int64.toBitVec_ofNat', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- The counter values of a range, in order. -/
@[expose]
public def Range.toList {α : Type} [Counter α] (r : Range α) : List α :=
  (List.range' (Scalar.toNat r.lo) (Scalar.toNat r.hi - Scalar.toNat r.lo)).map Counter.ofNat

public instance {α : Type} {m : Type → Type} [Monad m] [Counter α] : ForIn m (Range α) α where
  forIn r init f := forIn r.toList init f

/-- A counter value of a range lies between its bounds. -/
public theorem Range.mem_toList {α : Type} [Counter α] {r : Range α} {cur : α}
    (h : cur ∈ r.toList) :
    Scalar.toNat r.lo ≤ Scalar.toNat cur ∧ Scalar.toNat cur < Scalar.toNat r.hi := by
  -- a value of the list is `ofNat k` for a `k` between the bounds, which stands for itself
  simp only [Range.toList, List.mem_map, List.mem_range'_1] at h
  obtain ⟨k, hk, rfl⟩ := h
  rw [Counter.toNat_ofNat k r.hi (by omega)]
  omega

/-- The value at which a loop over a range is split lies between the range's bounds. This is the
fact about the counter that the obligations of a loop's body use. -/
@[grind →]
public theorem Range.bounds_of_split {α : Type} [Counter α] {r : Range α} {pref suff : List α}
    {cur : α} (h : r.toList = pref ++ cur :: suff) :
    Scalar.toNat r.lo ≤ Scalar.toNat cur ∧ Scalar.toNat cur < Scalar.toNat r.hi :=
  Range.mem_toList (by simp [h])

/-- A loop over a range split at the counter value `cur` has done `pref.length` iterations, so
`cur` is the lower bound plus that count, and the values done and left make up the range. The
proofs of loops use it to bound the counter and to count iterations. -/
public theorem Range.split_eq {α : Type} [Counter α] {r : Range α} {pref suff : List α} {cur : α}
    (h : r.toList = pref ++ cur :: suff) :
    Scalar.toNat cur = Scalar.toNat r.lo + pref.length ∧
      pref.length + suff.length + 1 = Scalar.toNat r.hi - Scalar.toNat r.lo := by
  -- the length of both sides counts the values, and the value at `pref.length` is `cur`
  have hl := congrArg List.length h
  have hget := congrArg (·[pref.length]?) h
  simp only [Range.toList, List.length_map, List.length_range', List.length_append,
    List.length_cons] at hl
  simp only [Range.toList, List.getElem?_map, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero] at hget
  rw [List.getElem?_range' (by omega)] at hget
  simp only [Option.map_some, Option.some.injEq] at hget
  have hlt : Scalar.toNat r.lo + pref.length < Scalar.toNat r.hi := by omega
  refine ⟨?_, by omega⟩
  rw [← hget, Counter.toNat_ofNat _ r.hi (by simpa using hlt)]
  simp

/-- `Range.split_eq` for a loop over `0...<n` of sizes. -/
public theorem Range.split_usize {n : Nat} {pref suff : List Nat} {cur : Nat}
    (h : ({ lo := 0, hi := n } : Range usize).toList = pref ++ cur :: suff) :
    cur = pref.length ∧ pref.length + suff.length + 1 = n := by
  have := Range.split_eq h
  simp only [Scalar.toNat_usize] at this
  omega

/-- A loop over `0...<n` of sizes runs `n` times. -/
public theorem length_range_usize (n : Nat) :
    ({ lo := 0, hi := n } : Range usize).toList.length = n := by simp [Range.toList]

/-- A loop over a range is a loop over its list of counter values, so `vcgen` proves it with an
invariant over the values done and the values left. -/
@[spec]
-- readability-allow: binders (vcgen @[spec] rule for Range.forIn)
public theorem Range.forIn_eq {α β : Type} {m : Type → Type} [Monad m] [Counter α] (r : Range α)
    (init : β) (f : α → β → m (ForInStep β)) : forIn r init f = forIn r.toList init f :=
  (rfl)

open Std.WP in
/-- A total-correctness triple about an `Option` program gives a result that meets the
postcondition: when the precondition holds, the program returns `some r` and `r` meets the
postcondition. The exception postcondition `⊥` rules out `none`. -/
public theorem Triple.option_some {α : Type} {x : Option α} {pre : Prop} {post : α → Prop}
    (h : Std.WP.Triple x pre post Lean.Order.bot) (hpre : pre) : ∃ r, x = some r ∧ post r := by
  -- `wp` of an `Option` program is a `match` on it, and `⊥` is false at the `none` arm
  have hwp := h.le_wp hpre
  cases x with
  | none => exact (Lean.Order.bot_le (fun _ : Unit => False) () hwp).elim
  | some a => exact ⟨a, rfl, hwp⟩

open Std.WP in
/-- The result of a call meets the callee's postcondition, when the callee's triple holds and its
result means that its precondition held, as `g.pre_of_isSome` says of a callee `g`. -/
-- readability-allow: binders (public API consumed by Meta proofs and external examples)
public theorem Triple.post_of_eq_some {α : Type} {x : Option α} {pre : Prop} {post : α → Prop}
    (a : α) (h : Std.WP.Triple x pre post Lean.Order.bot) (hpre : x.isSome = true → pre)
    (hx : x = some a) : post a := by
  obtain ⟨r, hr, hpost⟩ := Triple.option_some h (hpre (by simp [hx]))
  cases hx.symm.trans hr
  exact hpost

open Std.WP in
/-- A statement after an `if` meets the postcondition when the `if` gives a result and the
statement meets it from every result the `if` gives. `mp def` hands this rule to `vcgen`, so the
statement after an `if` is verified once, under the hypothesis that names the `if`'s result,
rather than once in each branch, and the conditions stay linear in the number of `if`s in
sequence. The rule loses nothing, because an `Option` program's `wp` is its result's. -/
-- readability-allow: binders (vcgen join rule; flat binders required for vcgen unification)
public theorem Spec.bind_ite {α β : Type} {c : Prop} [Decidable c] {t e : Option α}
    {k : α → Option β} {post : β → Prop} {epost : Unit → Prop} :
    Triple ((if c then t else e) >>= k)
      (Lean.Order.meet (wp (if c then t else e) (fun _ => True) epost)
        (∀ r, (if c then t else e) = some r → wp (k r) post epost))
      post epost := by
  constructor
  cases (if c then t else e) <;> simp
  exact id

/-- A failed normal form gives no result. -/
public theorem isSome_throw {α : Type} : (throw () : Option α).isSome = false :=
  (rfl)

/-- A normal form that tests its precondition first gives a result only where the precondition
holds. `f.pre_of_isSome` applies it to the unfolded normal form, which unification reaches without
walking the body. -/
public theorem pre_of_isSome_guard {α : Type} {P : Prop} {_ : Decidable P} {a : Option α}
    (h : (if P then a else (throw () : Option α)).isSome = true) : P := by
  by_cases hp : P
  · exact hp
  · simp [hp] at h

/-- A word's number is below `2^64`, written as the numeral that `simp` leaves. -/
public theorem toNat_lt_u64 (x : UInt64) : x.toNat < 18446744073709551616 :=
  x.toNat_lt_size

/-- A byte's number is below `2^8`, written as the numeral that `simp` leaves. -/
public theorem toNat_lt_u8 (x : UInt8) : x.toNat < 256 :=
  x.toNat_lt_size

/-- A byte's number is at most 255, the form `simp` leaves of `x.toNat < 256`. -/
public theorem toNat_le_255_u8 (x : UInt8) : x.toNat ≤ 255 :=
  Nat.lt_succ_iff.mp x.toNat_lt

/-- A word's number is at most `2^64 - 1`, the form `simp` leaves of `x.toNat < 2^64`. -/
public theorem toNat_le_u64 (x : UInt64) : x.toNat ≤ 18446744073709551615 :=
  Nat.lt_succ_iff.mp x.toNat_lt

/-- Character literals convert to scalar constants outside `mp def` bodies. -/
public instance : Coe Char UInt64 :=
  ⟨fun c => UInt64.ofNat c.toNat⟩

public instance : Coe Char UInt8 :=
  ⟨fun c => UInt8.ofNat c.toNat⟩

public instance : Coe Char UInt32 :=
  ⟨fun c => UInt32.ofNat c.toNat⟩

public instance : Coe Char Int64 :=
  ⟨fun c => Int64.ofNat c.toNat⟩

public instance : Coe Char Int32 :=
  ⟨fun c => Int32.ofNat c.toNat⟩

public instance : Coe Char Nat :=
  ⟨Char.toNat⟩

end Millipede

public section

namespace Millipede.Syntax

/-- `a +% b`, addition that wraps. -/
syntax :65 term:65 " +% " term:66 : term

/-- `a -% b`, subtraction that wraps. -/
syntax :65 term:65 " -% " term:66 : term

/-- `a *% b`, multiplication that wraps. -/
syntax :70 term:70 " *% " term:71 : term

/-- `a +? b`, addition that tests whether the sum fits and returns a `Result`. -/
syntax :65 term:65 " +? " term:66 : term

/-- `a -? b`, subtraction that tests whether the result is not negative. -/
syntax :65 term:65 " -? " term:66 : term

/-- `a *? b`, multiplication that tests whether the product fits. -/
syntax :70 term:70 " *? " term:71 : term

/-- `&mut p`, an exclusive reference to a place, and `&mut T`, the type of one. -/
syntax :max "&mut " term:max : term

/-- `&p`, a shared reference to a place, and `&T`, the type of one. -/
syntax :max "&" term:max : term

/-- `#b"…"`, the bytes of a byte-string literal: each character is ASCII and stands for its own
byte, and the escape `\xNN` stands for the byte `NN`. -/
syntax :max (name := byteStr) "#b" noWs str : term

/-- `#x"…"`, the bytes that pairs of hex digits spell, with whitespace between them ignored. -/
syntax :max (name := hexStr) "#x" noWs str : term

/-- `try? e`, early-return propagation for a `Result`-returning call inside `mp def`. -/
syntax (name := mpTry) "try? " term : term

macro_rules
  | `($a +% $b) => `($a + $b)
  | `($a -% $b) => `($a - $b)
  | `($a *% $b) => `($a * $b)

end Millipede.Syntax

end
