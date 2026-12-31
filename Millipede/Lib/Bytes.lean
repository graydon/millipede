module

public import Millipede.Meta

/-!
# Byte-order fields

A wire format or an on-disk structure stores each number in a fixed byte order, and a missing or
doubled byte swap is a classic bug of network stacks. A byte-order field is an array of two, four
or eight bytes tagged by a type index with its order, so `BE2` is a big-endian number of two
bytes and `LE4` a little-endian one of four. The tag is erased before Core, so a field costs only
its bytes, and a field of one order passed where the other is expected, or where a word is
expected, is a type error.

`BE2.get x` reads the number a field holds and ensures `result = decodeBE x.bytes.toList`, with
the bound `result < 2^16` that a caller adding fields needs, and `BE2.of v` makes the field that
holds `v`, with the obligation that `v` fits in two bytes, and
ensures that its bytes are `encodeBE 2 v`. A contract therefore speaks of the number and of the
list of bytes, never of a shift or a mask, and the round trip `decodeBE (encodeBE w v) = v % 256^w`
is proved once for every width. Each function reads or writes the bytes one at a time, because
Core has no unaligned loads, and is `inline`, so a use costs a few shifts and no call.

The proofs of `get` rest on `wordBE`, the fold over the bytes that the code unrolls, whose value
is `decodeBE` for every list of at most eight bytes by `toNat_wordBE`.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Lib

/-- The order in which a field stores its bytes, a type index. -/
public inductive Order where
  /-- the most significant byte first, the order of network protocols -/
  | big
  /-- the least significant byte first -/
  | little

/-- A number of two bytes stored in the order `order`. This is data. -/
public structure Bytes2 (order : Order) where
  /-- the bytes as they are stored -/
  bytes : Arr UInt8 2
  deriving Data

/-- A number of four bytes stored in the order `order`. This is data. -/
public structure Bytes4 (order : Order) where
  /-- the bytes as they are stored -/
  bytes : Arr UInt8 4
  deriving Data

/-- A number of eight bytes stored in the order `order`. This is data. -/
public structure Bytes8 (order : Order) where
  /-- the bytes as they are stored -/
  bytes : Arr UInt8 8
  deriving Data

/-- A big-endian number of two bytes. -/
public abbrev BE2 :=
  Bytes2 .big

/-- A little-endian number of two bytes. -/
public abbrev LE2 :=
  Bytes2 .little

/-- A big-endian number of four bytes. -/
public abbrev BE4 :=
  Bytes4 .big

/-- A little-endian number of four bytes. -/
public abbrev LE4 :=
  Bytes4 .little

/-- A big-endian number of eight bytes. -/
public abbrev BE8 :=
  Bytes8 .big

/-- A little-endian number of eight bytes. -/
public abbrev LE8 :=
  Bytes8 .little

/-! ## The model -/

/-- The number whose bytes, most significant first, are `l`. -/
@[expose]
public def decodeBE (l : List UInt8) : Nat :=
  l.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The `w` bytes of `v`, most significant first, dropping the bytes above them. -/
@[expose]
public def encodeBE : Nat → Nat → List UInt8
  | 0, _ => []
  | w + 1, v => encodeBE w (v / 256) ++ [UInt8.ofNat v]

/-- The number whose bytes, least significant first, are `l`. -/
@[expose]
public def decodeLE (l : List UInt8) : Nat :=
  decodeBE l.reverse

/-- The `w` bytes of `v`, least significant first, dropping the bytes above them. -/
@[expose]
public def encodeLE (w v : Nat) : List UInt8 :=
  (encodeBE w v).reverse

/-- Appending a byte shifts the number up by a byte. -/
public theorem decodeBE_append (l : List UInt8) (b : UInt8) :
    decodeBE (l ++ [b]) = decodeBE l * 256 + b.toNat := by simp [decodeBE, List.foldl_append]

/-- The number of `n` bytes is below `256^n`. -/
theorem foldl_decode_lt (l : List UInt8) (acc : Nat) :
    l.foldl (fun acc b => acc * 256 + b.toNat) acc < (acc + 1) * 256 ^ l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : acc * 256 + b.toNat + 1 ≤ (acc + 1) * 256 := by
      have := b.toNat_lt
      omega
    have hpow : (acc + 1) * 256 * 256 ^ l.length = (acc + 1) * 256 ^ (l.length + 1) := by
      rw [Nat.pow_succ]
      ac_rfl
    calc
      l.foldl _ (acc * 256 + b.toNat) < (acc * 256 + b.toNat + 1) * 256 ^ l.length := ih _
      _ ≤ (acc + 1) * 256 * 256 ^ l.length := Nat.mul_le_mul_right _ hstep
      _ = (acc + 1) * 256 ^ (l.length + 1) := hpow

/-- The number of `n` bytes is below `256^n`. -/
public theorem decodeBE_lt (l : List UInt8) : decodeBE l < 256 ^ l.length := by
  simpa [decodeBE] using foldl_decode_lt l 0

/-- Decoding the `w` bytes of `v` gives `v` without the bytes above them, the round trip of every
width. -/
@[simp]
public theorem decodeBE_encodeBE (w v : Nat) : decodeBE (encodeBE w v) = v % 256 ^ w := by
  induction w generalizing v with
  | zero => simp [encodeBE, decodeBE, Nat.mod_one]
  | succ w
    ih =>
    rw [encodeBE, decodeBE_append, ih, UInt8.toNat_ofNat',
      show 256 ^ (w + 1) = 256 * 256 ^ w by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]
    omega

/-- The little-endian round trip. -/
@[simp]
public theorem decodeLE_encodeLE (w v : Nat) : decodeLE (encodeLE w v) = v % 256 ^ w := by
  simp [decodeLE, encodeLE]

/-! ## The fold the code unrolls -/

/-- The word whose bytes, most significant first, are `l`, by the shifts and ors that `get`
unrolls. -/
@[expose]
public def wordBE : List UInt8 → UInt64
  | [] => 0
  | b :: l => l.foldl (fun (acc : UInt64) (b : UInt8) => acc <<< 8 ||| b.toUInt64) b.toUInt64

/-- One step of `wordBE` adds a byte below a word of at most seven bytes. -/
theorem toNat_shift_or (acc : UInt64) (b : UInt8) (h : acc.toNat < 2 ^ 56) :
    (acc <<< 8 ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat := by
  have hs : (acc <<< 8).toNat = acc.toNat <<< 8 := by
    rw [UInt64.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq]
    simp
    omega
  rw [UInt64.toNat_or, hs, UInt8.toNat_toUInt64, ←
    Nat.shiftLeft_add_eq_or_of_lt (b.toNat_lt : b.toNat < 2 ^ 8), Nat.shiftLeft_eq]

/-- Bounds ensuring that folding `l` into `acc` fits within 8 bytes without `UInt64` overflow.
This is proof-only evidence. -/
private structure FoldBounds (l : List UInt8) (acc : UInt64) (k : Nat) : Prop where
  /-- the accumulator holds at most `k` bytes -/
  accLt : acc.toNat < 256 ^ k
  /-- the accumulated and remaining bytes together fit in 8 bytes -/
  lenLe : k + l.length ≤ 8

/-- The fold of `wordBE` from a word below `256^k`, over at most `8 - k` bytes, is the fold of
`decodeBE`, because every step stays below `2^64`. -/
theorem toNat_foldl {l : List UInt8} {acc : UInt64} {k : Nat} (hb : FoldBounds l acc k) :
    (l.foldl (fun (acc : UInt64) (b : UInt8) => acc <<< 8 ||| b.toUInt64) acc).toNat =
      l.foldl (fun acc b => acc * 256 + b.toNat) acc.toNat := by
  obtain ⟨hacc, hk⟩ := hb
  induction l generalizing acc k with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons] at hk ⊢
    have h56 : acc.toNat < 2 ^ 56 :=
      Nat.lt_of_lt_of_le hacc
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 7)) (by decide))
    have hblt := b.toNat_lt
    have hnext : (acc <<< 8 ||| b.toUInt64).toNat < 256 ^ (k + 1) := by
      rw [toNat_shift_or _ _ h56, Nat.pow_succ]
      omega
    rw [ih hnext (by omega), toNat_shift_or _ _ h56]

/-- The word of at most eight bytes is the number they encode, proved by applying `toNat_foldl`
to the tail after the leading byte. -/
public theorem toNat_wordBE (l : List UInt8) (h : l.length ≤ 8) :
    (wordBE l).toNat = decodeBE l := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [wordBE, decodeBE, List.foldl_cons]
    have hlen : 1 + l.length ≤ 8 := by
      simp at h
      omega
    rw [toNat_foldl ⟨by simpa using b.toNat_lt, hlen⟩]
    simp

/-- The low byte of a word, as `of` writes each byte. -/
public theorem toUInt8_and_255 (v : UInt64) : (v &&& 255).toUInt8 = UInt8.ofNat v.toNat := by
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt8.toNat_ofNat',
    show UInt64.toNat 255 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- The low byte of a number fits in a byte, the obligation of each byte `of` writes. -/
public theorem and_255_lt (n : Nat) : n &&& 255 < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The two bytes of a word, as `BE2.of` writes them. -/
public theorem encodeBE_two (v : UInt64) :
    encodeBE 2 v.toNat = [(v >>> 8 &&& 255).toUInt8, (v &&& 255).toUInt8] := by
  simp only [encodeBE, toUInt8_and_255, List.nil_append, List.cons_append, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]

/-- The four bytes of a word, as `BE4.of` writes them. -/
public theorem encodeBE_four (v : UInt64) :
    encodeBE 4 v.toNat =
      [(v >>> 24 &&& 255).toUInt8, (v >>> 16 &&& 255).toUInt8, (v >>> 8 &&& 255).toUInt8,
        (v &&& 255).toUInt8] := by
  simp only [encodeBE, toUInt8_and_255, List.nil_append, List.cons_append, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow, Nat.reduceMul,
    Nat.div_div_eq_div_mul]

/-- The eight bytes of a word, as `BE8.of` writes them. -/
public theorem encodeBE_eight (v : UInt64) :
    encodeBE 8 v.toNat =
      [(v >>> 56 &&& 255).toUInt8, (v >>> 48 &&& 255).toUInt8, (v >>> 40 &&& 255).toUInt8,
        (v >>> 32 &&& 255).toUInt8, (v >>> 24 &&& 255).toUInt8, (v >>> 16 &&& 255).toUInt8,
        (v >>> 8 &&& 255).toUInt8, (v &&& 255).toUInt8] := by
  simp only [encodeBE, toUInt8_and_255, List.nil_append, List.cons_append, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow, Nat.reduceMul,
    Nat.div_div_eq_div_mul]

/-- The two elements of an array of two. -/
public theorem toList_two {α : Type} (v : Vector α 2) : v.toList = [v[0], v[1]] := by
  obtain ⟨⟨l⟩, h⟩ := v
  match l, h with
  | [_, _], _ => rfl

/-- The four elements of an array of four. -/
public theorem toList_four {α : Type} (v : Vector α 4) : v.toList = [v[0], v[1], v[2], v[3]] := by
  obtain ⟨⟨l⟩, h⟩ := v
  match l, h with
  | [a, b, c, d], _ => rfl

/-- The eight elements of an array of eight. -/
public theorem toList_eight {α : Type} (v : Vector α 8) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
  obtain ⟨⟨l⟩, h⟩ := v
  match l, h with
  | [a, b, c, d, e, f, g, h], _ => rfl

/-! ## Two bytes -/

public mp def inline BE2.get (x : BE2) ensures result = decodeBE x.bytes.toList ∧ result < 2 ^ 16 :
  UInt64 := x.bytes[0].toUInt64 <<< 8 ||| x.bytes[1].toUInt64

mp prove BE2.get by
  mp_vcgen
  case post =>
    unfold BE2.get.Post
    have hlt := decodeBE_lt x.bytes.toList
    rw [toList_two, ← toNat_wordBE _ (by simp)] at *
    exact ⟨rfl, Nat.lt_of_lt_of_le hlt (by simp)⟩
  all_goals simp_all [Scalar.toNat]

public mp def inline LE2.get (x : LE2) ensures result = decodeLE x.bytes.toList ∧ result < 2 ^ 16 :
  UInt64 := x.bytes[1].toUInt64 <<< 8 ||| x.bytes[0].toUInt64

mp prove LE2.get by
  mp_vcgen
  case post =>
    unfold LE2.get.Post decodeLE
    have hlt := decodeBE_lt x.bytes.toList.reverse
    rw [toList_two, ← toNat_wordBE _ (by simp)] at *
    exact ⟨rfl, Nat.lt_of_lt_of_le hlt (by simp)⟩
  all_goals simp_all [Scalar.toNat]

public mp def inline BE2.of (v : UInt64) requires v < 2 ^ 16 ensures
  result.bytes.toList = encodeBE 2 v : BE2 := ⟨#v[(v >>> 8 &&& 255).toUInt8, (v &&& 255).toUInt8]⟩

mp prove BE2.of by
  mp_vcgen
  case post =>
    simp only [BE2.of.Post, encodeBE_two]
    rfl
  all_goals simp_all [Scalar.toNat, and_255_lt]

public mp def inline LE2.of (v : UInt64) requires v < 2 ^ 16 ensures
  result.bytes.toList = encodeLE 2 v : LE2 := ⟨#v[(v &&& 255).toUInt8, (v >>> 8 &&& 255).toUInt8]⟩

mp prove LE2.of by
  mp_vcgen
  case post =>
    simp only [LE2.of.Post, encodeLE, encodeBE_two]
    rfl
  all_goals simp_all [Scalar.toNat, and_255_lt]

/-! ## Four bytes -/

public mp def inline BE4.get (x : BE4) ensures result = decodeBE x.bytes.toList ∧ result < 2 ^ 32 :
  UInt64 :=
  ((x.bytes[0].toUInt64 <<< 8 ||| x.bytes[1].toUInt64) <<< 8 ||| x.bytes[2].toUInt64) <<< 8 |||
    x.bytes[3].toUInt64

mp prove BE4.get by
  mp_vcgen
  case post =>
    unfold BE4.get.Post
    have hlt := decodeBE_lt x.bytes.toList
    rw [toList_four, ← toNat_wordBE _ (by simp)] at *
    exact ⟨rfl, Nat.lt_of_lt_of_le hlt (by simp)⟩
  all_goals simp_all [Scalar.toNat]

public mp def inline LE4.get (x : LE4) ensures result = decodeLE x.bytes.toList ∧ result < 2 ^ 32 :
  UInt64 :=
  ((x.bytes[3].toUInt64 <<< 8 ||| x.bytes[2].toUInt64) <<< 8 ||| x.bytes[1].toUInt64) <<< 8 |||
    x.bytes[0].toUInt64

mp prove LE4.get by
  mp_vcgen
  case post =>
    unfold LE4.get.Post decodeLE
    have hlt := decodeBE_lt x.bytes.toList.reverse
    rw [toList_four, ← toNat_wordBE _ (by simp)] at *
    exact ⟨rfl, Nat.lt_of_lt_of_le hlt (by simp)⟩
  all_goals simp_all [Scalar.toNat]

public mp def inline BE4.of (v : UInt64) requires v < 2 ^ 32 ensures
  result.bytes.toList = encodeBE 4 v : BE4 :=
  ⟨#v[(v >>> 24 &&& 255).toUInt8, (v >>> 16 &&& 255).toUInt8, (v >>> 8 &&& 255).toUInt8,
      (v &&& 255).toUInt8]⟩

mp prove BE4.of by
  mp_vcgen
  case post =>
    simp only [BE4.of.Post, encodeBE_four]
    rfl
  all_goals simp_all [Scalar.toNat, and_255_lt]

public mp def inline LE4.of (v : UInt64) requires v < 2 ^ 32 ensures
  result.bytes.toList = encodeLE 4 v : LE4 :=
  ⟨#v[(v &&& 255).toUInt8, (v >>> 8 &&& 255).toUInt8, (v >>> 16 &&& 255).toUInt8,
      (v >>> 24 &&& 255).toUInt8]⟩

mp prove LE4.of by
  mp_vcgen
  case post =>
    simp only [LE4.of.Post, encodeLE, encodeBE_four]
    rfl
  all_goals simp_all [Scalar.toNat, and_255_lt]

/-! ## Eight bytes -/

public mp def inline BE8.get (x : BE8) ensures result = decodeBE x.bytes.toList : UInt64 :=
  ((((((x.bytes[0].toUInt64 <<< 8 ||| x.bytes[1].toUInt64) <<< 8 ||| x.bytes[2].toUInt64) <<< 8 |||
                    x.bytes[3].toUInt64) <<<
                  8 |||
                x.bytes[4].toUInt64) <<<
              8 |||
            x.bytes[5].toUInt64) <<<
          8 |||
        x.bytes[6].toUInt64) <<<
      8 |||
    x.bytes[7].toUInt64

mp prove BE8.get by
  mp_vcgen
  case post =>
    unfold BE8.get.Post
    rw [toList_eight, ← toNat_wordBE _ (by simp)]
    rfl
  all_goals simp_all [Scalar.toNat]

public mp def inline LE8.get (x : LE8) ensures result = decodeLE x.bytes.toList : UInt64 :=
  ((((((x.bytes[7].toUInt64 <<< 8 ||| x.bytes[6].toUInt64) <<< 8 ||| x.bytes[5].toUInt64) <<< 8 |||
                    x.bytes[4].toUInt64) <<<
                  8 |||
                x.bytes[3].toUInt64) <<<
              8 |||
            x.bytes[2].toUInt64) <<<
          8 |||
        x.bytes[1].toUInt64) <<<
      8 |||
    x.bytes[0].toUInt64

mp prove LE8.get by
  mp_vcgen
  case post =>
    unfold LE8.get.Post decodeLE
    rw [toList_eight, ← toNat_wordBE _ (by simp)]
    rfl
  all_goals simp_all [Scalar.toNat]

public mp def inline BE8.of (v : UInt64) ensures result.bytes.toList = encodeBE 8 v : BE8 :=
  ⟨#v[(v >>> 56 &&& 255).toUInt8, (v >>> 48 &&& 255).toUInt8, (v >>> 40 &&& 255).toUInt8,
      (v >>> 32 &&& 255).toUInt8, (v >>> 24 &&& 255).toUInt8, (v >>> 16 &&& 255).toUInt8,
      (v >>> 8 &&& 255).toUInt8, (v &&& 255).toUInt8]⟩

mp prove BE8.of by
  mp_vcgen
  case post =>
    simp only [BE8.of.Post, encodeBE_eight]
    rfl
  all_goals simp_all [Scalar.toNat, and_255_lt]

public mp def inline LE8.of (v : UInt64) ensures result.bytes.toList = encodeLE 8 v : LE8 :=
  ⟨#v[(v &&& 255).toUInt8, (v >>> 8 &&& 255).toUInt8, (v >>> 16 &&& 255).toUInt8,
      (v >>> 24 &&& 255).toUInt8, (v >>> 32 &&& 255).toUInt8, (v >>> 40 &&& 255).toUInt8,
      (v >>> 48 &&& 255).toUInt8, (v >>> 56 &&& 255).toUInt8]⟩

mp prove LE8.of by
  mp_vcgen
  case post =>
    simp only [LE8.of.Post, encodeLE, encodeBE_eight]
    rfl
  all_goals simp_all [Scalar.toNat, and_255_lt]

end Millipede.Lib

mp unit
