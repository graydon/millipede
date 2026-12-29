module
public import Millipede.Lib.Crypto.MlKemNtt
public import Millipede.Lib.Crypto.Sha3

/-!
# Pure FIPS 203 ML-KEM-768 specifications and proof helpers

Defines the pure functional specifications of FIPS 203 ML-KEM-768 compression, byte encoding and
decoding, rejection and CBD sampling, K-PKE (`kPkeKeyGenSpec`, `kPkeEncryptSpec`,
`kPkeDecryptSpec`), and ML-KEM-768 (`mlKemKeyGenInternalSpec`, `mlKemEncapsInternalSpec`,
`mlKemDecapsInternalSpec`). Also proves the compression round-trip (`compress_decompress_id`),
encapsulation-key modulus equivalence (`checkEkModulusSpec_iff_encode_decode`), and
Fujisaki-Okamoto implicit rejection (`mlKemDecapsInternalSpec_reject`), together with pure
arithmetic and vector-step lemmas used by the refinement proofs in `Millipede.Lib.Crypto.MlKem`.
-/

namespace Millipede.Lib.Crypto.MlKem

open Millipede

/-! ## FIPS 203 ML-KEM-768 sizes and offsets -/

/-- Byte length of ML-KEM-768 seeds, messages, hashes, and shared secrets. -/
public abbrev seedBytes : Nat := 32

/-- Byte length of a 4-bit compressed 256-coefficient polynomial (`ByteEncode_4`). -/
public abbrev poly4Bytes : Nat := 128

/-- Byte length of a 10-bit compressed 256-coefficient polynomial (`ByteEncode_10`). -/
public abbrev poly10Bytes : Nat := 320

/-- Byte length of a 12-bit encoded 256-coefficient polynomial (`ByteEncode_12`). -/
public abbrev poly12Bytes : Nat := 384

/-- Byte offset of the `c2` component inside a serialized ML-KEM-768 ciphertext (`3 * poly10Bytes`). -/
public abbrev ctVOff : Nat := 960

/-- Byte length of a FIPS 203 ML-KEM-768 ciphertext (`ctVOff + poly4Bytes`). -/
public abbrev ctBytes : Nat := 1088

/-- Byte length of a FIPS 203 K-PKE.768 decryption key (`3 * poly12Bytes`). -/
public abbrev dkPkeBytes : Nat := 1152

/-- Byte length of a FIPS 203 ML-KEM-768 encapsulation key (`dkPkeBytes + seedBytes`). -/
public abbrev ekBytes : Nat := 1184

/-- Byte offset of `H(ek)` inside a serialized ML-KEM-768 decapsulation key (`dkPkeBytes + ekBytes`). -/
public abbrev dkHOff : Nat := 2336

/-- Byte offset of the implicit-rejection seed `z` inside a decapsulation key (`dkHOff + seedBytes`). -/
public abbrev dkZOff : Nat := 2368

/-- Byte length of a FIPS 203 ML-KEM-768 decapsulation key (`dkZOff + seedBytes`). -/
public abbrev dkBytes : Nat := 2400

/-- Final SHAKE128 multi-rate padding byte (`0x80`) XORed at the last byte of the rate block. -/
public abbrev shakePadFinalByte : UInt8 := 0x80

/-! ## Generic list and vector helpers -/

public theorem and_ff_lt (w : UInt64) : (w &&& 0xFF).toNat < 256 := by
  rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem list_take_set_succ {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (hi : i < n)
    (x : α) :
    (v.set i x).toList.take (i + 1) = v.toList.take i ++ [x] := by
  have hlen : ((v.set i x).toList.take (i + 1)).length = (v.toList.take i ++ [x]).length := by
    simp only [List.length_take, Vector.length_toList, List.length_append, List.length_singleton]
    omega
  refine List.ext_getElem hlen ?_
  intro k hk1 _
  simp only [List.getElem_take, Vector.getElem_toList, Vector.getElem_set, List.getElem_append,
    List.length_take, Vector.length_toList, List.getElem_singleton]
  split <;> split <;> simp_all <;> omega

public theorem list_take_ge_eq {α : Type} (xs ys : List α) (n m : Nat)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n)
    (h : xs.take n = ys.take n) : xs.take m = ys.take m := by
  rw [List.take_of_length_le hx, List.take_of_length_le hy] at h
  rw [h]

public theorem slice_copy_step {α : Type} {n : Nat} (dst : Vector α n) (src : List α)
    (i : Nat) (hi : i < n) (his : i < src.length) (x : α) (hx : x = src[i])
    (hinv : dst.toList.take i = src.take i) :
    (dst.set i x).toList.take (i + 1) = src.take (i + 1) := by
  rw [list_take_set_succ dst i hi x, hinv, hx, List.take_succ_eq_append_getElem his]

public theorem slice_copy_exit {α : Type} {n : Nat} (dst : Vector α n) (src : List α)
    (hlen : src.length = n) (h2048 : n ≤ 2048)
    (hinv : dst.toList.take 2048 = src.take 2048) :
    dst.toList = src := by
  rwa [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)] at hinv

public theorem concat_two_step {α : Type} {n : Nat} (dst : Vector α n) (n1 : Nat) (s1 s2 : List α)
    (hn1 : s1.length = n1) (j : Nat) (hj : n1 + j < n) (hjs : j < s2.length) (x : α)
    (hx : x = s2[j]) (hinv : dst.toList.take (n1 + j) = s1 ++ s2.take j) :
    (dst.set (n1 + j) x).toList.take (n1 + (j + 1)) = s1 ++ s2.take (j + 1) := by
  subst hn1
  rw [show s1.length + (j + 1) = (s1.length + j) + 1 from by omega]
  rw [list_take_set_succ dst (s1.length + j) hj x, hinv, hx,
    List.take_succ_eq_append_getElem hjs, List.append_assoc]

public theorem congrArg2 {α β γ : Type _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := ha ▸ hb ▸ rfl

private theorem foldl_finRange3_eq_range3 {α : Type _} (f : α → Nat → α) (init : α) :
    (List.finRange 3).foldl (fun a (i : Fin 3) => f a i.val) init =
    (List.range 3).foldl f init := by
  have h1 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  have h2 : List.range 3 = [0, 1, 2] := by decide
  rw [h1, h2]
  rfl

public theorem slice_write_chunk_step {α : Type _} {n : Nat}
    (dst_pre dst_post : Vector α n) (off len : Nat) (chunk acc : List α)
    (hchunk : chunk.length = len)
    (hoff : off + len ≤ n)
    (hpre : dst_pre.toList.take off = acc)
    (hacc : acc.length = off)
    (hset : if len = n then dst_post.toList = chunk
      else dst_post.toList = List.take off dst_pre.toList ++ chunk ++ List.drop (off + len) dst_pre.toList) :
    dst_post.toList.take (off + len) = acc ++ chunk := by
  by_cases hlen : len = n
  · subst hlen
    have hoff0 : off = 0 := by omega
    subst hoff0
    simp only [↓reduceIte] at hset
    have hacc0 : acc = [] := List.eq_nil_of_length_eq_zero hacc
    subst hacc0
    rw [hset, Nat.zero_add, List.take_of_length_le (Nat.le_of_eq hchunk)]
    simp
  · rw [ite_eq_right (fun h => absurd h hlen)] at hset
    rw [hset, List.take_append_of_le_length (by simp [Vector.length_toList, hchunk]; omega),
      List.take_of_length_le (by simp [Vector.length_toList, hchunk]; omega), hpre]

public theorem xor_select_u8 (kp kb neq : UInt8) (h : neq = 0 ∨ neq = 1) :
    kp ^^^ ((kp ^^^ kb) &&& (0 -% neq)) = if neq == 0 then kp else kb := by
  rcases h with rfl | rfl
  · refine UInt8.eq_of_toBitVec_eq ?_
    simp
  · refine UInt8.eq_of_toBitVec_eq ?_
    have hff : ((0 : UInt8) -% 1).toBitVec = BitVec.allOnes 8 := rfl
    simp [UInt8.toBitVec_xor, ← BitVec.xor_assoc]

public theorem flatten_map_len {α : Type _} (n L : Nat) (f : Nat → List α)
    (hf : ∀ j, (f j).length = L) :
    ((List.range n).map f).flatten.length = L * n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.map_append, List.flatten_append, ih, hf, Nat.mul_succ]

public theorem list_drop_take_set_succ {α : Type _} {n : Nat} (v : Vector α n)
    (off i : Nat) (hi : off + i < n) (x : α) :
    ((v.set (off + i) x).toList.drop off).take (i + 1) = (v.toList.drop off).take i ++ [x] := by
  refine List.ext_getElem (by simp; omega) ?_
  intro k hk1 _
  simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, Vector.getElem_set,
    List.getElem_append, List.length_take, List.length_drop, Vector.length_toList, List.getElem_singleton]
  split <;> split <;> simp_all <;> omega

public theorem list_take_set_ge {α : Type _} {n : Nat} (v : Vector α n)
    (off len : Nat) (hle : len ≤ off) (x : α) (h : off < n) :
    (v.set off x).toList.take len = v.toList.take len := by
  refine List.ext_getElem (by simp) ?_
  intro k hk1 _
  simp only [List.getElem_take, Vector.getElem_toList, Vector.getElem_set]
  rw [ite_eq_right (fun h => by simp at hk1; omega)]

public theorem getElem_rep3 {α : Type _} (x : α) (j : Nat) (hj : j < 3) :
    (#v[x, x, x] : Vector α 3)[j] = x := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl

public theorem polyCoeffs_eq_of_forall (f : Vector UInt64 256) (spec : Vector Nat 256)
    (h : ∀ k (hk : k < 256), f[k].toNat = spec[k]) :
    polyCoeffs f = spec := by
  apply Vector.ext
  intro i hi
  simp only [polyCoeffs, Vector.getElem_map]
  exact h i hi

public theorem list_eq_of_forall_getElem? {α : Type _} (l spec : List α) (n : Nat)
    (hl : l.length = n) (hs : spec.length = n)
    (h : ∀ k (_hk : k < n), l[k]? = spec[k]?) : l = spec := by
  apply List.ext_getElem (by rw [hl, hs])
  intro k hk1 _
  have h1 : l[k]? = some l[k] := List.getElem?_eq_getElem hk1
  have h2 : spec[k]? = some (spec[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hk := h k (by omega)
  rw [h1, h2] at hk
  exact Option.some.inj hk

/-! ## Pure FIPS 203 functional specifications -/

/-- Pure FIPS 203 `Compress_d` specification. -/
@[expose] public def compressSpec (d x : Nat) : Nat :=
  ((x * 2 ^ d + 1664) / q) % 2 ^ d

/-- Pure FIPS 203 `Decompress_d` specification. -/
@[expose] public def decompressSpec (d y : Nat) : Nat :=
  (y * q + 2 ^ (d - 1)) / 2 ^ d

/-- Compressed values fit in `d` bits. -/
public theorem compressSpec_lt (d x : Nat) : compressSpec d x < 2 ^ d :=
  Nat.mod_lt _ (Nat.two_pow_pos d)

/-- Decompressed values for `d ≤ 12` are reduced modulo `q`. -/
public theorem decompressSpec_lt {d y : Nat} (hd12 : d ≤ 12) (hy : y < 2 ^ d) :
    decompressSpec d y < q := by
  unfold decompressSpec q
  have h1 : y * 3329 + 3329 ≤ 2 ^ d * 3329 := by
    have hm := Nat.mul_le_mul_right 3329 hy
    rw [Nat.succ_mul] at hm
    exact hm
  have h2 : 2 ^ (d - 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2048 : 2 ^ 11 = 2048 := rfl
  have hlt : y * 3329 + 2 ^ (d - 1) < 3329 * 2 ^ d := by
    rw [Nat.mul_comm]
    omega
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr hlt

@[expose] public def zeroPolySpec : Vector Nat 256 := Vector.replicate 256 0

@[expose] public def polyAddSpec (a b : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun i => (a[i] + b[i]) % q

@[expose] public def polySubSpec (a b : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun i => (a[i] + q - b[i]) % q

@[expose] public def byteEncode12Pair (t0 t1 : Nat) (rem : Nat) : UInt8 :=
  match rem with
  | 0 => UInt8.ofNat (t0 % 256)
  | 1 => UInt8.ofNat ((t0 / 256) % 16 + (t1 % 16) * 16)
  | _ => UInt8.ofNat ((t1 / 16) % 256)

private theorem byteEncode12Pair_inv (t0 t1 : Nat) (ht0 : t0 < q) (ht1 : t1 < q) :
    let b0 := (byteEncode12Pair t0 t1 0).toNat
    let b1 := (byteEncode12Pair t0 t1 1).toNat
    let b2 := (byteEncode12Pair t0 t1 2).toNat
    b0 + (b1 % 16) * 256 = t0 ∧ b1 / 16 + b2 * 16 = t1 := by
  unfold q at ht0 ht1
  simp only [byteEncode12Pair, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl]
  omega

@[expose] public def byteEncode12Spec (f : Vector Nat 256) : List UInt8 :=
  List.ofFn (n := poly12Bytes) fun k =>
    have hk : k.val < 384 := k.isLt
    let i := k.val / 3
    byteEncode12Pair f[2 * i] f[2 * i + 1] (k.val % 3)

@[expose] public def byteDecode12RawAt (bs : List UInt8) (k : Nat) : Nat :=
  let i := k / 2
  let b0 := (bs[3 * i]?.getD 0).toNat
  let b1 := (bs[3 * i + 1]?.getD 0).toNat
  let b2 := (bs[3 * i + 2]?.getD 0).toNat
  if k % 2 == 0 then b0 + (b1 % 16) * 256
  else b1 / 16 + b2 * 16

@[expose] public def byteDecode12Spec (bs : List UInt8) : Vector Nat 256 :=
  Vector.ofFn fun k => byteDecode12RawAt bs k.val % q

@[expose] public def checkEkModulusSpec (ek : List UInt8) : Bool :=
  (List.range 3).all fun i =>
    (List.range 256).all fun j =>
      decide (byteDecode12RawAt ((ek.drop (poly12Bytes * i)).take poly12Bytes) j < q)

public theorem byteDecode12Spec_get (bs : List UInt8) (k : Nat) (_hk : k < 256) :
    (byteDecode12Spec bs)[k] = byteDecode12RawAt bs k % q := by
  simp only [byteDecode12Spec, Vector.getElem_ofFn]

public theorem byteEncode12Spec_len (f : Vector Nat 256) : (byteEncode12Spec f).length = poly12Bytes := by
  simp only [byteEncode12Spec, List.length_ofFn]

public theorem byteEncode12Spec_getElem (f : Vector Nat 256) (k : Nat) (hk : k < poly12Bytes) :
    (byteEncode12Spec f)[k]'(by rw [byteEncode12Spec_len]; exact hk) =
      byteEncode12Pair (f[2 * (k / 3)]'(by unfold poly12Bytes at hk; omega))
        (f[2 * (k / 3) + 1]'(by unfold poly12Bytes at hk; omega)) (k % 3) := by
  simp only [byteEncode12Spec, List.getElem_ofFn]

private theorem byteEncode12_byteDecode12_mp (bs : List UInt8) (hbs : bs.length = poly12Bytes)
    (heq : byteEncode12Spec (byteDecode12Spec bs) = bs) :
    ∀ (j : Nat) (_hj : j < 256), byteDecode12RawAt bs j < q := by
  unfold poly12Bytes at hbs
  intro j hj
  have h0_eq : (byteDecode12Spec bs)[2 * (j / 2)] = byteDecode12RawAt bs (2 * (j / 2)) % q :=
    byteDecode12Spec_get bs (2 * (j / 2)) (by omega)
  have h1_eq : (byteDecode12Spec bs)[2 * (j / 2) + 1] = byteDecode12RawAt bs (2 * (j / 2) + 1) % q :=
    byteDecode12Spec_get bs (2 * (j / 2) + 1) (by omega)
  generalize byteDecode12Spec bs = f at heq h0_eq h1_eq
  have hget3 : ∀ r (_hr : r < 3),
      byteEncode12Pair (byteDecode12RawAt bs (2 * (j / 2)) % q)
        (byteDecode12RawAt bs (2 * (j / 2) + 1) % q) r =
        bs[3 * (j / 2) + r]'(by omega) := by
    intro r hr
    have h := congrArg (fun l => l[3 * (j / 2) + r]?) heq
    have h384 : 3 * (j / 2) + r < poly12Bytes := by
      unfold poly12Bytes
      omega
    have hlen : 3 * (j / 2) + r < (byteEncode12Spec f).length := by
      rw [byteEncode12Spec_len]
      exact h384
    rw [List.getElem?_eq_getElem hlen, byteEncode12Spec_getElem f _ h384] at h
    rw [List.getElem?_eq_getElem (by omega)] at h
    injection h with h
    have hdiv : (3 * (j / 2) + r) / 3 = j / 2 := by omega
    have hmod : (3 * (j / 2) + r) % 3 = r := by omega
    simp only [hdiv, hmod, h0_eq, h1_eq] at h
    exact h
  have ht0 : byteDecode12RawAt bs (2 * (j / 2)) % q < q := Nat.mod_lt _ (by decide)
  have ht1 : byteDecode12RawAt bs (2 * (j / 2) + 1) % q < q := Nat.mod_lt _ (by decide)
  have hinv := byteEncode12Pair_inv _ _ ht0 ht1
  rw [hget3 0 (by omega), hget3 1 (by omega), hget3 2 (by omega)] at hinv
  simp only [Nat.add_zero] at hinv
  have hb0 : bs[3 * (j / 2)]? = some (bs[3 * (j / 2)]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hb1 : bs[3 * (j / 2) + 1]? = some (bs[3 * (j / 2) + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hb2 : bs[3 * (j / 2) + 2]? = some (bs[3 * (j / 2) + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
  dsimp only [byteDecode12RawAt]
  rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
  · simp only [hb0, hb1, Option.getD_some, hpar, beq_self_eq_true, ite_true]
    rw [hinv.1]
    exact ht0
  · simp only [hb1, hb2, Option.getD_some, hpar,
      show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ite_false]
    rw [hinv.2]
    exact ht1

private theorem byteEncode12_byteDecode12_mpr (bs : List UInt8) (hbs : bs.length = poly12Bytes)
    (hbound : ∀ (j : Nat) (_hj : j < 256), byteDecode12RawAt bs j < q) :
    byteEncode12Spec (byteDecode12Spec bs) = bs := by
  unfold poly12Bytes at hbs
  have hlist_get : ∀ i j (_hi : i < bs.length) (_hj : j < bs.length), i = j → bs[i] = bs[j] := by
    intro i j _ _ h
    subst h
    rfl
  apply List.ext_getElem
  · rw [byteEncode12Spec_len, hbs]
  · intro k hk1 hk2
    have hk384 : k < poly12Bytes := by
      unfold poly12Bytes
      omega
    have hb0 : bs[3 * (k / 3)]? = some (bs[3 * (k / 3)]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hb1 : bs[3 * (k / 3) + 1]? = some (bs[3 * (k / 3) + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hb2 : bs[3 * (k / 3) + 2]? = some (bs[3 * (k / 3) + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hlt0 : byteDecode12RawAt bs (2 * (k / 3)) < q := hbound (2 * (k / 3)) (by omega)
    have hlt1 : byteDecode12RawAt bs (2 * (k / 3) + 1) < q := hbound (2 * (k / 3) + 1) (by omega)
    have heven : ((2 * (k / 3) % 2) == 0) = true := by
      rw [Nat.mul_mod_right]
      rfl
    have hodd : ((2 * (k / 3) + 1) % 2 == 0) = false := by
      simp [Nat.add_mod]
    have hd0 : (byteDecode12Spec bs)[2 * (k / 3)] =
        (bs[3 * (k / 3)]'(by omega)).toNat + ((bs[3 * (k / 3) + 1]'(by omega)).toNat % 16) * 256 := by
      rw [byteDecode12Spec_get _ _ (by omega), Nat.mod_eq_of_lt hlt0]
      simp only [byteDecode12RawAt, hb0, hb1, Option.getD_some, show (2 * (k / 3)) / 2 = k / 3 by omega,
        heven, ite_true]
    have hd1 : (byteDecode12Spec bs)[2 * (k / 3) + 1] =
        (bs[3 * (k / 3) + 1]'(by omega)).toNat / 16 + (bs[3 * (k / 3) + 2]'(by omega)).toNat * 16 := by
      rw [byteDecode12Spec_get _ _ (by omega), Nat.mod_eq_of_lt hlt1]
      simp only [byteDecode12RawAt, hb1, hb2, Option.getD_some, show (2 * (k / 3) + 1) / 2 = k / 3 by omega,
        hodd, Bool.false_eq_true, ite_false]
    rw [byteEncode12Spec_getElem (byteDecode12Spec bs) k hk384, hd0, hd1]
    apply UInt8.toNat_inj.mp
    have hb0_lt := UInt8.toNat_lt (bs[3 * (k / 3)]'(by omega))
    have hb1_lt := UInt8.toNat_lt (bs[3 * (k / 3) + 1]'(by omega))
    have hb2_lt := UInt8.toNat_lt (bs[3 * (k / 3) + 2]'(by omega))
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hm | hm | hm
    · rw [hm, hlist_get k (3 * (k / 3)) hk2 (by omega) (by omega)]
      simp only [byteEncode12Pair, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl]
      omega
    · rw [hm, hlist_get k (3 * (k / 3) + 1) hk2 (by omega) (by omega)]
      simp only [byteEncode12Pair, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl]
      omega
    · rw [hm, hlist_get k (3 * (k / 3) + 2) hk2 (by omega) (by omega)]
      simp only [byteEncode12Pair, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl]
      omega

private theorem byteEncode12_byteDecode12_iff (bs : List UInt8) (hbs : bs.length = poly12Bytes) :
    byteEncode12Spec (byteDecode12Spec bs) = bs ↔
      ∀ (j : Nat) (_hj : j < 256), byteDecode12RawAt bs j < q :=
  ⟨byteEncode12_byteDecode12_mp bs hbs, byteEncode12_byteDecode12_mpr bs hbs⟩

/-- FIPS 203 §7.2 encapsulation key modulus check equivalence: `checkEkModulusSpec ek = true`
holds if and only if `ByteEncode_12(ByteDecode_12(ek_i)) = ek_i` for each of the 3 blocks. -/
public theorem checkEkModulusSpec_iff_encode_decode (ek : List UInt8) (hek : ek.length = ekBytes) :
    checkEkModulusSpec ek = true ↔
      ∀ (i : Nat), i < 3 →
        byteEncode12Spec (byteDecode12Spec ((ek.drop (poly12Bytes * i)).take poly12Bytes)) =
          (ek.drop (poly12Bytes * i)).take poly12Bytes := by
  simp only [checkEkModulusSpec, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i hi
    have hlen : ((ek.drop (poly12Bytes * i)).take poly12Bytes).length = poly12Bytes := by
      simp only [List.length_take, List.length_drop, hek]
      unfold ekBytes poly12Bytes
      omega
    exact (byteEncode12_byteDecode12_iff _ hlen).mpr (h i hi)
  · intro h i hi j hj
    have hlen : ((ek.drop (poly12Bytes * i)).take poly12Bytes).length = poly12Bytes := by
      simp only [List.length_take, List.length_drop, hek]
      unfold ekBytes poly12Bytes
      omega
    exact (byteEncode12_byteDecode12_iff _ hlen).mp (h i hi) j hj

@[expose] public def encodeCompress10Quad (c0 c1 c2 c3 : Nat) (rem : Nat) : UInt8 :=
  match rem with
  | 0 => UInt8.ofNat (c0 % 256)
  | 1 => UInt8.ofNat ((c0 / 256) + (c1 % 64) * 4)
  | 2 => UInt8.ofNat ((c1 / 64) + (c2 % 16) * 16)
  | 3 => UInt8.ofNat ((c2 / 16) + (c3 % 4) * 64)
  | _ => UInt8.ofNat (c3 / 4)

@[expose] public def encodeCompress10Spec (f : Vector Nat 256) : List UInt8 :=
  List.ofFn (n := poly10Bytes) fun k =>
    have hk : k.val < 320 := k.isLt
    let i := k.val / 5
    encodeCompress10Quad
      (compressSpec 10 f[4 * i])
      (compressSpec 10 f[4 * i + 1])
      (compressSpec 10 f[4 * i + 2])
      (compressSpec 10 f[4 * i + 3])
      (k.val % 5)

public theorem encodeCompress10Spec_len (f : Vector Nat 256) :
    (encodeCompress10Spec f).length = poly10Bytes := by
  simp only [encodeCompress10Spec, List.length_ofFn]

@[expose] public def decodeDecompress10Spec (bs : List UInt8) : Vector Nat 256 :=
  Vector.ofFn fun k =>
    let i := k.val / 4
    let b0 := (bs[5 * i]?.getD 0).toNat
    let b1 := (bs[5 * i + 1]?.getD 0).toNat
    let b2 := (bs[5 * i + 2]?.getD 0).toNat
    let b3 := (bs[5 * i + 3]?.getD 0).toNat
    let b4 := (bs[5 * i + 4]?.getD 0).toNat
    let y :=
      match k.val % 4 with
      | 0 => (b0 ||| (b1 <<< 8)) &&& 0x3FF
      | 1 => ((b1 >>> 2) ||| (b2 <<< 6)) &&& 0x3FF
      | 2 => ((b2 >>> 4) ||| (b3 <<< 4)) &&& 0x3FF
      | _ => ((b3 >>> 6) ||| (b4 <<< 2)) &&& 0x3FF
    decompressSpec 10 y

@[expose] public def encodeCompress4Spec (f : Vector Nat 256) : List UInt8 :=
  List.ofFn (n := poly4Bytes) fun i =>
    have hi : i.val < 128 := i.isLt
    let c0 := compressSpec 4 f[2 * i.val]
    let c1 := compressSpec 4 f[2 * i.val + 1]
    UInt8.ofNat (c0 + c1 * 16)

@[expose] public def decodeDecompress4Spec (bs : List UInt8) : Vector Nat 256 :=
  Vector.ofFn fun k =>
    let b := (bs[k.val / 2]?.getD 0).toNat
    let y := if k.val % 2 == 0 then b % 16 else b / 16
    decompressSpec 4 y

@[expose] public def encodeCompress1Spec (f : Vector Nat 256) : List UInt8 :=
  List.ofFn (n := seedBytes) fun i =>
    have hi : i.val < 32 := i.isLt
    UInt8.ofNat
      ((List.finRange 8).foldl (fun acc (j : Fin 8) =>
        acc ||| ((compressSpec 1 f[8 * i.val + j.val]) <<< j.val)) 0)

@[expose] public def decodeDecompress1Spec (bs : List UInt8) : Vector Nat 256 :=
  Vector.ofFn fun k =>
    let b := (bs[k.val / 8]?.getD 0).toNat
    let bit := (b >>> (k.val % 8)) &&& 1
    decompressSpec 1 bit

@[expose] public def sampleNTTPushSpec (a : Vector Nat 256) (p cand : Nat) : Vector Nat 256 × Nat :=
  if cand < q then
    if h : p < 256 then (a.set p cand, p + 1) else (a, p)
  else (a, p)

@[expose] public def sampleNTTBlockSpec (blk : List UInt8) (a : Vector Nat 256) (p : Nat) :
    Vector Nat 256 × Nat :=
  (List.range 56).foldl (fun (st : Vector Nat 256 × Nat) k =>
    let b0 := (blk[3 * k]?.getD 0).toNat
    let b1 := (blk[3 * k + 1]?.getD 0).toNat
    let b2 := (blk[3 * k + 2]?.getD 0).toNat
    let d1 := b0 ||| ((b1 &&& 0x0F) <<< 8)
    let d2 := (b1 >>> 4) ||| (b2 <<< 4)
    let st1 := sampleNTTPushSpec st.1 st.2 d1
    sampleNTTPushSpec st1.1 st1.2 d2) (a, p)

@[expose] public def sampleNTTSpec (rho : List UInt8) (j i : UInt8) : Vector Nat 256 :=
  let stream := Sha3.shake128Spec (rho ++ [j, i]) (16 * Sha3.shake128Rate)
  let res := (List.range 16).foldl (fun (st : Vector Nat 256 × Nat) b =>
    if st.2 < 256 then
      let blk := (stream.drop (Sha3.shake128Rate * b)).take Sha3.shake128Rate
      sampleNTTBlockSpec blk st.1 st.2
    else st) (zeroPolySpec, 0)
  res.1

@[expose] public def samplePolyCBD2Spec (sigma : List UInt8) (n : UInt8) : Vector Nat 256 :=
  let buf := Sha3.shake256Spec (sigma ++ [n]) poly4Bytes
  Vector.ofFn fun k =>
    let i := k.val / 4
    let j := k.val % 4
    let w := (buf[2 * i]?.getD 0).toNat ||| ((buf[2 * i + 1]?.getD 0).toNat <<< 8)
    let d := (w >>> (4 * j)) &&& 0x0F
    let x := (d &&& 1) + ((d >>> 1) &&& 1)
    let y := ((d >>> 2) &&& 1) + ((d >>> 3) &&& 1)
    (x + q - y) % q

@[expose] public def matRowNTTSpec (rho : List UInt8) (trans : Bool) (r : UInt8)
    (vec : Vector (Vector Nat 256) 3) : Vector Nat 256 :=
  (List.finRange 3).foldl (fun acc (c : Fin 3) =>
    let a := if trans then sampleNTTSpec rho r (UInt8.ofNat c.val) else sampleNTTSpec rho (UInt8.ofNat c.val) r
    let prod := mulNttsSpec a vec[c.val]
    polyAddSpec acc prod) zeroPolySpec

@[expose] public def matVecMulNTTSpec (rho : List UInt8) (trans : Bool)
    (vec : Vector (Vector Nat 256) 3) : Vector (Vector Nat 256) 3 :=
  Vector.ofFn fun r => matRowNTTSpec rho trans (UInt8.ofNat r.val) vec

@[expose] public def sampleVecCBD2Spec (sigma : List UInt8) (off : Nat) : Vector (Vector Nat 256) 3 :=
  Vector.ofFn fun i => nttSpec (samplePolyCBD2Spec sigma (UInt8.ofNat (off + i.val)))

@[expose] public def innerProdNTTSpec (a b : Vector (Vector Nat 256) 3) : Vector Nat 256 :=
  (List.finRange 3).foldl (fun acc (i : Fin 3) =>
    polyAddSpec acc (mulNttsSpec a[i.val] b[i.val])) zeroPolySpec

/-- Pure FIPS 203 Algorithm 13 (`K-PKE.KeyGen`). -/
@[expose] public def kPkeKeyGenSpec (d : List UInt8) : List UInt8 × List UInt8 :=
  let gOut := Sha3.sha3_512Spec (d ++ [3])
  let rho := gOut.take seedBytes
  let sigma := (gOut.drop seedBytes).take seedBytes
  let s := sampleVecCBD2Spec sigma 0
  let e := sampleVecCBD2Spec sigma 3
  let tHat := matVecMulNTTSpec rho false s
  let t := Vector.ofFn (n := 3) fun (i : Fin 3) => polyAddSpec tHat[i.val] e[i.val]
  let dkPke := ((List.finRange 3).map fun (i : Fin 3) => byteEncode12Spec s[i.val]).flatten
  let ekPke := ((List.finRange 3).map fun (i : Fin 3) => byteEncode12Spec t[i.val]).flatten ++ rho
  (ekPke, dkPke)

/-- Pure FIPS 203 Algorithm 14 (`K-PKE.Encrypt`). -/
@[expose] public def kPkeEncryptSpec (ekPke m r : List UInt8) : List UInt8 :=
  let t := Vector.ofFn fun (i : Fin 3) => byteDecode12Spec ((ekPke.drop (poly12Bytes * i.val)).take poly12Bytes)
  let rho := (ekPke.drop dkPkeBytes).take seedBytes
  let y := sampleVecCBD2Spec r 0
  let uHat := matVecMulNTTSpec rho true y
  let c1 := ((List.finRange 3).map fun (i : Fin 3) =>
    let ui := invNttSpec uHat[i.val]
    let e1i := samplePolyCBD2Spec r (UInt8.ofNat (3 + i.val))
    encodeCompress10Spec (polyAddSpec ui e1i)).flatten
  let accV := invNttSpec (innerProdNTTSpec t y)
  let e2 := samplePolyCBD2Spec r 6
  let mu := decodeDecompress1Spec m
  let c2 := encodeCompress4Spec (polyAddSpec (polyAddSpec accV e2) mu)
  c1 ++ c2

/-- Pure FIPS 203 Algorithm 15 (`K-PKE.Decrypt`). -/
@[expose] public def kPkeDecryptSpec (dkPke ct : List UInt8) : List UInt8 :=
  let acc := (List.finRange 3).foldl (fun acc (i : Fin 3) =>
    let u := nttSpec (decodeDecompress10Spec ((ct.drop (poly10Bytes * i.val)).take poly10Bytes))
    let s := byteDecode12Spec ((dkPke.drop (poly12Bytes * i.val)).take poly12Bytes)
    polyAddSpec acc (mulNttsSpec s u)) zeroPolySpec
  let v := decodeDecompress4Spec ((ct.drop ctVOff).take poly4Bytes)
  let w := polySubSpec v (invNttSpec acc)
  encodeCompress1Spec w

/-- Pure FIPS 203 Algorithm 16 (`ML-KEM.KeyGen_internal`). -/
@[expose] public def mlKemKeyGenInternalSpec (d z : List UInt8) : List UInt8 × List UInt8 :=
  let (ek, dkPke) := kPkeKeyGenSpec d
  let h := Sha3.sha3_256Spec ek
  (ek, dkPke ++ ek ++ h ++ z)

/-- Pure FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal`). -/
@[expose] public def mlKemEncapsInternalSpec (ek m : List UInt8) : Option (List UInt8 × List UInt8) :=
  if checkEkModulusSpec ek then
    let h := Sha3.sha3_256Spec ek
    let kr := Sha3.sha3_512Spec (m ++ h)
    let k := kr.take seedBytes
    let r := (kr.drop seedBytes).take seedBytes
    some (k, kPkeEncryptSpec ek m r)
  else
    none

/-- Decapsulation key hash and embedded encapsulation-key modulus validation predicate. -/
@[expose] public def mlKemDecapsValidSpec (dk : List UInt8) : Bool :=
  let ekPub := (dk.drop dkPkeBytes).take ekBytes
  let hCalc := Sha3.sha3_256Spec ekPub
  let hStored := (dk.drop dkHOff).take seedBytes
  decide (hCalc = hStored) && checkEkModulusSpec ekPub

/-- Pure FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal`) with FO implicit rejection. -/
@[expose] public def mlKemDecapsInternalSpec (dk ct : List UInt8) : Option (List UInt8) :=
  if mlKemDecapsValidSpec dk then
    let dkPke := dk.take dkPkeBytes
    let ekPub := (dk.drop dkPkeBytes).take ekBytes
    let hStored := (dk.drop dkHOff).take seedBytes
    let z := (dk.drop dkZOff).take seedBytes
    let mPrime := kPkeDecryptSpec dkPke ct
    let kr := Sha3.sha3_512Spec (mPrime ++ hStored)
    let kPrime := kr.take seedBytes
    let rPrime := (kr.drop seedBytes).take seedBytes
    let ctPrime := kPkeEncryptSpec ekPub mPrime rPrime
    let kBar := Sha3.shake256Spec (z ++ ct) seedBytes
    some (if ctPrime == ct then kPrime else kBar)
  else
    none

/-- FIPS 203 §7.3 FO implicit rejection: when `ct' ≠ ct`, `mlKemDecapsInternalSpec` returns `J(z || ct)`. -/
public theorem mlKemDecapsInternalSpec_reject (dk ct : List UInt8)
    (hvalid : mlKemDecapsValidSpec dk = true)
    (hneq : kPkeEncryptSpec ((dk.drop dkPkeBytes).take ekBytes)
        (kPkeDecryptSpec (dk.take dkPkeBytes) ct)
        (((Sha3.sha3_512Spec (kPkeDecryptSpec (dk.take dkPkeBytes) ct ++ (dk.drop dkHOff).take seedBytes)).drop seedBytes).take seedBytes) ≠ ct) :
    mlKemDecapsInternalSpec dk ct = some (Sha3.shake256Spec ((dk.drop dkZOff).take seedBytes ++ ct) seedBytes) := by
  simp only [mlKemDecapsInternalSpec, hvalid, ↓reduceIte]
  rw [ite_eq_right (by simpa [beq_iff_eq] using hneq)]

/-- FIPS 203 §7.2: `mlKemEncapsInternalSpec` succeeds if and only if `checkEkModulusSpec ek = true`. -/
public theorem mlKemEncapsInternalSpec_isSome_iff (ek m : List UInt8) :
    (mlKemEncapsInternalSpec ek m).isSome = true ↔ checkEkModulusSpec ek = true := by
  unfold mlKemEncapsInternalSpec
  cases h : checkEkModulusSpec ek <;> simp

/-! ## Arithmetic, bit-packing, and vector-step lemmas -/

private theorem pow_two_eq (d : Nat) (hd : 1 ≤ d) : 2 ^ d = 2 * 2 ^ (d - 1) := by
  cases d with
  | zero => contradiction
  | succ k => rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm]

/-- Round-trip identity `Compress_d (Decompress_d y) = y` for `1 ≤ d ≤ 10`. -/
public theorem compress_decompress_id {d y : Nat} (hd1 : 1 ≤ d) (hd10 : d ≤ 10) (hy : y < 2 ^ d) :
    compressSpec d (decompressSpec d y) = y := by
  unfold compressSpec decompressSpec q
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := pow_two_eq d hd1
  have hle512 : 2 ^ (d - 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
  have h512 : 2 ^ 9 = 512 := rfl
  let x := (y * 3329 + 2 ^ (d - 1)) / 2 ^ d
  have hx_mul : x * 2 ^ d ≤ y * 3329 + 2 ^ (d - 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hx_lt : y * 3329 + 2 ^ (d - 1) < (x + 1) * 2 ^ d := by
    rw [Nat.mul_comm (x + 1)]; exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos d)
  rw [Nat.add_mul, Nat.one_mul] at hx_lt
  have hlo : y * 3329 ≤ x * 2 ^ d + 1664 := by omega
  have hhi : x * 2 ^ d + 1664 < (y + 1) * 3329 := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hdiv : (x * 2 ^ d + 1664) / 3329 = y := by
    rw [Nat.div_eq_iff (by decide)]
    exact ⟨hlo, by omega⟩
  change (x * 2 ^ d + 1664) / 3329 % 2 ^ d = y
  rw [hdiv, Nat.mod_eq_of_lt hy]

private theorem compress_barrett_exact (n : Nat) (hn : n ≤ 13785388) :
    (n * 5160670) / 2 ^ 34 = n / q := by
  have hmul : 5160670 * q = 2 ^ 34 + 1246 := by decide
  have hr : n % q < q := Nat.mod_lt n (by unfold q; decide)
  have hq : n / q ≤ 4140 := by unfold q at *; omega
  let q' := n / q
  let r' := n % q
  have hn_eq : n = q * q' + r' := (Nat.div_add_mod n q).symm
  have hprod : n * 5160670 = 2 ^ 34 * q' + (1246 * q' + 5160670 * r') := by
    calc n * 5160670
        = (q * q' + r') * 5160670 := congrArg (· * 5160670) hn_eq
      _ = q' * (5160670 * q) + 5160670 * r' := by
          rw [Nat.add_mul, Nat.mul_comm q q', Nat.mul_assoc, Nat.mul_comm q 5160670, Nat.mul_comm r' 5160670]
      _ = q' * (2 ^ 34 + 1246) + 5160670 * r' := by rw [hmul]
      _ = 2 ^ 34 * q' + (1246 * q' + 5160670 * r') := by
          rw [Nat.mul_add, Nat.mul_comm q' (2 ^ 34), Nat.mul_comm q' 1246, Nat.add_assoc]
  have hr' : r' < 3329 := hr
  have hq' : q' ≤ 4140 := hq
  have hrem : 1246 * q' + 5160670 * r' < 2 ^ 34 := by omega
  rw [hprod, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem, Nat.add_zero]

public theorem toNat_compressD (d x : UInt64) (hd : d.toNat ≤ 12) (hx : x.toNat < q) :
    (((((x <<< d) + 1664) * 5160670) >>> 34) &&& ((1 <<< d) - 1)).toNat < 2 ^ d.toNat ∧
    (((((x <<< d) + 1664) * 5160670) >>> 34) &&& ((1 <<< d) - 1)).toNat = compressSpec d.toNat x.toNat := by
  unfold q at hx
  have h2d_le : 2 ^ d.toNat ≤ 4096 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd) (by decide)
  have h2d_pos : 0 < 2 ^ d.toNat := Nat.two_pow_pos d.toNat
  have hd_lt64 : d.toNat % 64 = d.toNat := Nat.mod_eq_of_lt (by omega)
  have hmul_le : x.toNat * 2 ^ d.toNat ≤ 3328 * 4096 := Nat.mul_le_mul (by omega) h2d_le
  have hsh : (x <<< d).toNat = x.toNat * 2 ^ d.toNat := by
    rw [UInt64.toNat_shiftLeft, hd_lt64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h1664 : (1664 : UInt64).toNat = 1664 := rfl
  have hnum : (((x <<< d) + 1664) : UInt64).toNat = x.toNat * 2 ^ d.toNat + 1664 := by
    rw [UInt64.toNat_add, hsh, h1664]; exact Nat.mod_eq_of_lt (by omega)
  have h516 : (5160670 : UInt64).toNat = 5160670 := rfl
  have hprod_le : (x.toNat * 2 ^ d.toNat + 1664) * 5160670 ≤ (3328 * 4096 + 1664) * 5160670 :=
    Nat.mul_le_mul_right _ (by omega)
  have hprod_lt : (x.toNat * 2 ^ d.toNat + 1664) * 5160670 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hprod_le (by decide)
  have hprod : ((((x <<< d) + 1664) * 5160670) : UInt64).toNat = (x.toNat * 2 ^ d.toNat + 1664) * 5160670 := by
    rw [UInt64.toNat_mul, hnum, h516]; exact Nat.mod_eq_of_lt hprod_lt
  have h34 : (34 : UInt64).toNat % 64 = 34 := rfl
  have hle_n : x.toNat * 2 ^ d.toNat + 1664 ≤ 13785388 :=
    Nat.le_trans (Nat.add_le_add_right hmul_le 1664) (by decide)
  have hq : (((((x <<< d) + 1664) * 5160670) >>> 34) : UInt64).toNat = (x.toNat * 2 ^ d.toNat + 1664) / q := by
    rw [UInt64.toNat_shiftRight, hprod, h34, Nat.shiftRight_eq_div_pow]
    exact compress_barrett_exact (x.toNat * 2 ^ d.toNat + 1664) hle_n
  have h1sh : ((1 : UInt64) <<< d).toNat = 2 ^ d.toNat := by
    rw [UInt64.toNat_shiftLeft, hd_lt64, Nat.shiftLeft_eq, show (1 : UInt64).toNat = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hmask : (((1 : UInt64) <<< d) - 1 : UInt64).toNat = 2 ^ d.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1sh, show (1 : UInt64).toNat = 1 from rfl]; exact h2d_pos)),
      h1sh, show (1 : UInt64).toNat = 1 from rfl]
  have hand : (((((x <<< d) + 1664) * 5160670) >>> 34 &&& ((1 <<< d) - 1) : UInt64).toNat) =
      (((x.toNat * 2 ^ d.toNat + 1664) / q) &&& (2 ^ d.toNat - 1)) := by
    rw [UInt64.toNat_and, hq, hmask]
  rw [hand, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨Nat.mod_lt _ h2d_pos, rfl⟩

public theorem toNat_decompressD (d y : UInt64) (hd1 : 1 ≤ d.toNat) (hd12 : d.toNat ≤ 12)
    (hy : y.toNat < 2 ^ d.toNat) :
    ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d).toNat < q ∧
    ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d).toNat = decompressSpec d.toNat y.toNat := by
  have h2d_le : 2 ^ d.toNat ≤ 4096 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd12) (by decide)
  have hdm1_le : d.toNat - 1 ≤ 11 := by omega
  have h2dm1_le : 2 ^ (d.toNat - 1) ≤ 2048 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hdm1_le) (by decide)
  have hdm1 : (d - 1 : UInt64).toNat = d.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hd1)),
      show (1 : UInt64).toNat = 1 from rfl]
  have hdm1_mod : (d - 1 : UInt64).toNat % 64 = d.toNat - 1 := by
    rw [hdm1]; exact Nat.mod_eq_of_lt (by omega)
  have hsh : ((1 : UInt64) <<< (d - 1)).toNat = 2 ^ (d.toNat - 1) := by
    rw [UInt64.toNat_shiftLeft, hdm1_mod, Nat.shiftLeft_eq,
      show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hq : qU64.toNat = 3329 := rfl
  have hmul_le : y.toNat * 3329 ≤ 4095 * 3329 := Nat.mul_le_mul (by omega) (by decide)
  have hmul : (y * qU64 : UInt64).toNat = y.toNat * 3329 := by
    rw [UInt64.toNat_mul, hq]; exact Nat.mod_eq_of_lt (by omega)
  have hadd : ((y * qU64 + ((1 : UInt64) <<< (d - 1))) : UInt64).toNat = y.toNat * 3329 + 2 ^ (d.toNat - 1) := by
    rw [UInt64.toNat_add, hmul, hsh]; exact Nat.mod_eq_of_lt (by omega)
  have hres : ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d : UInt64).toNat = decompressSpec d.toNat y.toNat := by
    rw [UInt64.toNat_shiftRight, hadd, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    rfl
  rw [hres]
  exact ⟨decompressSpec_lt hd12 hy, rfl⟩

private theorem nat_or_shiftLeft_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · have h2 : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have hsub : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    have hmod : (a + b * 2 ^ k) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
      rw [h2, Nat.mul_left_comm b (2 ^ i), Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
        hsub, Nat.mul_left_comm b 2, Nat.add_mul_mod_self_left]
    simp [Nat.not_le_of_gt hi, hmod]
  · have hk : k ≤ i := Nat.le_of_not_lt hi
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk))
    simp only [Nat.testBit_eq_decide_div_mod_eq] at ha0
    have h2 : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [h2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    simp [hk, ha0, hdiv]

public theorem byteEncode12Spec_getElem? (f : Vector Nat 256) (k : Nat) (hk : k < poly12Bytes) :
    (byteEncode12Spec f)[k]? =
      some (byteEncode12Pair (f[2 * (k / 3)]'(by unfold poly12Bytes at hk; omega))
        (f[2 * (k / 3) + 1]'(by unfold poly12Bytes at hk; omega)) (k % 3)) := by
  simp only [byteEncode12Spec, List.getElem?_ofFn, hk, ↓reduceDIte]

public theorem byteEncode12_byte0 (t0 : UInt64) {t1 : Nat} :
    UInt8.ofNat (t0.toNat &&& 255) = byteEncode12Pair t0.toNat t1 0 := by
  simp only [byteEncode12Pair, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

public theorem byteEncode12_byte1 (t0 t1 : UInt64) :
    UInt8.ofNat ((((t0 >>> (8 : UInt64)) &&& (15 : UInt64)) ||| ((t1 &&& (15 : UInt64)) <<< (4 : UInt64))).toNat &&& 255) =
      byteEncode12Pair t0.toNat t1.toNat 1 := by
  have h1 : ((t0 >>> (8 : UInt64)) &&& (15 : UInt64)).toNat = (t0.toNat / 256) % 16 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (8 : UInt64).toNat % 64 = 8 from rfl,
      Nat.shiftRight_eq_div_pow, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (t1 &&& (15 : UInt64)).toNat = t1.toNat % 16 := by
    rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h3 : (((t1 &&& (15 : UInt64)) <<< (4 : UInt64)) : UInt64).toNat = (t1.toNat % 16) <<< 4 := by
    rw [UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, h2, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide))
  rw [UInt64.toNat_or, h1, h3, nat_or_shiftLeft_eq_add _ _ 4 (Nat.mod_lt _ (by decide))]
  have hlt : (t0.toNat / 256) % 16 + (t1.toNat % 16) * 16 < 256 := by omega
  simp only [byteEncode12Pair, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

public theorem byteEncode12_byte2 {t0 : Nat} (t1 : UInt64) :
    UInt8.ofNat ((t1 >>> (4 : UInt64)).toNat &&& 255) = byteEncode12Pair t0 t1.toNat 2 := by
  simp only [byteEncode12Pair, UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftRight_eq_div_pow, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

public theorem u64_t0_eq (b0 b1 : UInt8) :
    (b0.toUInt64 ||| ((b1.toUInt64 &&& 0x0F) <<< 8)).toNat = b0.toNat + (b1.toNat % 16) * 256 := by
  have hb0 := UInt8.toNat_lt b0
  have h1 : (b1.toUInt64 &&& 0x0F).toNat = b1.toNat % 16 := by
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (((b1.toUInt64 &&& 0x0F) <<< 8) : UInt64).toNat = (b1.toNat % 16) <<< 8 := by
    rw [UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, h1, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by decide)) (by decide))
  rw [UInt64.toNat_or, UInt8.toNat_toUInt64, h2, nat_or_shiftLeft_eq_add _ _ 8 (by omega)]

public theorem u64_t1_eq (b1 b2 : UInt8) :
    ((b1.toUInt64 >>> 4) ||| (b2.toUInt64 <<< 4)).toNat = b1.toNat / 16 + b2.toNat * 16 := by
  have hb1 := UInt8.toNat_lt b1
  have hb2 := UInt8.toNat_lt b2
  have h1 : (b1.toUInt64 >>> 4 : UInt64).toNat = b1.toNat / 16 := by
    rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl,
      Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]
  have h2 : (b2.toUInt64 <<< 4 : UInt64).toNat = b2.toNat <<< 4 := by
    rw [UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_or, h1, h2, nat_or_shiftLeft_eq_add _ _ 4 (by omega)]

public theorem byteDecode12RawAt_ek (ek : Vector UInt8 ekBytes) (polyIdx i : Nat)
    (hp : polyIdx < 3) (hi : i < 128) :
    byteDecode12RawAt ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes) (2 * i) =
      (ek[poly12Bytes * polyIdx + 3 * i]'(by unfold ekBytes poly12Bytes; omega)).toNat +
        ((ek[poly12Bytes * polyIdx + 3 * i + 1]'(by unfold ekBytes poly12Bytes; omega)).toNat % 16) * 256 ∧
    byteDecode12RawAt ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes) (2 * i + 1) =
      (ek[poly12Bytes * polyIdx + 3 * i + 1]'(by unfold ekBytes poly12Bytes; omega)).toNat / 16 +
        (ek[poly12Bytes * polyIdx + 3 * i + 2]'(by unfold ekBytes poly12Bytes; omega)).toNat * 16 := by
  have hek_lt : ∀ off, off < poly12Bytes → poly12Bytes * polyIdx + off < ekBytes := by
    intro off hoff
    unfold ekBytes poly12Bytes at *
    omega
  have hget : ∀ off (hoff : off < poly12Bytes),
      ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes)[off]? =
        some (ek[poly12Bytes * polyIdx + off]'(hek_lt off hoff)) := by
    intro off hoff
    have hlt_len : poly12Bytes * polyIdx + off < ek.toList.length := by
      rw [Vector.length_toList]
      exact hek_lt off hoff
    rw [List.getElem?_take_of_lt hoff, List.getElem?_drop, List.getElem?_eq_getElem hlt_len]
    rfl
  have heven : ((2 * i % 2) == 0) = true := by
    rw [Nat.mul_mod_right]
    rfl
  have hodd : ((2 * i + 1) % 2 == 0) = false := by
    simp [Nat.add_mod]
  have h3i0 : 3 * i < poly12Bytes := by
    unfold poly12Bytes
    omega
  have h3i1 : 3 * i + 1 < poly12Bytes := by
    unfold poly12Bytes
    omega
  have h3i2 : 3 * i + 2 < poly12Bytes := by
    unfold poly12Bytes
    omega
  simp only [byteDecode12RawAt, show (2 * i) / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
    heven, hodd, ite_true, Bool.false_eq_true, ite_false]
  rw [hget (3 * i) h3i0, hget (3 * i + 1) h3i1, hget (3 * i + 2) h3i2]
  simp only [Option.getD_some]
  exact ⟨rfl, rfl⟩

private theorem encodeCompress10_byte123 (a b k : Nat) (hk : k = 4 ∨ k = 6 ∨ k = 8)
    (ha : a < 1024) (hb : b < 1024) :
    UInt8.ofNat (a / 2 ^ k + (b % 2 ^ (k - 2)) * 2 ^ (10 - k)) =
      UInt8.ofNat (((UInt64.ofNat a >>> UInt64.ofNat k) |||
        (UInt64.ofNat b <<< UInt64.ofNat (10 - k))).toNat) := by
  have hk_bounds : 4 ≤ k ∧ k ≤ 8 := by rcases hk with rfl | rfl | rfl <;> omega
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UInt64.toNat_or, UInt64.toNat_shiftRight,
    UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 10 - k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k < 64 by omega),
      Nat.mod_eq_of_lt (show 10 - k < 64 by omega)]
  have hpow10 : 2 ^ k * 2 ^ (10 - k) = 2 ^ 10 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow8 : 2 ^ (k - 2) * 2 ^ (10 - k) = 2 ^ 8 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpow_lt : 2 ^ (10 - k) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul_lt : b * 2 ^ (10 - k) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow_lt) (by omega)
  have hlt1 : a / 2 ^ k < 2 ^ (10 - k) := by
    have ha' : a < 2 ^ k * 2 ^ (10 - k) := by
      rw [hpow10]
      exact ha
    exact Nat.div_lt_of_lt_mul ha'
  have h_rhs : a / 2 ^ k ||| b * 2 ^ (10 - k) = a / 2 ^ k + b * 2 ^ (10 - k) := by
    rw [← Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add _ _ _ hlt1, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hmul_lt, h_rhs]
  have hdiv := Nat.div_add_mod b (2 ^ (k - 2))
  have heq : a / 2 ^ k + b * 2 ^ (10 - k) =
      (a / 2 ^ k + (b % 2 ^ (k - 2)) * 2 ^ (10 - k)) + (b / 2 ^ (k - 2)) * 2 ^ 8 := by
    calc a / 2 ^ k + b * 2 ^ (10 - k)
        = a / 2 ^ k + (2 ^ (k - 2) * (b / 2 ^ (k - 2)) + b % 2 ^ (k - 2)) * 2 ^ (10 - k) := by rw [hdiv]
      _ = a / 2 ^ k + ((b % 2 ^ (k - 2)) * 2 ^ (10 - k) + (b / 2 ^ (k - 2)) * (2 ^ (k - 2) * 2 ^ (10 - k))) := by
          rw [Nat.add_mul, Nat.add_comm (2 ^ (k - 2) * (b / 2 ^ (k - 2)) * 2 ^ (10 - k)), Nat.mul_assoc, Nat.mul_left_comm]
      _ = (a / 2 ^ k + (b % 2 ^ (k - 2)) * 2 ^ (10 - k)) + (b / 2 ^ (k - 2)) * 2 ^ 8 := by
          rw [hpow8, Nat.add_assoc]
  rw [heq, Nat.add_mul_mod_self_right]

private theorem encodeCompress10_byte4 (c3 : Nat) (hc3 : c3 < 1024) :
    UInt8.ofNat (c3 / 4) = UInt8.ofNat ((UInt64.ofNat c3 >>> 2).toNat) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show c3 < 2 ^ 64 by omega)]

/-- One-step invariant preservation for `encodeCompress10` (5 byte writes per quad of coefficients). -/
-- readability-allow: binders (pre-existing public signature called by MlKem.encodeCompress10)
public theorem encodeCompress10_step_spec {n : Nat} (f : Vector UInt64 256) (out : Vector UInt8 n)
    (i : Nat) (hi : i < 64) (hn : n = poly10Bytes)
    (c0 c1 c2 c3 : UInt64) (b0 b1 b2 b3 b4 : UInt8)
    (hc0 : c0.toNat = compressSpec 10 f[4 * i].toNat)
    (hc1 : c1.toNat = compressSpec 10 f[4 * i + 1].toNat)
    (hc2 : c2.toNat = compressSpec 10 f[4 * i + 2].toNat)
    (hc3 : c3.toNat = compressSpec 10 f[4 * i + 3].toNat)
    (hb0 : b0.toNat = (c0 &&& 0xFF).toNat)
    (hb1 : b1.toNat = (((c0 >>> 8) ||| (c1 <<< 2)) &&& 0xFF).toNat)
    (hb2 : b2.toNat = (((c1 >>> 6) ||| (c2 <<< 4)) &&& 0xFF).toNat)
    (hb3 : b3.toNat = (((c2 >>> 4) ||| (c3 <<< 6)) &&& 0xFF).toNat)
    (hb4 : b4.toNat = ((c3 >>> 2) &&& 0xFF).toNat)
    (hinv : ∀ k (_hk : k < 5 * i), out.toList[k]? = (encodeCompress10Spec (polyCoeffs f))[k]?) :
    let out' := ((((out.set (5 * i) b0 (Nat.lt_of_lt_of_eq (by omega : 5 * i < 320) hn.symm)).set (5 * i + 1) b1 (Nat.lt_of_lt_of_eq (by omega : 5 * i + 1 < 320) hn.symm)).set (5 * i + 2) b2 (Nat.lt_of_lt_of_eq (by omega : 5 * i + 2 < 320) hn.symm)).set (5 * i + 3) b3 (Nat.lt_of_lt_of_eq (by omega : 5 * i + 3 < 320) hn.symm)).set (5 * i + 4) b4 (Nat.lt_of_lt_of_eq (by omega : 5 * i + 4 < 320) hn.symm)
    out'.toList.length = poly10Bytes ∧
      ∀ k (_hk : k < 5 * (i + 1)), out'.toList[k]? = (encodeCompress10Spec (polyCoeffs f))[k]? := by
  subst hn
  have hce : ∀ {c : UInt64} {x : Nat}, c.toNat = compressSpec 10 x →
      compressSpec 10 x < 1024 ∧ c = UInt64.ofNat (compressSpec 10 x) := by
    intro c x hc
    have hlt : compressSpec 10 x < 1024 := compressSpec_lt 10 x
    exact ⟨hlt, UInt64.toNat_inj.mp (by rw [hc, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])⟩
  obtain ⟨hlt0, hce0⟩ := hce hc0
  obtain ⟨hlt1, hce1⟩ := hce hc1
  obtain ⟨hlt2, hce2⟩ := hce hc2
  obtain ⟨hlt3, hce3⟩ := hce hc3
  have hmod8 : ∀ w : UInt64, (w &&& 0xFF).toNat = (UInt8.ofNat w.toNat).toNat := fun w => by
    rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_ofNat']
  refine ⟨by simp, fun k hk => ?_⟩
  by_cases hk_old : k < 5 * i
  · have hget : ∀ {v : Vector UInt8 320} {idx : Nat} {hidx : idx < 320} {b : UInt8},
        idx ≠ k → (v.set idx b hidx).toList[k]? = v.toList[k]? := fun hne => by
      simp [Vector.toList_set, hne]
    rw [hget (by omega), hget (by omega), hget (by omega), hget (by omega), hget (by omega)]
    exact hinv k hk_old
  · have hk320 : k < 320 := by omega
    have hk_len : ∀ {v : Vector UInt8 poly10Bytes}, k < v.toList.length := fun {v} => by
      rw [Vector.length_toList]
      exact hk320
    rw [List.getElem?_eq_getElem hk_len, Vector.getElem_toList,
      encodeCompress10Spec, List.getElem?_ofFn, dite_eq_left hk320]
    congr 1
    have hdiv : k / 5 = i := by omega
    simp only [hdiv, getElem_polyCoeffs]
    rcases (by omega : k = 5 * i ∨ k = 5 * i + 1 ∨ k = 5 * i + 2 ∨ k = 5 * i + 3 ∨ k = 5 * i + 4)
      with rfl | rfl | rfl | rfl | rfl
    · simp only [Vector.getElem_set, show 5 * i + 4 ≠ 5 * i by omega,
        show 5 * i + 3 ≠ 5 * i by omega, show 5 * i + 2 ≠ 5 * i by omega,
        show 5 * i + 1 ≠ 5 * i by omega, ↓reduceIte, show (5 * i) % 5 = 0 by omega,
        encodeCompress10Quad]
      apply UInt8.toNat_inj.mp
      rw [hb0, hmod8, hc0, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod]
    · simp only [Vector.getElem_set, show 5 * i + 4 ≠ 5 * i + 1 by omega,
        show 5 * i + 3 ≠ 5 * i + 1 by omega, show 5 * i + 2 ≠ 5 * i + 1 by omega,
        ↓reduceIte, show (5 * i + 1) % 5 = 1 by omega, encodeCompress10Quad]
      apply UInt8.toNat_inj.mp
      rw [hb1, hmod8, hce0, hce1]
      exact congrArg UInt8.toNat (encodeCompress10_byte123 _ _ 8 (Or.inr (Or.inr rfl)) hlt0 hlt1).symm
    · simp only [Vector.getElem_set, show 5 * i + 4 ≠ 5 * i + 2 by omega,
        show 5 * i + 3 ≠ 5 * i + 2 by omega, ↓reduceIte,
        show (5 * i + 2) % 5 = 2 by omega, encodeCompress10Quad]
      apply UInt8.toNat_inj.mp
      rw [hb2, hmod8, hce1, hce2]
      exact congrArg UInt8.toNat (encodeCompress10_byte123 _ _ 6 (Or.inr (Or.inl rfl)) hlt1 hlt2).symm
    · simp only [Vector.getElem_set, show 5 * i + 4 ≠ 5 * i + 3 by omega, ↓reduceIte,
        show (5 * i + 3) % 5 = 3 by omega, encodeCompress10Quad]
      apply UInt8.toNat_inj.mp
      rw [hb3, hmod8, hce2, hce3]
      exact congrArg UInt8.toNat (encodeCompress10_byte123 _ _ 4 (Or.inl rfl) hlt2 hlt3).symm
    · simp only [Vector.getElem_set, ↓reduceIte,
        show (5 * i + 4) % 5 = 4 by omega, encodeCompress10Quad]
      apply UInt8.toNat_inj.mp
      rw [hb4, hmod8, hce3]
      exact congrArg UInt8.toNat (encodeCompress10_byte4 _ hlt3).symm

private theorem u64_decode10_nat (x y : UInt8) (s1 s2 : Nat) (hs1 : s1 ≤ 6) (hs2 : s2 = 8 - s1) :
    (((x.toUInt64 >>> UInt64.ofNat s1) ||| (y.toUInt64 <<< UInt64.ofNat s2)) &&& 0x3FF).toNat =
      ((x.toNat >>> s1) ||| (y.toNat <<< s2)) &&& 0x3FF := by
  have hy := y.toNat_lt
  have hs1' : (UInt64.ofNat s1).toNat % 64 = s1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show s1 < 2 ^ 64 by omega)]
    omega
  have hs2' : (UInt64.ofNat s2).toNat % 64 = s2 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show s2 < 2 ^ 64 by omega)]
    omega
  have hlt2 : y.toNat <<< s2 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ s2 ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (by omega)
  rw [UInt64.toNat_and, show (0x3FF : UInt64).toNat = 0x3FF from rfl,
      UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
      UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, hs1', hs2', Nat.mod_eq_of_lt hlt2]

public theorem and_0x3ff_lt (w : UInt64) : (w &&& 0x3FF).toNat < 2 ^ 10 := by
  rw [UInt64.toNat_and, show (0x3FF : UInt64).toNat = 2 ^ 10 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- One-step invariant preservation for `decodeDecompress10` (4 coefficient writes per 5-byte block). -/
-- readability-allow: binders (pre-existing public signature called by MlKem.decodeDecompress10)
public theorem decodeDecompress10_step_spec {n : Nat} (inp : Vector UInt8 n) (f : Vector UInt64 256)
    (i : Nat) (hi : i < 64) (hn : n = poly10Bytes)
    (r0 r1 r2 r3 : UInt64)
    (hpb : PolyBound f)
    (hinv : ∀ k < 4 * i, f[k]!.toNat = (decodeDecompress10Spec inp.toList)[k]!)
    (hr0_lt : r0.toNat < q) (hr1_lt : r1.toNat < q) (hr2_lt : r2.toNat < q) (hr3_lt : r3.toNat < q)
    (hr0 : r0.toNat = decompressSpec 10
      (((inp[5 * i]'(by unfold poly10Bytes at hn; omega)).toUInt64 ||| ((inp[5 * i + 1]'(by unfold poly10Bytes at hn; omega)).toUInt64 <<< 8)) &&& 0x3FF).toNat)
    (hr1 : r1.toNat = decompressSpec 10
      ((((inp[5 * i + 1]'(by unfold poly10Bytes at hn; omega)).toUInt64 >>> 2) ||| ((inp[5 * i + 2]'(by unfold poly10Bytes at hn; omega)).toUInt64 <<< 6)) &&& 0x3FF).toNat)
    (hr2 : r2.toNat = decompressSpec 10
      ((((inp[5 * i + 2]'(by unfold poly10Bytes at hn; omega)).toUInt64 >>> 4) ||| ((inp[5 * i + 3]'(by unfold poly10Bytes at hn; omega)).toUInt64 <<< 4)) &&& 0x3FF).toNat)
    (hr3 : r3.toNat = decompressSpec 10
      ((((inp[5 * i + 3]'(by unfold poly10Bytes at hn; omega)).toUInt64 >>> 6) ||| ((inp[5 * i + 4]'(by unfold poly10Bytes at hn; omega)).toUInt64 <<< 2)) &&& 0x3FF).toNat) :
    let f' := (((f.set (4 * i) r0 (by omega)).set (4 * i + 1) r1 (by omega)).set (4 * i + 2) r2 (by omega)).set (4 * i + 3) r3 (by omega)
    PolyBound f' ∧ ∀ k < 4 * (i + 1), f'[k]!.toNat = (decodeDecompress10Spec inp.toList)[k]! := by
  subst hn
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [Vector.getElem_set]
    split
    · exact hr3_lt
    · split
      · exact hr2_lt
      · split
        · exact hr1_lt
        · split
          · exact hr0_lt
          · exact hpb k hk
  · intro k hk
    have hk256 : k < 256 := by omega
    rw [getElem!_pos _ k hk256]
    by_cases hk_old : k < 4 * i
    · simp only [Vector.getElem_set, show 4 * i + 3 ≠ k by omega,
        show 4 * i + 2 ≠ k by omega, show 4 * i + 1 ≠ k by omega, show 4 * i ≠ k by omega, ↓reduceIte]
      have h := hinv k hk_old
      rwa [getElem!_pos f k hk256] at h
    · have h320 : poly10Bytes = 320 := rfl
      have hget : ∀ off (hoff : off < 5),
          inp.toList[5 * i + off]? = some (inp[5 * i + off]'(by omega)) := by
        intro off hoff
        have hlt_len : 5 * i + off < inp.toList.length := by
          rw [Vector.length_toList]
          omega
        rw [List.getElem?_eq_getElem hlt_len, Vector.getElem_toList]
      have hshr0 : ∀ w : UInt64, w >>> UInt64.ofNat 0 = w := fun w =>
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_shiftRight, show (UInt64.ofNat 0).toNat % 64 = 0 from rfl, Nat.shiftRight_zero])
      rw [getElem!_pos (decodeDecompress10Spec inp.toList) k hk256]
      rcases (by omega : k = 4 * i ∨ k = 4 * i + 1 ∨ k = 4 * i + 2 ∨ k = 4 * i + 3)
        with rfl | rfl | rfl | rfl
      · simp only [Vector.getElem_set, show 4 * i + 3 ≠ 4 * i by omega,
          show 4 * i + 2 ≠ 4 * i by omega, show 4 * i + 1 ≠ 4 * i by omega, ↓reduceIte]
        rw [hr0, decodeDecompress10Spec, Vector.getElem_ofFn]
        have h0 := u64_decode10_nat (inp[5 * i]'(by omega)) (inp[5 * i + 1]'(by omega)) 0 8 (by omega) rfl
        rw [Nat.shiftRight_zero, hshr0] at h0
        have hget0 : inp.toList[5 * i]? = some (inp[5 * i]'(by omega)) := by
          simpa only [Nat.add_zero] using hget 0 (by omega)
        simp only [show (4 * i) / 4 = i by omega, show (4 * i) % 4 = 0 by omega,
          hget0, hget 1 (by omega), Option.getD_some]
        exact congrArg (decompressSpec 10) h0
      · simp only [Vector.getElem_set, show 4 * i + 3 ≠ 4 * i + 1 by omega,
          show 4 * i + 2 ≠ 4 * i + 1 by omega, ↓reduceIte]
        rw [hr1, decodeDecompress10Spec, Vector.getElem_ofFn]
        have h1 := u64_decode10_nat (inp[5 * i + 1]'(by omega)) (inp[5 * i + 2]'(by omega)) 2 6 (by omega) rfl
        simp only [show (4 * i + 1) / 4 = i by omega, show (4 * i + 1) % 4 = 1 by omega,
          hget 1 (by omega), hget 2 (by omega), Option.getD_some]
        exact congrArg (decompressSpec 10) h1
      · simp only [Vector.getElem_set, show 4 * i + 3 ≠ 4 * i + 2 by omega, ↓reduceIte]
        rw [hr2, decodeDecompress10Spec, Vector.getElem_ofFn]
        have h2 := u64_decode10_nat (inp[5 * i + 2]'(by omega)) (inp[5 * i + 3]'(by omega)) 4 4 (by omega) rfl
        simp only [show (4 * i + 2) / 4 = i by omega, show (4 * i + 2) % 4 = 2 by omega,
          hget 2 (by omega), hget 3 (by omega), Option.getD_some]
        exact congrArg (decompressSpec 10) h2
      · simp only [Vector.getElem_set, ↓reduceIte]
        rw [hr3, decodeDecompress10Spec, Vector.getElem_ofFn]
        have h3 := u64_decode10_nat (inp[5 * i + 3]'(by omega)) (inp[5 * i + 4]'(by omega)) 6 2 (by omega) rfl
        simp only [show (4 * i + 3) / 4 = i by omega, show (4 * i + 3) % 4 = 3 by omega,
          hget 3 (by omega), hget 4 (by omega), Option.getD_some]
        exact congrArg (decompressSpec 10) h3

public theorem encodeCompress4_byte (c0 c1 : Nat) (hc0 : c0 < 16) (hc1 : c1 < 16) :
    UInt8.ofNat (c0 + c1 * 16) = UInt8.ofNat ((UInt64.ofNat c0 ||| (UInt64.ofNat c1 <<< 4)).toNat) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show c0 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c1 * 2 ^ 4 < 2 ^ 64 by omega),
    ← Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add _ _ 4 hc0]

public theorem u8_and_0x0f_eq (b : UInt8) : (b.toUInt64 &&& 0x0F).toNat = b.toNat % 16 := by
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64,
    show (0x0F : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

public theorem u8_shr4_eq (b : UInt8) : (b.toUInt64 >>> 4).toNat = b.toNat / 16 := by
  rw [UInt64.toNat_shiftRight, UInt8.toNat_toUInt64,
    show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow]

public theorem u8_and_0x0f_lt (b : UInt8) : (b.toUInt64 &&& 0x0F).toNat < 2 ^ 4 := by
  rw [UInt64.toNat_and, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

public theorem u8_shr4_lt (b : UInt8) : (b.toUInt64 >>> 4).toNat < 2 ^ 4 := by
  rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]
  have := b.toNat_lt; omega

public theorem u64_shr_and1_eq (b : UInt8) (j : Nat) (hj : j < 8) :
    ((b.toUInt64 >>> UInt64.ofNat j) &&& 1).toNat = (b.toNat / 2 ^ j) % 2 := by
  have hj' : (UInt64.ofNat j).toNat % 64 = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]; omega
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, hj',
    Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem and_1_lt (w : UInt64) : (w &&& 1).toNat < 2 ^ 1 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

public theorem encodeCompress1_step (acc : UInt8) (bit j : Nat)
    (hacc : acc.toNat < 2 ^ j) (hbit : bit < 2) (hj : j < 8) :
    (acc ||| UInt8.ofNat (((UInt64.ofNat bit <<< UInt64.ofNat j).toNat) % 256)).toNat =
      acc.toNat + bit * 2 ^ j ∧
    (acc ||| UInt8.ofNat (((UInt64.ofNat bit <<< UInt64.ofNat j).toNat) % 256)).toNat < 2 ^ (j + 1) := by
  have hj' : (UInt64.ofNat j).toNat % 64 = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]; omega
  have h2j : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (show j ≤ 7 by omega)
  have hmul : bit * 2 ^ j < 256 := by
    have : bit ≤ 1 := by omega
    calc bit * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ this
      _ = 2 ^ j := Nat.one_mul _
      _ < 256 := by omega
  have hval : UInt8.ofNat (((UInt64.ofNat bit <<< UInt64.ofNat j).toNat) % 256) = UInt8.ofNat (bit * 2 ^ j) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt64.toNat_shiftLeft, hj', UInt64.toNat_ofNat',
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show bit < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show bit * 2 ^ j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hmul]
    exact Nat.mod_eq_of_lt (show bit * 2 ^ j < 2 ^ 8 by omega)
  rw [hval, UInt8.toNat_or, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hmul]
  have hsum : acc.toNat + bit * 2 ^ j < 2 ^ (j + 1) := by
    rw [Nat.pow_succ]
    have : bit * 2 ^ j ≤ 2 ^ j := by
      have : bit ≤ 1 := by omega
      calc bit * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ this
        _ = 2 ^ j := Nat.one_mul _
    omega
  rw [← Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add _ _ _ hacc, Nat.shiftLeft_eq]
  exact ⟨rfl, hsum⟩

public theorem list_finRange8_or_eq (b : Nat → Nat) (hb : ∀ k < 8, b k < 2) :
    (List.finRange 8).foldl (fun acc (j : Fin 8) => acc ||| (b j.val <<< j.val)) 0 =
      (List.range 8).foldl (fun acc k => acc + b k * 2 ^ k) 0 := by
  have h : ∀ n, n ≤ 8 →
      (List.range n).foldl (fun acc k => acc ||| (b k <<< k)) 0 =
        (List.range n).foldl (fun acc k => acc + b k * 2 ^ k) 0 ∧
      (List.range n).foldl (fun acc k => acc + b k * 2 ^ k) 0 < 2 ^ n := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨ih_eq, ih_lt⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih_eq]
      have hk := hb k (by omega)
      rw [nat_or_shiftLeft_eq_add _ _ _ ih_lt]
      refine ⟨rfl, ?_⟩
      rw [Nat.pow_succ]
      have : b k * 2 ^ k ≤ 2 ^ k := by
        have : b k ≤ 1 := by omega
        calc b k * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ this
          _ = 2 ^ k := Nat.one_mul _
      omega
  exact (h 8 (Nat.le_refl 8)).1

public theorem u64_sampleNTT_d1 (b0 b1 : UInt8) :
    (b0.toUInt64 ||| ((b1.toUInt64 &&& 0x0F) <<< 8)).toNat =
      b0.toNat ||| ((b1.toNat &&& 0x0F) <<< 8) := by
  have hb1 : (b1.toNat &&& 0x0F) <<< 8 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, show (0x0F : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt b1.toNat (by decide : 0 < 2 ^ 4); omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and,
      show (0x0F : UInt64).toNat = 0x0F from rfl,
      show (8 : UInt64).toNat % 64 = 8 from rfl,
      UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt hb1]

public theorem u64_sampleNTT_d2 (b1 b2 : UInt8) :
    ((b1.toUInt64 >>> 4) ||| (b2.toUInt64 <<< 4)).toNat =
      (b1.toNat >>> 4) ||| (b2.toNat <<< 4) := by
  have hb2 : b2.toNat <<< 4 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]; have := b2.toNat_lt; omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
      show (4 : UInt64).toNat % 64 = 4 from rfl,
      UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt hb2]

private theorem bit_le1 (x : UInt64) : (x &&& (1 : UInt64)).toNat ≤ 1 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

public theorem cbd2_diff_lt (d : UInt64) :
    let x := (d &&& (1 : UInt64)) + ((d >>> 1) &&& (1 : UInt64))
    let y := ((d >>> 2) &&& (1 : UInt64)) + ((d >>> 3) &&& (1 : UInt64))
    ((x + qU64) - y).toNat < 2 * q := by
  intro x y
  have hx0 := bit_le1 d
  have hx1 := bit_le1 (d >>> 1)
  have hy0 := bit_le1 (d >>> 2)
  have hy1 := bit_le1 (d >>> 3)
  have hadd1 : ∀ a b : UInt64, a.toNat ≤ 1 → b.toNat ≤ 1 → (a + b).toNat = a.toNat + b.toNat := by
    intro a b ha hb
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hx : x.toNat ≤ 2 := by
    dsimp only [x]
    rw [hadd1 _ _ hx0 hx1]
    omega
  have hy : y.toNat ≤ 2 := by
    dsimp only [y]
    rw [hadd1 _ _ hy0 hy1]
    omega
  have hxq : (x + qU64).toNat = x.toNat + q := by
    unfold q
    rw [UInt64.toNat_add, show qU64.toNat = 3329 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hyle : y ≤ x + qU64 := UInt64.le_iff_toNat_le.mpr (by
    rw [hxq]
    unfold q
    omega)
  have hxqy : ((x + qU64) - y).toNat = x.toNat + q - y.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hyle, hxq]
  unfold q at *
  omega

public theorem cbd2_coeff_eq (b0 b1 : UInt8) (j : Nat) (hj : j < 4) :
    let w : UInt64 := b0.toUInt64 ||| (b1.toUInt64 <<< 8)
    let d := (w >>> (4 *% UInt64.ofNat j)) &&& 0x0F
    let x := (d &&& (1 : UInt64)) +% ((d >>> 1) &&& (1 : UInt64))
    let y := ((d >>> 2) &&& (1 : UInt64)) +% ((d >>> 3) &&& (1 : UInt64))
    let wn := b0.toNat ||| (b1.toNat <<< 8)
    let dn := (wn >>> (4 * j)) &&& 0x0F
    let xn := (dn &&& 1) + ((dn >>> 1) &&& 1)
    let yn := ((dn >>> 2) &&& 1) + ((dn >>> 3) &&& 1)
    ((x +% qU64) -% y).toNat % q = (xn + q - yn) % q := by
  intro w d x y wn dn xn yn
  have hb1_sh : b1.toNat <<< 8 < 2 ^ 64 := by
    have := b1.toNat_lt
    rw [Nat.shiftLeft_eq]
    omega
  have hw : w.toNat = wn := by
    dsimp only [w, wn]
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
      show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.mod_eq_of_lt hb1_sh]
  have hj4 : (4 *% UInt64.ofNat j).toNat % 64 = 4 * j := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat',
      show (4 : UInt64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hd : d.toNat = dn := by
    dsimp only [d, dn]
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hj4, hw]
    rfl
  have hadd1 : ∀ a b : UInt64, a.toNat ≤ 1 → b.toNat ≤ 1 → (a +% b).toNat = a.toNat + b.toNat := by
    intro a b ha hb
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hsh : ∀ k : UInt64, k.toNat < 64 → (d >>> k).toNat = dn >>> k.toNat := by
    intro k hk
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, hd]
  have hx : x.toNat = xn := by
    dsimp only [x, xn]
    rw [hadd1 _ _ (bit_le1 d) (bit_le1 (d >>> 1))]
    simp only [UInt64.toNat_and, hd, hsh 1 (by decide), show (1 : UInt64).toNat = 1 from rfl]
  have hy : y.toNat = yn := by
    dsimp only [y, yn]
    rw [hadd1 _ _ (bit_le1 (d >>> 2)) (bit_le1 (d >>> 3))]
    simp only [UInt64.toNat_and, hsh 2 (by decide), hsh 3 (by decide),
      show (2 : UInt64).toNat = 2 from rfl, show (3 : UInt64).toNat = 3 from rfl,
      show (1 : UInt64).toNat = 1 from rfl]
  have hx_le : xn ≤ 2 := by
    dsimp only [xn]
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
    omega
  have hy_le : yn ≤ 2 := by
    dsimp only [yn]
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
    omega
  have hxq : (x +% qU64).toNat = xn + 3329 := by
    rw [UInt64.toNat_add, hx, show qU64.toNat = 3329 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hyle : y ≤ x +% qU64 := UInt64.le_iff_toNat_le.mpr (by
    rw [hxq, hy]
    omega)
  have hxqy : ((x +% qU64) -% y).toNat = xn + 3329 - yn := by
    rw [UInt64.toNat_sub_of_le _ _ hyle, hxq, hy]
  rw [hxqy]

public theorem not_and_1_lt_256 {w : UInt64} (h : ¬(w &&& (1 : UInt64)).toNat < 256) : False := by
  have h1 : (w &&& (1 : UInt64)).toNat ≤ 1 := by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  omega

public theorem u64_nz_u8 (d : UInt8) :
    (((d.toUInt64 ||| (0 -% d.toUInt64)) >>> 63) &&& 1) = if d = 0 then 0 else 1 := by
  by_cases hd : d = 0
  · subst hd; decide
  · simp only [hd, ↓reduceIte]
    have hpos : 0 < d.toNat := Nat.pos_of_ne_zero (fun h => hd (UInt8.toNat_inj.mp h))
    have hlt : d.toNat < 256 := d.toNat_lt
    apply UInt64.toNat_inj.mp
    have hsub : (0 -% d.toUInt64).toNat = 2 ^ 64 - d.toNat := by
      rw [UInt64.toNat_sub 0 d.toUInt64, show (0 : UInt64).toNat = 0 from rfl,
          UInt8.toNat_toUInt64, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have h63 : ((d.toUInt64 ||| (0 -% d.toUInt64)) >>> 63).toNat = 1 := by
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 from rfl,
        Nat.shiftRight_eq_div_pow, UInt64.toNat_or, UInt8.toNat_toUInt64, hsub]
      have htb : (d.toNat ||| (2 ^ 64 - d.toNat)).testBit 63 = true := by
        rw [Nat.testBit_or]
        have h1 : (2 ^ 64 - d.toNat).testBit 63 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have : (2 ^ 64 - d.toNat) / 2 ^ 63 = 1 := by omega
          omega
        simp [h1]
      have hge : 2 ^ 63 ≤ d.toNat ||| (2 ^ 64 - d.toNat) := Nat.ge_two_pow_of_testBit htb
      have hlt64 : d.toNat ||| (2 ^ 64 - d.toNat) < 2 ^ 64 :=
        Nat.or_lt_two_pow (by omega) (by omega)
      omega
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, h63]; rfl

public theorem u8_or_eq_zero (x y : UInt8) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h0 : (x ||| y).toNat = 0 := by rw [h]; rfl
    rw [UInt8.toNat_or] at h0
    refine ⟨UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => ?_),
            UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => ?_)⟩
    · have := congrArg (fun n => n.testBit i) h0
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
      simpa using this.1
    · have := congrArg (fun n => n.testBit i) h0
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
      simpa using this.2
  · rintro ⟨rfl, rfl⟩; decide

public theorem u8_xor_eq_zero (x y : UInt8) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    have h0 : (x ^^^ y).toNat = 0 := by rw [h]; rfl
    rw [UInt8.toNat_xor] at h0
    exact UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => by
      have := congrArg (fun n => n.testBit i) h0
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      cases hx : x.toNat.testBit i <;> cases hy : y.toNat.testBit i <;> simp_all)
  · rintro rfl; simp

public theorem matRowNTTSpec_unfold (rho : List UInt8) (trans : Bool) (r : UInt8)
    (vec : Vector (Vector Nat 256) 3) :
    matRowNTTSpec rho trans r vec =
      polyAddSpec (polyAddSpec (polyAddSpec zeroPolySpec
        (mulNttsSpec (if trans then sampleNTTSpec rho r (UInt8.ofNat 0) else sampleNTTSpec rho (UInt8.ofNat 0) r) vec[0]!))
        (mulNttsSpec (if trans then sampleNTTSpec rho r (UInt8.ofNat 1) else sampleNTTSpec rho (UInt8.ofNat 1) r) vec[1]!))
        (mulNttsSpec (if trans then sampleNTTSpec rho r (UInt8.ofNat 2) else sampleNTTSpec rho (UInt8.ofNat 2) r) vec[2]!) := by
  dsimp only [matRowNTTSpec]
  have hfin : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfin]
  simp only [List.foldl_cons, List.foldl_nil, getElem!_pos vec 0 (by decide),
    getElem!_pos vec 1 (by decide), getElem!_pos vec 2 (by decide)]
  cases trans <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]

public theorem polyCoeffs_polyAdd {ℓ : Secrecy} {a b h : Poly ℓ}
    (ha : ∀ i (hi : i < 256), h[i].toNat = (a[i].toNat + b[i].toNat) % q) :
    polyCoeffs h = polyAddSpec (polyCoeffs a) (polyCoeffs b) :=
  Vector.ext fun i hi => by
    simp only [getElem_polyCoeffs _ i hi, polyAddSpec, Vector.getElem_ofFn]
    change h[i].toNat = ((polyCoeffs a)[i] + (polyCoeffs b)[i]) % q
    rw [getElem_polyCoeffs a i hi, getElem_polyCoeffs b i hi]
    exact ha i hi

public theorem polyCoeffs_polySub {ℓ : Secrecy} {a b h : Poly ℓ}
    (hh : ∀ i (hi : i < 256), h[i].toNat = (a[i].toNat + q - b[i].toNat) % q) :
    polyCoeffs h = polySubSpec (polyCoeffs a) (polyCoeffs b) :=
  Vector.ext fun i hi => by
    simp only [getElem_polyCoeffs _ i hi, polySubSpec, Vector.getElem_ofFn]
    change h[i].toNat = ((polyCoeffs a)[i] + q - (polyCoeffs b)[i]) % q
    rw [getElem_polyCoeffs a i hi, getElem_polyCoeffs b i hi]
    exact hh i hi

public theorem innerProdNTTSpec_unfold (a b : Vector (Vector Nat 256) 3) :
    innerProdNTTSpec a b =
      polyAddSpec (polyAddSpec (polyAddSpec zeroPolySpec (mulNttsSpec a[0] b[0]))
        (mulNttsSpec a[1] b[1])) (mulNttsSpec a[2] b[2]) := rfl

/-! ## Streaming SHAKE128 helpers for `sampleNTT` -/

private theorem len_stateBytes (st : List UInt64) (n : Nat) : (Sha3.stateBytes st n).length = n := by
  simp [Sha3.stateBytes]

private theorem len_squeezeStream (rate n : Nat) (st : List UInt64) :
    (Sha3.squeezeStream rate n st).length = n * rate := by
  induction n generalizing st with
  | zero => simp [Sha3.squeezeStream]
  | succ k ih => simp [Sha3.squeezeStream, len_stateBytes, ih, Nat.succ_mul, Nat.add_comm]

private theorem repeat_apply_comm {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f n (f x) = f (Nat.repeat f n x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_apply_comm f n x)

private theorem squeezeStream_drop_take (rate : Nat) :
    ∀ (n m : Nat) (st : List UInt64), m < n →
      ((Sha3.squeezeStream rate n st).drop (rate * m)).take rate =
        Sha3.stateBytes (Nat.repeat Sha3.keccakF1600Spec m st) rate
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, 0, st, _ => by
    simp only [Nat.mul_zero, List.drop_zero, Sha3.squeezeStream, Nat.repeat]
    rw [List.take_append_of_le_length (by rw [len_stateBytes]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [len_stateBytes]; exact Nat.le_refl _)]
  | n + 1, m + 1, st, hm => by
    simp only [Sha3.squeezeStream, Nat.mul_succ, Nat.add_comm (rate * m) rate]
    rw [List.drop_append, len_stateBytes, Nat.add_sub_cancel_left,
      List.drop_of_length_le (by rw [len_stateBytes]; omega), List.nil_append]
    rw [squeezeStream_drop_take rate n m (Sha3.keccakF1600Spec st) (Nat.lt_of_succ_lt_succ hm)]
    rw [repeat_apply_comm, Nat.repeat]

/-- Block `m < 16` of the 2688-byte SHAKE128 stream equals `stateBytes` after `m` extra permutations. -/
public theorem shake128Spec_block_eq (msg : List UInt8) (m : Nat) (hm : m < 16) :
    ((Sha3.shake128Spec msg (16 * Sha3.shake128Rate)).drop (Sha3.shake128Rate * m)).take Sha3.shake128Rate =
      Sha3.stateBytes (Nat.repeat Sha3.keccakF1600Spec m
        (Sha3.absorbSpec Sha3.shake128Rate Sha3.shakeDomain msg)) Sha3.shake128Rate := by
  unfold Sha3.shake128Spec Sha3.spongeSpec Sha3.squeezeBytes Sha3.shake128Rate Sha3.shakeDomain
  have h16 : (16 * 168 + 168 - 1) / 168 = 16 := rfl
  rw [h16]
  have hlen : (Sha3.squeezeStream 168 16 (Sha3.absorbSpec 168 0x1f msg)).length = 16 * 168 := by
    rw [len_squeezeStream]
  rw [List.take_of_length_le (Nat.le_of_eq hlen)]
  exact squeezeStream_drop_take 168 16 m _ hm

/-- Extract 8 bytes from `rho` in little-endian order at offset `8 * w`. -/
@[expose] public def le64OfRho (rho : Vector UInt8 seedBytes) (w : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc b =>
    acc ||| ((rho.toList.getD (8 * w + b) 0).toUInt64 <<< UInt64.ofNat (8 * b))) 0

private theorem le64OfRho_eq_le64OfBytes (rho : Vector UInt8 seedBytes) (w : Nat) :
    le64OfRho rho w = Sha3.le64OfBytes rho.toList (8 * w) := by
  have hsh0 : ∀ x : UInt64, x <<< 0 = x := by
    intro x
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft]
    simp
  unfold le64OfRho Sha3.le64OfBytes
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl_cons, List.foldl_nil,
    UInt64.zero_or, show UInt64.ofNat (8 * 0) = 0 from rfl, hsh0]
  rfl

/-- Pre-permutation 25-lane SHAKE128 state for `SampleNTT(rho, j, i)`. -/
@[expose] public def sampleNTTInitLanes (rho : Vector UInt8 seedBytes) (j i : UInt8) : List UInt64 :=
  (List.range 25).map fun k =>
    if k < 4 then le64OfRho rho k
    else if k = 4 then j.toUInt64 ||| (i.toUInt64 <<< 8) ||| (Sha3.shakeDomain.toUInt64 <<< 16)
    else if k = 20 then shakePadFinalByte.toUInt64 <<< 56
    else 0

private theorem padTail_sampleNTT_getD (rho : Vector UInt8 seedBytes) (j i : UInt8) (idx : Nat) :
    (Sha3.padTail (rho.toList ++ [j, i]) Sha3.shake128Rate Sha3.shakeDomain).getD idx 0 =
      if idx < seedBytes then rho.toList.getD idx 0
      else if idx = seedBytes then j
      else if idx = seedBytes + 1 then i
      else if idx = seedBytes + 2 then Sha3.shakeDomain
      else if idx = Sha3.shake128Rate - 1 then shakePadFinalByte
      else 0 := by
  dsimp only [seedBytes, Sha3.shake128Rate, Sha3.shakeDomain, shakePadFinalByte]
  have hlen : (rho.toList ++ [j, i]).length = 34 := by simp
  unfold Sha3.padTail Sha3.padFinalBit
  rw [hlen]
  dsimp only
  have h167_base : (((rho.toList ++ [j, i]) ++ List.replicate (168 - 34) (0 : UInt8)).set 34 0x1f).getD 167 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
    simp [hlen]
  rw [show (168 : Nat) - 1 = 167 from rfl, h167_base, show (0 : UInt8) ^^^ 0x80 = 0x80 from rfl]
  rw [List.getD_eq_getElem?_getD]
  by_cases h167 : idx = 167
  · subst h167
    simp
  · rw [List.getElem?_set_ne (by omega)]
    by_cases h34 : idx = 34
    · subst h34
      simp
    · rw [List.getElem?_set_ne (by omega)]
      by_cases h32 : idx < 32
      · have hlt_rho : idx < rho.toList.length := by
          rw [Vector.length_toList]
          exact h32
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left hlt_rho]
        simp [h32, List.getD_eq_getElem?_getD]
      · by_cases he32 : idx = 32
        · subst he32
          rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by simp)]
          simp
        · by_cases he33 : idx = 33
          · subst he33
            rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by simp)]
            simp
          · rw [ite_eq_right h32, ite_eq_right he32, ite_eq_right he33, ite_eq_right h34, ite_eq_right h167]
            rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
            split <;> rfl

/-- Absorbing `rho ++ [j, i]` into SHAKE128 equals permuting `sampleNTTInitLanes rho j i`. -/
public theorem absorbSpec_sampleNTT (rho : Vector UInt8 seedBytes) (j i : UInt8) :
    Sha3.absorbSpec Sha3.shake128Rate Sha3.shakeDomain (rho.toList ++ [j, i]) =
      Sha3.keccakF1600Spec (sampleNTTInitLanes rho j i) := by
  have hseed : seedBytes = 32 := rfl
  have hrate : Sha3.shake128Rate = 168 := rfl
  have hlen : (rho.toList ++ [j, i]).length = 34 := by simp
  unfold Sha3.absorbSpec
  rw [hlen, show (34 : Nat) / Sha3.shake128Rate = 0 from rfl]
  dsimp only
  rw [Sha3.absorbFullSpec.eq_def, Nat.zero_mul, List.drop_zero]
  dsimp only
  congr 1
  unfold Sha3.xorBlockSpec Sha3.stateWords sampleNTTInitLanes
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  have hlane0 : Sha3.lane (List.replicate 25 0) k = 0 := by
    unfold Sha3.lane
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hk]
  rw [hlane0, UInt64.zero_xor, show Sha3.shake128Rate / 8 = 21 from rfl, Nat.zero_add]
  by_cases hk21 : k < 21
  · rw [ite_eq_left hk21]
    by_cases hk4 : k < 4
    · rw [ite_eq_left hk4, le64OfRho_eq_le64OfBytes, Sha3.le64OfBytes, Sha3.le64OfBytes]
      dsimp only
      have hg : ∀ b, b < 8 →
          (Sha3.padTail (rho.toList ++ [j, i]) Sha3.shake128Rate Sha3.shakeDomain).getD (k * 8 + b) 0 =
          rho.toList.getD (8 * k + b) 0 := fun b hb => by
        rw [padTail_sampleNTT_getD, ite_eq_left (by omega), Nat.mul_comm]
      simp only [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
        hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]
    · rw [ite_eq_right hk4]
      by_cases he4 : k = 4
      · subst he4
        rw [ite_eq_left rfl, Sha3.le64OfBytes]
        dsimp only
        simp only [padTail_sampleNTT_getD, seedBytes, Sha3.shake128Rate, Sha3.shakeDomain, shakePadFinalByte]
        simp
      · rw [ite_eq_right he4]
        by_cases he20 : k = 20
        · subst he20
          rw [ite_eq_left rfl, Sha3.le64OfBytes]
          dsimp only
          simp only [padTail_sampleNTT_getD, seedBytes, Sha3.shake128Rate, Sha3.shakeDomain, shakePadFinalByte]
          simp
        · rw [ite_eq_right he20, Sha3.le64OfBytes]
          dsimp only
          have hg : ∀ b, b < 8 →
              (Sha3.padTail (rho.toList ++ [j, i]) Sha3.shake128Rate Sha3.shakeDomain).getD (k * 8 + b) 0 = 0 :=
            fun b hb => by
              rw [padTail_sampleNTT_getD, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
            hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]
          rfl
  · rw [ite_eq_right hk21, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Helper for `toByteMask` extraction of byte `b` from lane `w` matching `Sha3.stateByte`. -/
public theorem stateByte_eq_mask (st : Vector UInt64 25) (w b : Nat) (hw : w < 21) (hb : b < 8)
    (out : UInt8) (hout : out.toNat = ((st[w]'(by omega) >>> UInt64.ofNat (8 * b)) &&& 0xFF).toNat) :
    out = Sha3.stateByte st.toList (8 * w + b) := by
  apply UInt8.toNat_inj.mp
  unfold Sha3.stateByte Sha3.lane
  rw [show (8 * w + b) / 8 = w by omega, show (8 * w + b) % 8 = b by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
    Option.getD_some, Vector.getElem_toList, Nat.mul_comm b 8]
  rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (and_ff_lt _), hout]

/-! ## K-PKE 3-polynomial encode/flatten exit lemmas -/

/-- Flattening a 3-element map over `List.range 3` equals flattening over `List.finRange 3`. -/
private theorem flatten_range3_eq_finRange3 {α : Type _} (f : Nat → List α) :
    ((List.range 3).map f).flatten = ((List.finRange 3).map fun (i : Fin 3) => f i.val).flatten := by
  rw [show List.range 3 = [0, 1, 2] by decide, show List.finRange 3 = [0, 1, 2] by decide]
  rfl

/-- Pure exit lemma for `kpkeKeyGen`, assembling `(ekPke, dkPke) = kPkeKeyGenSpec d`. -/
-- readability-allow: binders (pre-existing public signature called by MlKem.kpkeKeyGen)
public theorem kpkeKeyGen_exit
    (d rho sigma : Vector UInt8 seedBytes) (gOut : Vector UInt8 64)
    (s e t0 t : Vector (Poly Secrecy.secret) 3)
    (ek0 ek : Vector UInt8 ekBytes) (dk : Vector UInt8 dkPkeBytes)
    (hg : gOut.toList = Sha3.sha3_512Spec (d.toList ++ [3]))
    (hrho : rho.toList.take seedBytes = gOut.toList.take seedBytes)
    (hsigma : sigma.toList.take seedBytes = (gOut.toList.drop seedBytes).take seedBytes)
    (hs : (Vector.ofFn fun i => polyCoeffs s[i]) = sampleVecCBD2Spec sigma.toList 0)
    (he : (Vector.ofFn fun i => polyCoeffs e[i]) = sampleVecCBD2Spec sigma.toList 3)
    (ht0 : (Vector.ofFn fun i => polyCoeffs t0[i]) =
      matVecMulNTTSpec rho.toList false (Vector.ofFn fun i => polyCoeffs s[i]))
    (ht : ∀ r (hr : r < 3), polyCoeffs t[r] =
      if r < 3 then polyAddSpec (polyCoeffs t0[r]) (polyCoeffs e[r]) else polyCoeffs t0[r])
    (hdk : dk.toList.take (poly12Bytes * 3) =
      ((List.range 3).map fun j => byteEncode12Spec (polyCoeffs s[j]!)).flatten)
    (hek0 : ek0.toList.take (poly12Bytes * 3) =
      ((List.range 3).map fun j => byteEncode12Spec (polyCoeffs t[j]!)).flatten)
    (hek_lo : ek.toList.take dkPkeBytes = ek0.toList.take dkPkeBytes)
    (hek_hi : (ek.toList.drop dkPkeBytes).take seedBytes = rho.toList.take seedBytes) :
    (ek.toList, dk.toList) = kPkeKeyGenSpec d.toList := by
  have hrho_le : rho.toList.length ≤ seedBytes := by
    rw [Vector.length_toList]
    exact Nat.le_refl _
  have hsigma_le : sigma.toList.length ≤ seedBytes := by
    rw [Vector.length_toList]
    exact Nat.le_refl _
  have hrho_eq : rho.toList = (Sha3.sha3_512Spec (d.toList ++ [3])).take seedBytes := by
    rw [← List.take_of_length_le hrho_le, hrho, hg]
  have hsigma_eq : sigma.toList = ((Sha3.sha3_512Spec (d.toList ++ [3])).drop seedBytes).take seedBytes := by
    rw [← List.take_of_length_le hsigma_le, hsigma, hg]
  have hs_at : ∀ i : Fin 3, polyCoeffs s[i.val]! = (sampleVecCBD2Spec sigma.toList 0)[i.val] := by
    intro i
    rw [getElem!_pos _ i.val i.isLt, ← hs, Vector.getElem_ofFn]
    rfl
  have ht_at : ∀ i : Fin 3, polyCoeffs t[i.val]! =
      polyAddSpec (matVecMulNTTSpec rho.toList false (sampleVecCBD2Spec sigma.toList 0))[i.val]
        (sampleVecCBD2Spec sigma.toList 3)[i.val] := by
    intro i
    rw [getElem!_pos _ i.val i.isLt, ht i.val i.isLt, ite_eq_left i.isLt, ← hs, ← he, ← ht0,
      Vector.getElem_ofFn, Vector.getElem_ofFn]
    rfl
  unfold kPkeKeyGenSpec
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · have hek_drop_le : (ek.toList.drop dkPkeBytes).length ≤ seedBytes := by
      rw [List.length_drop, Vector.length_toList]
      decide
    have hek_drop : ek.toList.drop dkPkeBytes = (ek.toList.drop dkPkeBytes).take seedBytes :=
      (List.take_of_length_le hek_drop_le).symm
    have hrho_take : rho.toList.take seedBytes = rho.toList := List.take_of_length_le hrho_le
    have hek0' : ek0.toList.take dkPkeBytes =
        ((List.range 3).map fun j => byteEncode12Spec (polyCoeffs t[j]!)).flatten := hek0
    rw [← List.take_append_drop dkPkeBytes ek.toList, hek_lo, hek_drop, hek_hi, hrho_take,
      hek0', flatten_range3_eq_finRange3, ← hrho_eq, ← hsigma_eq]
    exact congrArg (· ++ rho.toList) (congrArg List.flatten
      (List.map_congr_left fun i _ => by simp only [Vector.getElem_ofFn, ht_at i]))
  · have hdk_le : dk.toList.length ≤ poly12Bytes * 3 := by
      rw [Vector.length_toList]
      decide
    have hdk_take : dk.toList = dk.toList.take (poly12Bytes * 3) := (List.take_of_length_le hdk_le).symm
    rw [hdk_take, hdk, flatten_range3_eq_finRange3, ← hsigma_eq]
    exact congrArg List.flatten (List.map_congr_left fun i _ => by rw [hs_at i])

/-- Pure exit lemma for `kpkeEncrypt`, assembling `ct = kPkeEncryptSpec ekPke m r`. -/
-- readability-allow: binders (pre-existing public signature called by MlKem.kpkeEncrypt)
public theorem kpkeEncrypt_exit
    (ekPke : Vector UInt8 ekBytes) (m r rho : Vector UInt8 seedBytes)
    (t y u : Vector (Poly Secrecy.secret) 3) (ct0 ct : Vector UInt8 ctBytes) (c2 : List UInt8)
    (ht : ∀ j (hj : j < 3), j < 3 →
      polyCoeffs t[j] = byteDecode12Spec ((ekPke.toList.drop (poly12Bytes * j)).take poly12Bytes))
    (hrho : rho.toList.take seedBytes = (ekPke.toList.drop dkPkeBytes).take seedBytes)
    (hy : (Vector.ofFn fun i => polyCoeffs y[i]) = sampleVecCBD2Spec r.toList 0)
    (hu : (Vector.ofFn fun i => polyCoeffs u[i]) =
      matVecMulNTTSpec rho.toList true (Vector.ofFn fun i => polyCoeffs y[i]))
    (hc1 : ct0.toList.take (poly10Bytes * 3) =
      ((List.range 3).map fun j => encodeCompress10Spec
        (polyAddSpec (invNttSpec (polyCoeffs u[j]!))
          (samplePolyCBD2Spec r.toList (UInt8.ofNat (3 + j))))).flatten)
    (hct : ct.toList = ct0.toList.take ctVOff ++ c2 ++ ct0.toList.drop (ctVOff + (ctBytes - ctVOff)))
    (hc2 : c2 = encodeCompress4Spec (polyAddSpec (polyAddSpec
      (invNttSpec (innerProdNTTSpec (Vector.ofFn fun i => polyCoeffs t[i])
        (Vector.ofFn fun i => polyCoeffs y[i])))
      (samplePolyCBD2Spec r.toList 6)) (decodeDecompress1Spec m.toList))) :
    ct.toList = kPkeEncryptSpec ekPke.toList m.toList r.toList := by
  have hrho_le : rho.toList.length ≤ seedBytes := by
    rw [Vector.length_toList]
    exact Nat.le_refl _
  have hrho_eq : rho.toList = (ekPke.toList.drop dkPkeBytes).take seedBytes := by
    rw [← List.take_of_length_le hrho_le, hrho]
  have ht_eq : (Vector.ofFn fun i => polyCoeffs t[i]) =
      Vector.ofFn fun (i : Fin 3) => byteDecode12Spec ((ekPke.toList.drop (poly12Bytes * i.val)).take poly12Bytes) :=
    Vector.ext fun j hj => by simpa [Vector.getElem_ofFn] using ht j hj hj
  have hct_le : ct0.toList.length ≤ ctVOff + (ctBytes - ctVOff) := by
    rw [Vector.length_toList]
    decide
  unfold kPkeEncryptSpec
  dsimp only
  rw [hct, List.drop_of_length_le hct_le, List.append_nil, hc2, ht_eq, hy]
  refine congrArg2 (· ++ ·) ?_ rfl
  rw [show ctVOff = poly10Bytes * 3 from rfl, hc1, flatten_range3_eq_finRange3, ← hrho_eq]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  rw [getElem!_pos _ i.val i.isLt, ← hy, ← hu, Vector.getElem_ofFn]
  rfl

/-- Pure exit lemma for `kpkeDecrypt`, assembling `mOut = kPkeDecryptSpec dkPke ct`. -/
-- readability-allow: binders (pre-existing public signature called by MlKem.kpkeDecrypt)
public theorem kpkeDecrypt_exit
    (dkPke : Vector UInt8 dkPkeBytes) (ct : Vector UInt8 ctBytes) (mOut : Vector UInt8 seedBytes)
    (acc accInv v w : Poly Secrecy.secret) (ctSecV : List UInt8)
    (hacc : polyCoeffs acc = (List.range 3).foldl (fun a j =>
      polyAddSpec a (mulNttsSpec
        (byteDecode12Spec ((dkPke.toList.drop (poly12Bytes * j)).take poly12Bytes))
        (nttSpec (decodeDecompress10Spec ((ct.toList.drop (poly10Bytes * j)).take poly10Bytes))))) zeroPolySpec)
    (hinv : polyCoeffs accInv = invNttSpec (polyCoeffs acc))
    (hv_slice : ctSecV = (ct.toList.drop ctVOff).take poly4Bytes)
    (hv : polyCoeffs v = decodeDecompress4Spec ctSecV)
    (hw : polyCoeffs w = polySubSpec (polyCoeffs v) (polyCoeffs accInv))
    (hm : mOut.toList = encodeCompress1Spec (polyCoeffs w)) :
    mOut.toList = kPkeDecryptSpec dkPke.toList ct.toList := by
  unfold kPkeDecryptSpec
  rw [hm, hw, hv, hv_slice, hinv, hacc, ← foldl_finRange3_eq_range3]

end Millipede.Lib.Crypto.MlKem
