module
public import Millipede.Lib.Crypto.MlKemNtt
public import Millipede.Lib.Crypto.Sha3
import Millipede.Lib.Proof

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
public abbrev seedBytes : Nat :=
  32

/-- Byte length of a 4-bit compressed 256-coefficient polynomial (`ByteEncode_4`). -/
public abbrev poly4Bytes : Nat :=
  128

/-- Byte length of a 10-bit compressed 256-coefficient polynomial (`ByteEncode_10`). -/
public abbrev poly10Bytes : Nat :=
  320

/-- Byte length of a 12-bit encoded 256-coefficient polynomial (`ByteEncode_12`). -/
public abbrev poly12Bytes : Nat :=
  384

/-- Byte offset of the `c2` component inside a serialized ML-KEM-768 ciphertext (`3 * poly10Bytes`). -/
public abbrev ctVOff : Nat :=
  960

/-- Byte length of a FIPS 203 ML-KEM-768 ciphertext (`ctVOff + poly4Bytes`). -/
public abbrev ctBytes : Nat :=
  1088

/-- Byte length of a FIPS 203 K-PKE.768 decryption key (`3 * poly12Bytes`). -/
public abbrev dkPkeBytes : Nat :=
  1152

/-- Byte length of a FIPS 203 ML-KEM-768 encapsulation key (`dkPkeBytes + seedBytes`). -/
public abbrev ekBytes : Nat :=
  1184

/-- Byte offset of `H(ek)` inside a serialized ML-KEM-768 decapsulation key (`dkPkeBytes + ekBytes`). -/
public abbrev dkHOff : Nat :=
  2336

/-- Byte offset of the implicit-rejection seed `z` inside a decapsulation key (`dkHOff + seedBytes`). -/
public abbrev dkZOff : Nat :=
  2368

/-- Byte length of a FIPS 203 ML-KEM-768 decapsulation key (`dkZOff + seedBytes`). -/
public abbrev dkBytes : Nat :=
  2400

/-- Final SHAKE128 multi-rate padding byte (`0x80`) XORed at the last byte of the rate block. -/
public abbrev shakePadFinalByte : UInt8 :=
  0x80

/-! ## Generic list and vector helpers -/

public theorem and_ff_lt (w : UInt64) : (w &&& 0xFF).toNat < 256 := by
  rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- Two lists of length at most `m` whose first `m` elements agree are equal. -/
public theorem list_eq_of_take_eq {α : Type} {xs ys : List α} {m : Nat} (hx : xs.length ≤ m)
    (hy : ys.length ≤ m) (h : xs.take m = ys.take m) : xs = ys := by
  rwa [List.take_of_length_le hx, List.take_of_length_le hy] at h

/-- Advancing a byte-copy loop by one index appends `src[i]` to the copied prefix. -/
-- readability-allow: binders (pre-existing public signature called by Examples/Ssh/Crypto.lean:876)
public theorem slice_copy_step {α : Type} {n : Nat} (dst : Vector α n) (src : List α) (i : Nat)
    (hi : i < n) (his : i < src.length) (x : α) (hx : x = src[i])
    (hinv : dst.toList.take i = src.take i) :
    (dst.set i x).toList.take (i + 1) = src.take (i + 1) := by
  rw [Millipede.Lib.Proof.take_set_succ dst x hi, hinv, hx, List.take_succ_eq_append_getElem his]

/-- Extending `l1.take p.length = p` with a slice write of `chunk` gives `l2.take (p.length + chunk.length) = p ++ chunk`. -/
public theorem list_take_concat_two {α : Type} {l0 l1 l2 in1 in2 : List α}
    (h1 : l1 = l0.take 0 ++ in1 ++ l0.drop in1.length)
    (h2 : l2 = l1.take in1.length ++ in2 ++ l1.drop (in1.length + in2.length)) :
    l2.take (in1.length + in2.length) = in1 ++ in2 := by
  rw [h2, h1, List.take_zero, List.nil_append, List.take_left' rfl,
    List.take_left' (List.length_append ..)]

/-- Setting index `0` of a 1-element vector yields the singleton list `[x]`. -/
public theorem vector1_set_toList {α : Type} (v : Vector α 1) (x : α) :
    (v.set 0 x (by decide)).toList = [x] := by
  rcases v with ⟨⟨l⟩, hl⟩
  cases l with
  | nil => simp at hl
  | cons _ xs =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hl

/-- Two-argument congruence for a binary function. -/
public theorem congrArg2 {α β γ : Type _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂)
    (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by rw [ha, hb]

/-- Proof-only preconditions for appending a fixed-length chunk at offset `off` in a buffer. -/
public structure ChunkWriteHyp {α : Type _} {n : Nat} (dstPre dstPost : Vector α n) (off len : Nat)
    (chunk acc : List α) : Prop where
  /-- chunk has exact length `len` -/
  hchunk : chunk.length = len
  /-- written range stays within the destination buffer -/
  hoff : off + len ≤ n
  /-- prefix before `off` holds `acc` -/
  hpre : dstPre.toList.take off = acc
  /-- accumulated prefix has length `off` -/
  hacc : acc.length = off
  /-- slice-write equation relating `dstPost` to `dstPre` and `chunk` -/
  hset :
    if len = n then dstPost.toList = chunk
    else
      dstPost.toList = List.take off dstPre.toList ++ chunk ++ List.drop (off + len) dstPre.toList

/-- Writing `chunk` at offset `off` extends the prefix invariant from `acc` to `acc ++ chunk`. -/
public theorem slice_write_chunk_step {α : Type _} {n off len : Nat} {dstPre dstPost : Vector α n}
    {chunk acc : List α} (h : ChunkWriteHyp dstPre dstPost off len chunk acc) :
    dstPost.toList.take (off + len) = acc ++ chunk := by
  have hchunk := h.hchunk
  have hoff := h.hoff
  have hset := h.hset
  by_cases hlen : len = n
  · subst hlen
    have hoff0 : off = 0 := by omega
    subst hoff0
    simp only [↓reduceIte] at hset
    rw [List.eq_nil_of_length_eq_zero h.hacc, hset, Nat.zero_add,
      List.take_of_length_le (Nat.le_of_eq hchunk), List.nil_append]
  · rw [ite_eq_right hlen] at hset
    have hlen_eq : (List.take off dstPre.toList ++ chunk).length = off + len := by
      simp only [List.length_append, List.length_take, Vector.length_toList, hchunk]
      omega
    rw [hset, List.take_left' hlen_eq, h.hpre]

public theorem xor_select_u8 (kp kb neq : UInt8) (h : neq = 0 ∨ neq = 1) :
    kp ^^^ ((kp ^^^ kb) &&& (0 -% neq)) = if neq == 0 then kp else kb := by
  rcases h with rfl | rfl
  · exact UInt8.eq_of_toBitVec_eq (by simp)
  · exact
      UInt8.eq_of_toBitVec_eq
        (by
          have hff : ((0 : UInt8) -% 1).toBitVec = BitVec.allOnes 8 := rfl
          simp [UInt8.toBitVec_xor, ← BitVec.xor_assoc])

public theorem flatten_map_len {α : Type _} (n L : Nat) (f : Nat → List α)
    (hf : ∀ j, (f j).length = L) : ((List.range n).map f).flatten.length = L * n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.map_append, List.flatten_append, ih, hf, Nat.mul_succ]

public theorem polyCoeffs_eq_of_forall (f : Vector UInt64 256) (spec : Vector Nat 256)
    (h : ∀ k (hk : k < 256), f[k].toNat = spec[k]) : polyCoeffs f = spec := by
  apply Vector.ext
  intro i hi
  simp only [polyCoeffs, Vector.getElem_map]
  exact h i hi

/-- Two lists of common length `n` that agree at every index `k < n` are equal. -/
public theorem list_eq_of_forall_getElem? {α : Type _} {l spec : List α} {n : Nat}
    (hl : l.length = n) (hs : spec.length = n) (h : ∀ k (_hk : k < n), l[k]? = spec[k]?) :
    l = spec := by
  apply List.ext_getElem (by rw [hl, hs])
  intro k hk1 _
  have hk := h k (by omega)
  rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by omega)] at hk
  exact Option.some.inj hk

/-! ## Pure FIPS 203 functional specifications -/

/-- Pure FIPS 203 `Compress_d` specification. -/
@[expose]
public def compressSpec (d x : Nat) : Nat :=
  ((x * 2 ^ d + 1664) / q) % 2 ^ d

/-- Pure FIPS 203 `Decompress_d` specification. -/
@[expose]
public def decompressSpec (d y : Nat) : Nat :=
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

@[expose]
public def zeroPolySpec : Vector Nat 256 :=
  Vector.replicate 256 0

@[expose]
public def polyAddSpec (a b : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun i => (a[i] + b[i]) % q

@[expose]
public def polySubSpec (a b : Vector Nat 256) : Vector Nat 256 :=
  Vector.ofFn fun i => (a[i] + q - b[i]) % q

@[expose]
public def byteEncode12Pair (t0 t1 : Nat) (rem : Nat) : UInt8 :=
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

@[expose]
public def byteEncode12Spec (f : Vector Nat 256) : List UInt8 :=
  List.ofFn (n := poly12Bytes) fun k =>
    have hk : k.val < 384 := k.isLt
    let i := k.val / 3
    byteEncode12Pair f[2 * i] f[2 * i + 1] (k.val % 3)

@[expose]
public def byteDecode12RawAt (bs : List UInt8) (k : Nat) : Nat :=
  let i := k / 2
  let b0 := (bs[3 * i]?.getD 0).toNat
  let b1 := (bs[3 * i + 1]?.getD 0).toNat
  let b2 := (bs[3 * i + 2]?.getD 0).toNat
  if k % 2 == 0 then b0 + (b1 % 16) * 256 else b1 / 16 + b2 * 16

@[expose]
public def byteDecode12Spec (bs : List UInt8) : Vector Nat 256 :=
  Vector.ofFn fun k => byteDecode12RawAt bs k.val % q

@[expose]
public def checkEkModulusSpec (ek : List UInt8) : Bool :=
  (List.range 3).all fun i =>
    (List.range 256).all fun j =>
      decide (byteDecode12RawAt ((ek.drop (poly12Bytes * i)).take poly12Bytes) j < q)

public theorem byteDecode12Spec_get (bs : List UInt8) (k : Nat) (_hk : k < 256) :
    (byteDecode12Spec bs)[k] = byteDecode12RawAt bs k % q := by
  simp only [byteDecode12Spec, Vector.getElem_ofFn]

public theorem byteEncode12Spec_len (f : Vector Nat 256) :
    (byteEncode12Spec f).length = poly12Bytes := by simp only [byteEncode12Spec, List.length_ofFn]

public theorem byteEncode12Spec_getElem (f : Vector Nat 256) (k : Nat) (hk : k < poly12Bytes) :
    (byteEncode12Spec f)[k]'(by
          rw [byteEncode12Spec_len]; exact hk) =
      byteEncode12Pair
        (f[2 * (k / 3)]'(by
            unfold poly12Bytes at hk; omega))
        (f[2 * (k / 3) + 1]'(by
            unfold poly12Bytes at hk; omega))
        (k % 3) := by
  simp only [byteEncode12Spec, List.getElem_ofFn]

private theorem byteEncode12_byteDecode12_mp (bs : List UInt8) (hbs : bs.length = poly12Bytes)
    (heq : byteEncode12Spec (byteDecode12Spec bs) = bs) :
    ∀ (j : Nat) (_hj : j < 256), byteDecode12RawAt bs j < q := by
  unfold poly12Bytes at hbs
  intro j hj
  have h0_eq := byteDecode12Spec_get bs (2 * (j / 2)) (by omega)
  have h1_eq := byteDecode12Spec_get bs (2 * (j / 2) + 1) (by omega)
  generalize byteDecode12Spec bs = f at heq h0_eq h1_eq
  have hget3 :
    ∀ r (_hr : r < 3),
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
    rw [List.getElem?_eq_getElem hlen, byteEncode12Spec_getElem f _ h384,
      List.getElem?_eq_getElem (by omega)] at h
    injection h with h
    simpa only [show (3 * (j / 2) + r) / 3 = j / 2 by omega,
      show (3 * (j / 2) + r) % 3 = r by omega, h0_eq, h1_eq] using h
  have ht0 : byteDecode12RawAt bs (2 * (j / 2)) % q < q := Nat.mod_lt _ (by decide)
  have ht1 : byteDecode12RawAt bs (2 * (j / 2) + 1) % q < q := Nat.mod_lt _ (by decide)
  have hinv := byteEncode12Pair_inv _ _ ht0 ht1
  rw [hget3 0 (by omega), hget3 1 (by omega), hget3 2 (by omega)] at hinv
  simp only [Nat.add_zero] at hinv
  dsimp only [byteDecode12RawAt]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)]
  rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
  · simpa only [Option.getD_some, hpar, beq_self_eq_true, ite_true, hinv.1] using ht0
  · simpa only [Option.getD_some, hpar, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true,
      ite_false, hinv.2] using ht1

private theorem byteEncode12_byteDecode12_mpr (bs : List UInt8) (hbs : bs.length = poly12Bytes)
    (hbound : ∀ (j : Nat) (_hj : j < 256), byteDecode12RawAt bs j < q) :
    byteEncode12Spec (byteDecode12Spec bs) = bs := by
  unfold poly12Bytes at hbs
  apply List.ext_getElem (by rw [byteEncode12Spec_len, hbs])
  intro k hk1 hk2
  have hb : ∀ r (_hr : r < 3), bs[3 * (k / 3) + r]? = some (bs[3 * (k / 3) + r]'(by omega)) :=
    fun r _ => List.getElem?_eq_getElem (by omega)
  have hb0 : bs[3 * (k / 3)]? = some (bs[3 * (k / 3)]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hd0 :
    (byteDecode12Spec bs)[2 * (k / 3)] =
      (bs[3 * (k / 3)]'(by omega)).toNat + ((bs[3 * (k / 3) + 1]'(by omega)).toNat % 16) * 256 := by
    rw [byteDecode12Spec_get _ _ (by omega), Nat.mod_eq_of_lt (hbound (2 * (k / 3)) (by omega))]
    simp only [byteDecode12RawAt, hb0, hb 1 (by omega), Option.getD_some,
      show (2 * (k / 3)) / 2 = k / 3 by omega,
      show (2 * (k / 3) % 2 == 0) = true by simp [Nat.mul_mod_right], ite_true]
  have hd1 :
    (byteDecode12Spec bs)[2 * (k / 3) + 1] =
      (bs[3 * (k / 3) + 1]'(by omega)).toNat / 16 +
        (bs[3 * (k / 3) + 2]'(by omega)).toNat * 16 := by
    rw [byteDecode12Spec_get _ _ (by omega), Nat.mod_eq_of_lt (hbound (2 * (k / 3) + 1) (by omega))]
    simp only [byteDecode12RawAt, hb 1 (by omega), hb 2 (by omega), Option.getD_some,
      show (2 * (k / 3) + 1) / 2 = k / 3 by omega,
      show ((2 * (k / 3) + 1) % 2 == 0) = false by simp [Nat.add_mod], Bool.false_eq_true,
      ite_false]
  have hk384 : k < poly12Bytes := Nat.lt_of_lt_of_eq hk2 hbs
  rw [byteEncode12Spec_getElem (byteDecode12Spec bs) k hk384, hd0, hd1]
  apply UInt8.toNat_inj.mp
  have := (bs[3 * (k / 3)]'(by omega)).toNat_lt
  have := (bs[3 * (k / 3) + 1]'(by omega)).toNat_lt
  have := (bs[3 * (k / 3) + 2]'(by omega)).toNat_lt
  have hget_eq : ∀ i j (_hi : i < bs.length) (_hj : j < bs.length), i = j → bs[i] = bs[j] := by
    rintro i _ _ _ rfl
    rfl
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hm | hm | hm
  all_goals
    first
    | rw [hm, hget_eq k (3 * (k / 3)) hk2 (by omega) (by omega)]
    | rw [hm, hget_eq k (3 * (k / 3) + 1) hk2 (by omega) (by omega)]
    | rw [hm, hget_eq k (3 * (k / 3) + 2) hk2 (by omega) (by omega)]
    simp only [byteEncode12Pair, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl]
    omega

/-- FIPS 203 §7.2 encapsulation key modulus check equivalence: `checkEkModulusSpec ek = true`
holds if and only if `ByteEncode_12(ByteDecode_12(ek_i)) = ek_i` for each of the 3 blocks. -/
public theorem checkEkModulusSpec_iff_encode_decode (ek : List UInt8) (hek : ek.length = ekBytes) :
    checkEkModulusSpec ek = true ↔
      ∀ (i : Nat),
        i < 3 →
          byteEncode12Spec (byteDecode12Spec ((ek.drop (poly12Bytes * i)).take poly12Bytes)) =
            (ek.drop (poly12Bytes * i)).take poly12Bytes := by
  have hlen : ∀ i, i < 3 → ((ek.drop (poly12Bytes * i)).take poly12Bytes).length = poly12Bytes := by
    intro i hi
    simp only [List.length_take, List.length_drop, hek, ekBytes, poly12Bytes]
    omega
  simp only [checkEkModulusSpec, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact
    ⟨fun h i hi => byteEncode12_byteDecode12_mpr _ (hlen i hi) (h i hi), fun h i hi j hj =>
      byteEncode12_byteDecode12_mp _ (hlen i hi) (h i hi) j hj⟩

@[expose]
public def encodeCompress10Quad (c0 c1 c2 c3 : Nat) (rem : Nat) : UInt8 :=
  match rem with
  | 0 => UInt8.ofNat (c0 % 256)
  | 1 => UInt8.ofNat ((c0 / 256) + (c1 % 64) * 4)
  | 2 => UInt8.ofNat ((c1 / 64) + (c2 % 16) * 16)
  | 3 => UInt8.ofNat ((c2 / 16) + (c3 % 4) * 64)
  | _ => UInt8.ofNat (c3 / 4)

@[expose]
public def encodeCompress10Spec (f : Vector Nat 256) : List UInt8 :=
  List.ofFn (n := poly10Bytes) fun k =>
    have hk : k.val < 320 := k.isLt
    let i := k.val / 5
    encodeCompress10Quad (compressSpec 10 f[4 * i]) (compressSpec 10 f[4 * i + 1])
      (compressSpec 10 f[4 * i + 2]) (compressSpec 10 f[4 * i + 3]) (k.val % 5)

public theorem encodeCompress10Spec_len (f : Vector Nat 256) :
    (encodeCompress10Spec f).length = poly10Bytes := by
  simp only [encodeCompress10Spec, List.length_ofFn]

@[expose]
public def decodeDecompress10Spec (bs : List UInt8) : Vector Nat 256 :=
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

@[expose]
public def encodeCompress4Spec (f : Vector Nat 256) : List UInt8 :=
  List.ofFn (n := poly4Bytes) fun i =>
    have hi : i.val < 128 := i.isLt
    let c0 := compressSpec 4 f[2 * i.val]
    let c1 := compressSpec 4 f[2 * i.val + 1]
    UInt8.ofNat (c0 + c1 * 16)

@[expose]
public def decodeDecompress4Spec (bs : List UInt8) : Vector Nat 256 :=
  Vector.ofFn fun k =>
    let b := (bs[k.val / 2]?.getD 0).toNat
    let y := if k.val % 2 == 0 then b % 16 else b / 16
    decompressSpec 4 y

@[expose]
public def encodeCompress1Spec (f : Vector Nat 256) : List UInt8 :=
  List.ofFn (n := seedBytes) fun i =>
    have hi : i.val < 32 := i.isLt
    UInt8.ofNat
      ((List.finRange 8).foldl
        (fun acc (j : Fin 8) => acc ||| ((compressSpec 1 f[8 * i.val + j.val]) <<< j.val)) 0)

@[expose]
public def decodeDecompress1Spec (bs : List UInt8) : Vector Nat 256 :=
  Vector.ofFn fun k =>
    let b := (bs[k.val / 8]?.getD 0).toNat
    let bit := (b >>> (k.val % 8)) &&& 1
    decompressSpec 1 bit

@[expose]
public def sampleNTTPushSpec (a : Vector Nat 256) (p cand : Nat) : Vector Nat 256 × Nat :=
  if cand < q then if h : p < 256 then (a.set p cand, p + 1) else (a, p) else (a, p)

@[expose]
public def sampleNTTBlockSpec (blk : List UInt8) (a : Vector Nat 256) (p : Nat) :
    Vector Nat 256 × Nat :=
  (List.range 56).foldl
    (fun (st : Vector Nat 256 × Nat) k =>
      let b0 := (blk[3 * k]?.getD 0).toNat
      let b1 := (blk[3 * k + 1]?.getD 0).toNat
      let b2 := (blk[3 * k + 2]?.getD 0).toNat
      let d1 := b0 ||| ((b1 &&& 0x0F) <<< 8)
      let d2 := (b1 >>> 4) ||| (b2 <<< 4)
      let st1 := sampleNTTPushSpec st.1 st.2 d1
      sampleNTTPushSpec st1.1 st1.2 d2)
    (a, p)

@[expose]
public def sampleNTTSpec (rho : List UInt8) (j i : UInt8) : Vector Nat 256 :=
  let stream := Sha3.shake128Spec (rho ++ [j, i]) (16 * Sha3.shake128Rate)
  let res :=
    (List.range 16).foldl
      (fun (st : Vector Nat 256 × Nat) b =>
        if st.2 < 256 then
          let blk := (stream.drop (Sha3.shake128Rate * b)).take Sha3.shake128Rate
          sampleNTTBlockSpec blk st.1 st.2
        else st)
      (zeroPolySpec, 0)
  res.1

@[expose]
public def samplePolyCBD2Spec (sigma : List UInt8) (n : UInt8) : Vector Nat 256 :=
  let buf := Sha3.shake256Spec (sigma ++ [n]) poly4Bytes
  Vector.ofFn fun k =>
    let i := k.val / 4
    let j := k.val % 4
    let w := (buf[2 * i]?.getD 0).toNat ||| ((buf[2 * i + 1]?.getD 0).toNat <<< 8)
    let d := (w >>> (4 * j)) &&& 0x0F
    let x := (d &&& 1) + ((d >>> 1) &&& 1)
    let y := ((d >>> 2) &&& 1) + ((d >>> 3) &&& 1)
    (x + q - y) % q

@[expose]
public def matRowNTTSpec (rho : List UInt8) (trans : Bool) (r : UInt8)
    (vec : Vector (Vector Nat 256) 3) : Vector Nat 256 :=
  (List.finRange 3).foldl
    (fun acc (c : Fin 3) =>
      let a :=
        if trans then sampleNTTSpec rho r (UInt8.ofNat c.val)
        else sampleNTTSpec rho (UInt8.ofNat c.val) r
      let prod := mulNttsSpec a vec[c.val]
      polyAddSpec acc prod)
    zeroPolySpec

@[expose]
public def matVecMulNTTSpec (rho : List UInt8) (trans : Bool) (vec : Vector (Vector Nat 256) 3) :
    Vector (Vector Nat 256) 3 :=
  Vector.ofFn fun r => matRowNTTSpec rho trans (UInt8.ofNat r.val) vec

@[expose]
public def sampleVecCBD2Spec (sigma : List UInt8) (off : Nat) : Vector (Vector Nat 256) 3 :=
  Vector.ofFn fun i => nttSpec (samplePolyCBD2Spec sigma (UInt8.ofNat (off + i.val)))

@[expose]
public def innerProdNTTSpec (a b : Vector (Vector Nat 256) 3) : Vector Nat 256 :=
  (List.finRange 3).foldl (fun acc (i : Fin 3) => polyAddSpec acc (mulNttsSpec a[i.val] b[i.val]))
    zeroPolySpec

/-- Pure FIPS 203 Algorithm 13 (`K-PKE.KeyGen`). -/
@[expose]
public def kPkeKeyGenSpec (d : List UInt8) : List UInt8 × List UInt8 :=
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
@[expose]
public def kPkeEncryptSpec (ekPke m r : List UInt8) : List UInt8 :=
  let t :=
    Vector.ofFn fun (i : Fin 3) =>
      byteDecode12Spec ((ekPke.drop (poly12Bytes * i.val)).take poly12Bytes)
  let rho := (ekPke.drop dkPkeBytes).take seedBytes
  let y := sampleVecCBD2Spec r 0
  let uHat := matVecMulNTTSpec rho true y
  let c1 :=
    ((List.finRange 3).map fun (i : Fin 3) =>
        let ui := invNttSpec uHat[i.val]
        let e1i := samplePolyCBD2Spec r (UInt8.ofNat (3 + i.val))
        encodeCompress10Spec (polyAddSpec ui e1i)).flatten
  let accV := invNttSpec (innerProdNTTSpec t y)
  let e2 := samplePolyCBD2Spec r 6
  let mu := decodeDecompress1Spec m
  let c2 := encodeCompress4Spec (polyAddSpec (polyAddSpec accV e2) mu)
  c1 ++ c2

/-- Pure FIPS 203 Algorithm 15 (`K-PKE.Decrypt`). -/
@[expose]
public def kPkeDecryptSpec (dkPke ct : List UInt8) : List UInt8 :=
  let acc :=
    (List.finRange 3).foldl
      (fun acc (i : Fin 3) =>
        let u := nttSpec (decodeDecompress10Spec ((ct.drop (poly10Bytes * i.val)).take poly10Bytes))
        let s := byteDecode12Spec ((dkPke.drop (poly12Bytes * i.val)).take poly12Bytes)
        polyAddSpec acc (mulNttsSpec s u))
      zeroPolySpec
  let v := decodeDecompress4Spec ((ct.drop ctVOff).take poly4Bytes)
  let w := polySubSpec v (invNttSpec acc)
  encodeCompress1Spec w

/-- Pure FIPS 203 Algorithm 16 (`ML-KEM.KeyGen_internal`). -/
@[expose]
public def mlKemKeyGenInternalSpec (d z : List UInt8) : List UInt8 × List UInt8 :=
  let (ek, dkPke) := kPkeKeyGenSpec d
  let h := Sha3.sha3_256Spec ek
  (ek, dkPke ++ ek ++ h ++ z)

/-- Pure FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal`). -/
@[expose]
public def mlKemEncapsInternalSpec (ek m : List UInt8) : Option (List UInt8 × List UInt8) :=
  if checkEkModulusSpec ek then
    let h := Sha3.sha3_256Spec ek
    let kr := Sha3.sha3_512Spec (m ++ h)
    let k := kr.take seedBytes
    let r := (kr.drop seedBytes).take seedBytes
    some (k, kPkeEncryptSpec ek m r)
  else none

/-- Decapsulation key hash and embedded encapsulation-key modulus validation predicate. -/
@[expose]
public def mlKemDecapsValidSpec (dk : List UInt8) : Bool :=
  let ekPub := (dk.drop dkPkeBytes).take ekBytes
  let hCalc := Sha3.sha3_256Spec ekPub
  let hStored := (dk.drop dkHOff).take seedBytes
  decide (hCalc = hStored) && checkEkModulusSpec ekPub

/-- Pure FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal`) with FO implicit rejection. -/
@[expose]
public def mlKemDecapsInternalSpec (dk ct : List UInt8) : Option (List UInt8) :=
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
  else none

/-- FIPS 203 §7.3 FO implicit rejection: when `ct' ≠ ct`, `mlKemDecapsInternalSpec` returns `J(z || ct)`. -/
public theorem mlKemDecapsInternalSpec_reject (dk ct : List UInt8)
    (hvalid : mlKemDecapsValidSpec dk = true)
    (hneq :
      kPkeEncryptSpec ((dk.drop dkPkeBytes).take ekBytes) (kPkeDecryptSpec (dk.take dkPkeBytes) ct)
          (((Sha3.sha3_512Spec
                    (kPkeDecryptSpec (dk.take dkPkeBytes) ct ++
                      (dk.drop dkHOff).take seedBytes)).drop
                seedBytes).take
            seedBytes) ≠
        ct) :
    mlKemDecapsInternalSpec dk ct =
      some (Sha3.shake256Spec ((dk.drop dkZOff).take seedBytes ++ ct) seedBytes) := by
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
  have hpow := pow_two_eq d hd1
  have hle512 : 2 ^ (d - 1) ≤ 512 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (show d - 1 ≤ 9 by omega)) (by decide)
  let x := (y * 3329 + 2 ^ (d - 1)) / 2 ^ d
  have hx_mul : x * 2 ^ d ≤ y * 3329 + 2 ^ (d - 1) := Nat.div_mul_le_self _ _
  have hx_lt : y * 3329 + 2 ^ (d - 1) < (x + 1) * 2 ^ d := by
    rw [Nat.mul_comm (x + 1)]
    exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos d)
  rw [Nat.add_mul, Nat.one_mul] at hx_lt
  have hdiv : (x * 2 ^ d + 1664) / 3329 = y := by
    rw [Nat.div_eq_iff (by decide)]
    omega
  change (x * 2 ^ d + 1664) / 3329 % 2 ^ d = y
  rw [hdiv, Nat.mod_eq_of_lt hy]

private theorem compress_barrett_exact (n : Nat) (hn : n ≤ 13785388) :
    (n * 5160670) / 2 ^ 34 = n / q := by
  have hr : n % 3329 < 3329 := Nat.mod_lt n (by decide)
  have hdiv := Nat.div_add_mod n 3329
  have hprod : n * 5160670 = 2 ^ 34 * (n / 3329) + (1246 * (n / 3329) + 5160670 * (n % 3329)) := by
    omega
  have hrem : (1246 * (n / 3329) + 5160670 * (n % 3329)) / 2 ^ 34 = 0 := Nat.div_eq_of_lt (by omega)
  rw [hprod, Nat.mul_add_div (by decide), hrem, Nat.add_zero]

public theorem toNat_compressD (d x : UInt64) (hd : d.toNat ≤ 12) (hx : x.toNat < q) :
    (((((x <<< d) + 1664) * 5160670) >>> 34) &&& ((1 <<< d) - 1)).toNat < 2 ^ d.toNat ∧
      (((((x <<< d) + 1664) * 5160670) >>> 34) &&& ((1 <<< d) - 1)).toNat =
        compressSpec d.toNat x.toNat := by
  unfold q at hx
  have h2d_le : 2 ^ d.toNat ≤ 4096 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd) (by decide)
  have h2d_pos : 0 < 2 ^ d.toNat := Nat.two_pow_pos d.toNat
  have hmul_le : x.toNat * 2 ^ d.toNat ≤ 3328 * 4096 := Nat.mul_le_mul (by omega) h2d_le
  have hsh : (x <<< d).toNat = x.toNat * 2 ^ d.toNat := by
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show d.toNat < 64 by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have hq :
    (((((x <<< d) + 1664) * 5160670) >>> 34) : UInt64).toNat =
      (x.toNat * 2 ^ d.toNat + 1664) / q := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt64.toNat_add, hsh,
      show (1664 : UInt64).toNat = 1664 from rfl, show (5160670 : UInt64).toNat = 5160670 from rfl,
      Nat.mod_eq_of_lt (show x.toNat * 2 ^ d.toNat + 1664 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega), show (34 : UInt64).toNat % 64 = 34 from rfl,
      Nat.shiftRight_eq_div_pow]
    exact compress_barrett_exact _ (by omega)
  have h1sh : ((1 : UInt64) <<< d).toNat = 2 ^ d.toNat := by
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show d.toNat < 64 by omega), Nat.shiftLeft_eq,
      show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hmask : (((1 : UInt64) <<< d) - 1 : UInt64).toNat = 2 ^ d.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr (Nat.le_trans h2d_pos (Nat.le_of_eq h1sh.symm))),
      h1sh]
    rfl
  rw [UInt64.toNat_and, hq, hmask, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨Nat.mod_lt _ h2d_pos, rfl⟩

public theorem toNat_decompressD (d y : UInt64) (hd1 : 1 ≤ d.toNat) (hd12 : d.toNat ≤ 12)
    (hy : y.toNat < 2 ^ d.toNat) :
    ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d).toNat < q ∧
      ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d).toNat = decompressSpec d.toNat y.toNat := by
  have h2d_le : 2 ^ d.toNat ≤ 4096 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd12) (by decide)
  have h2dm1_le : 2 ^ (d.toNat - 1) ≤ 2048 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show d.toNat - 1 ≤ 11 by omega))
      (by decide)
  have hsh : ((1 : UInt64) <<< (d - 1)).toNat = 2 ^ (d.toNat - 1) := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_sub_of_le d 1 (UInt64.le_iff_toNat_le.mpr hd1),
      show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (show d.toNat - 1 < 64 by omega),
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hres :
    ((y * qU64 + ((1 : UInt64) <<< (d - 1))) >>> d : UInt64).toNat =
      decompressSpec d.toNat y.toNat := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_mul,
      show qU64.toNat = 3329 from rfl, hsh,
      Nat.mod_eq_of_lt (show y.toNat * 3329 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show y.toNat * 3329 + 2 ^ (d.toNat - 1) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    rfl
  rw [hres]
  exact ⟨decompressSpec_lt hd12 hy, rfl⟩

private theorem nat_or_shiftLeft_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < k
  · have h2 : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
      rw [← Nat.pow_succ', show (k - i - 1).succ = k - i by omega, ← Nat.pow_add,
        Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have hmod : (a + b * 2 ^ k) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
      rw [h2, ← Nat.mul_assoc, Nat.mul_right_comm b, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
        Nat.mul_left_comm b 2, Nat.add_mul_mod_self_left]
    simp [Nat.not_le_of_gt hi, hmod]
  · have hk : k ≤ i := Nat.le_of_not_lt hi
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk))
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [show 2 ^ i = 2 ^ k * 2 ^ (i - k) by rw [← Nat.pow_add, Nat.add_sub_cancel' hk], ←
        Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha,
        Nat.zero_add]
    simp only [Nat.testBit_eq_decide_div_mod_eq] at ha0
    simp [hk, ha0, hdiv]

public theorem byteEncode12Spec_getElem? (f : Vector Nat 256) (k : Nat) (hk : k < poly12Bytes) :
    (byteEncode12Spec f)[k]? =
      some
        (byteEncode12Pair
          (f[2 * (k / 3)]'(by
              unfold poly12Bytes at hk; omega))
          (f[2 * (k / 3) + 1]'(by
              unfold poly12Bytes at hk; omega))
          (k % 3)) := by
  simp only [byteEncode12Spec, List.getElem?_ofFn, hk, ↓reduceDIte]

public theorem byteEncode12_byte0 (t0 : UInt64) {t1 : Nat} :
    UInt8.ofNat (t0.toNat &&& 255) = byteEncode12Pair t0.toNat t1 0 := by
  simp only [byteEncode12Pair, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem byteEncode12_byte1 (t0 t1 : UInt64) :
    UInt8.ofNat
        ((((t0 >>> (8 : UInt64)) &&& (15 : UInt64)) |||
              ((t1 &&& (15 : UInt64)) <<< (4 : UInt64))).toNat &&&
          255) =
      byteEncode12Pair t0.toNat t1.toNat 1 := by
  have h1 : ((t0 >>> (8 : UInt64)) &&& (15 : UInt64)).toNat = (t0.toNat / 256) % 16 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (8 : UInt64).toNat % 64 = 8 from rfl,
      Nat.shiftRight_eq_div_pow, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h3 : (((t1 &&& (15 : UInt64)) <<< (4 : UInt64)) : UInt64).toNat = (t1.toNat % 16) <<< 4 := by
    have := Nat.mod_lt t1.toNat (by decide : 0 < 16)
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_and, show (4 : UInt64).toNat % 64 = 4 from rfl,
      show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_or, h1, h3, nat_or_shiftLeft_eq_add _ _ 4 (Nat.mod_lt _ (by decide))]
  simp only [byteEncode12Pair, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (t0.toNat / 256) % 16 + (t1.toNat % 16) * 16 < 256 by omega)]

public theorem byteEncode12_byte2 {t0 : Nat} (t1 : UInt64) :
    UInt8.ofNat ((t1 >>> (4 : UInt64)).toNat &&& 255) = byteEncode12Pair t0 t1.toNat 2 := by
  simp only [byteEncode12Pair, UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftRight_eq_div_pow, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem u64_t0_eq (b0 b1 : UInt8) :
    (b0.toUInt64 ||| ((b1.toUInt64 &&& 0x0F) <<< 8)).toNat = b0.toNat + (b1.toNat % 16) * 256 := by
  have hb0 := UInt8.toNat_lt b0
  have h2 : (((b1.toUInt64 &&& 0x0F) <<< 8) : UInt64).toNat = (b1.toNat % 16) <<< 8 := by
    have := Nat.mod_lt b1.toNat (by decide : 0 < 16)
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt8.toNat_toUInt64,
      show (8 : UInt64).toNat % 64 = 8 from rfl, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_or, UInt8.toNat_toUInt64, h2, nat_or_shiftLeft_eq_add _ _ 8 (by omega)]

public theorem u64_t1_eq (b1 b2 : UInt8) :
    ((b1.toUInt64 >>> 4) ||| (b2.toUInt64 <<< 4)).toNat = b1.toNat / 16 + b2.toNat * 16 := by
  have hb1 := UInt8.toNat_lt b1
  have hb2 := UInt8.toNat_lt b2
  have h2 : (b2.toUInt64 <<< 4 : UInt64).toNat = b2.toNat <<< 4 := by
    rw [UInt64.toNat_shiftLeft, show (4 : UInt64).toNat % 64 = 4 from rfl, UInt8.toNat_toUInt64,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64, h2, nat_or_shiftLeft_eq_add _ _ 4 (by omega)]

public theorem byteDecode12RawAt_ek (ek : Vector UInt8 ekBytes) (polyIdx i : Nat) (hp : polyIdx < 3)
    (hi : i < 128) :
    byteDecode12RawAt ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes) (2 * i) =
        (ek[poly12Bytes * polyIdx + 3 * i]'(by
                unfold ekBytes poly12Bytes; omega)).toNat +
          ((ek[poly12Bytes * polyIdx + 3 * i + 1]'(by
                    unfold ekBytes poly12Bytes; omega)).toNat %
              16) *
            256 ∧
      byteDecode12RawAt ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes) (2 * i + 1) =
        (ek[poly12Bytes * polyIdx + 3 * i + 1]'(by
                  unfold ekBytes poly12Bytes; omega)).toNat /
            16 +
          (ek[poly12Bytes * polyIdx + 3 * i + 2]'(by
                  unfold ekBytes poly12Bytes; omega)).toNat *
            16 := by
  have h384 : poly12Bytes = 384 := rfl
  have h1184 : ekBytes = 1184 := rfl
  have hget :
    ∀ off (hoff : off < poly12Bytes),
      ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes)[off]? =
        some (ek[poly12Bytes * polyIdx + off]'(show 384 * polyIdx + off < 1184 by omega)) :=
    fun off hoff => by
    have hlt : poly12Bytes * polyIdx + off < ek.toList.length :=
      Nat.lt_of_lt_of_eq (show 384 * polyIdx + off < 1184 by omega) Vector.length_toList.symm
    rw [List.getElem?_take_of_lt hoff, List.getElem?_drop, List.getElem?_eq_getElem hlt]
    rfl
  simp only [byteDecode12RawAt, show (2 * i) / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
    show (2 * i % 2 == 0) = true by simp [Nat.mul_mod_right],
    show ((2 * i + 1) % 2 == 0) = false by simp [Nat.add_mod], ite_true, Bool.false_eq_true,
    ite_false, hget (3 * i) (by omega), hget (3 * i + 1) (by omega), hget (3 * i + 2) (by omega),
    Option.getD_some]
  exact ⟨rfl, rfl⟩

private theorem encodeCompress10_byte123 (a b k : Nat) (hk : k = 4 ∨ k = 6 ∨ k = 8) (ha : a < 1024)
    (hb : b < 1024) :
    UInt8.ofNat (a / 2 ^ k + (b % 2 ^ (k - 2)) * 2 ^ (10 - k)) =
      UInt8.ofNat
        (((UInt64.ofNat a >>> UInt64.ofNat k) |||
            (UInt64.ofNat b <<< UInt64.ofNat (10 - k))).toNat) := by
  rcases hk with rfl | rfl | rfl
  all_goals
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
      UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
    first
    | rw [show (4 : Nat) % 2 ^ 64 % 64 = 4 from rfl, show (10 - 4 : Nat) % 2 ^ 64 % 64 = 6 from rfl]
    | rw [show (6 : Nat) % 2 ^ 64 % 64 = 6 from rfl, show (10 - 6 : Nat) % 2 ^ 64 % 64 = 4 from rfl]
    | rw [show (8 : Nat) % 2 ^ 64 % 64 = 8 from rfl, show (10 - 8 : Nat) % 2 ^ 64 % 64 = 2 from rfl]
    rw [Nat.mod_eq_of_lt (show b * 2 ^ _ < 2 ^ 64 by omega), ← Nat.shiftLeft_eq b,
      nat_or_shiftLeft_eq_add _ _ _ (by omega)]
    omega

private theorem encodeCompress10_byte4 (c3 : Nat) (hc3 : c3 < 1024) :
    UInt8.ofNat (c3 / 4) = UInt8.ofNat ((UInt64.ofNat c3 >>> 2).toNat) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show c3 < 2 ^ 64 by omega)]

/-- Inputs and outputs for one quad step of `encodeCompress10`. This is data carrying the source
polynomial, output buffer, quad index, four compressed values, and five packed bytes. -/
public structure Encode10Step (n : Nat) where
  /-- input polynomial -/
  f : Vector UInt64 256
  /-- output byte vector before writing quad `i` -/
  out : Vector UInt8 n
  /-- quad index in `0..63` -/
  i : Nat
  /-- compressed value of coefficient `4 * i` -/
  c0 : UInt64
  /-- compressed value of coefficient `4 * i + 1` -/
  c1 : UInt64
  /-- compressed value of coefficient `4 * i + 2` -/
  c2 : UInt64
  /-- compressed value of coefficient `4 * i + 3` -/
  c3 : UInt64
  /-- packed byte `5 * i` -/
  b0 : UInt8
  /-- packed byte `5 * i + 1` -/
  b1 : UInt8
  /-- packed byte `5 * i + 2` -/
  b2 : UInt8
  /-- packed byte `5 * i + 3` -/
  b3 : UInt8
  /-- packed byte `5 * i + 4` -/
  b4 : UInt8

/-- Proof-only preconditions for one quad step of `encodeCompress10`. -/
public structure Encode10StepHyp {n : Nat} (s : Encode10Step n) : Prop where
  /-- quad index lies in `0..63` -/
  hi : s.i < 64
  /-- output buffer length equals `poly10Bytes` -/
  hn : n = poly10Bytes
  /-- `c0` matches `compressSpec 10` on coefficient `4 * i` -/
  hc0 : s.c0.toNat = compressSpec 10 (s.f[4 * s.i]'(by omega)).toNat
  /-- `c1` matches `compressSpec 10` on coefficient `4 * i + 1` -/
  hc1 : s.c1.toNat = compressSpec 10 (s.f[4 * s.i + 1]'(by omega)).toNat
  /-- `c2` matches `compressSpec 10` on coefficient `4 * i + 2` -/
  hc2 : s.c2.toNat = compressSpec 10 (s.f[4 * s.i + 2]'(by omega)).toNat
  /-- `c3` matches `compressSpec 10` on coefficient `4 * i + 3` -/
  hc3 : s.c3.toNat = compressSpec 10 (s.f[4 * s.i + 3]'(by omega)).toNat
  /-- `b0` is the low byte of `c0` -/
  hb0 : s.b0.toNat = (s.c0 &&& 0xFF).toNat
  /-- `b1` packs the top 2 bits of `c0` and low 6 bits of `c1` -/
  hb1 : s.b1.toNat = (((s.c0 >>> 8) ||| (s.c1 <<< 2)) &&& 0xFF).toNat
  /-- `b2` packs the top 4 bits of `c1` and low 4 bits of `c2` -/
  hb2 : s.b2.toNat = (((s.c1 >>> 6) ||| (s.c2 <<< 4)) &&& 0xFF).toNat
  /-- `b3` packs the top 6 bits of `c2` and low 2 bits of `c3` -/
  hb3 : s.b3.toNat = (((s.c2 >>> 4) ||| (s.c3 <<< 6)) &&& 0xFF).toNat
  /-- `b4` is the top 8 bits of `c3` -/
  hb4 : s.b4.toNat = ((s.c3 >>> 2) &&& 0xFF).toNat
  /-- bytes `0 .. 5 * i - 1` already match `encodeCompress10Spec` -/
  hinv : ∀ k (_hk : k < 5 * s.i), s.out.toList[k]? = (encodeCompress10Spec (polyCoeffs s.f))[k]?

/-- Output vector after writing the 5 packed bytes of `s` at `5 * s.i .. 5 * s.i + 4`. -/
@[expose]
public def Encode10Step.next {n : Nat} (s : Encode10Step n) (hi : s.i < 64) (hn : n = poly10Bytes) :
    Vector UInt8 n :=
  ((((s.out.set (5 * s.i) s.b0 (Nat.lt_of_lt_of_eq (by omega : 5 * s.i < 320) hn.symm)).set
                (5 * s.i + 1) s.b1 (Nat.lt_of_lt_of_eq (by omega : 5 * s.i + 1 < 320) hn.symm)).set
            (5 * s.i + 2) s.b2 (Nat.lt_of_lt_of_eq (by omega : 5 * s.i + 2 < 320) hn.symm)).set
        (5 * s.i + 3) s.b3 (Nat.lt_of_lt_of_eq (by omega : 5 * s.i + 3 < 320) hn.symm)).set
    (5 * s.i + 4) s.b4 (Nat.lt_of_lt_of_eq (by omega : 5 * s.i + 4 < 320) hn.symm)

/-- Bound `compressSpec 10 x < 1024` and equate a matching `UInt64` to `UInt64.ofNat`. -/
private theorem compress10_u64_eq {c : UInt64} {x : Nat} (hc : c.toNat = compressSpec 10 x) :
    compressSpec 10 x < 1024 ∧ c = UInt64.ofNat (compressSpec 10 x) := by
  have hlt : compressSpec 10 x < 1024 := compressSpec_lt 10 x
  exact ⟨hlt, UInt64.toNat_inj.mp (by rw [hc, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])⟩

/-- Masking a `UInt64` with `0xFF` yields the same value as truncating to `UInt8`. -/
private theorem u64_and_ff_eq_u8 (w : UInt64) :
    (w &&& 0xFF).toNat = (UInt8.ofNat w.toNat).toNat := by
  rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_ofNat']

/-- Writing one 5-byte compressed quad advances the `encodeCompress10` prefix invariant. -/
public theorem encodeCompress10_step_spec {n : Nat} (s : Encode10Step n) (h : Encode10StepHyp s) :
    (s.next h.hi h.hn).toList.length = poly10Bytes ∧
      ∀ k (_hk : k < 5 * (s.i + 1)),
        (s.next h.hi h.hn).toList[k]? = (encodeCompress10Spec (polyCoeffs s.f))[k]? := by
  have hn : n = poly10Bytes := h.hn
  subst hn
  have hi : s.i < 64 := h.hi
  obtain ⟨hlt0, hce0⟩ := compress10_u64_eq h.hc0
  obtain ⟨hlt1, hce1⟩ := compress10_u64_eq h.hc1
  obtain ⟨hlt2, hce2⟩ := compress10_u64_eq h.hc2
  obtain ⟨hlt3, hce3⟩ := compress10_u64_eq h.hc3
  refine ⟨by simp [Encode10Step.next], fun k hk => ?_⟩
  dsimp only [Encode10Step.next] at hk ⊢
  by_cases hk_old : k < 5 * s.i
  · simp only [Vector.toList_set, List.getElem?_set_ne (by omega : 5 * s.i + 4 ≠ k),
      List.getElem?_set_ne (by omega : 5 * s.i + 3 ≠ k),
      List.getElem?_set_ne (by omega : 5 * s.i + 2 ≠ k),
      List.getElem?_set_ne (by omega : 5 * s.i + 1 ≠ k),
      List.getElem?_set_ne (by omega : 5 * s.i ≠ k)]
    exact h.hinv k hk_old
  · have hk320 : k < poly10Bytes := Nat.lt_of_lt_of_eq (by omega : k < 320) rfl
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq hk320 Vector.length_toList.symm),
      Vector.getElem_toList, encodeCompress10Spec, List.getElem?_ofFn, dite_eq_left hk320]
    congr 1
    simp only [show k / 5 = s.i by omega, getElem_polyCoeffs]
    apply UInt8.toNat_inj.mp
    rcases
      (by omega :
        k = 5 * s.i ∨ k = 5 * s.i + 1 ∨ k = 5 * s.i + 2 ∨ k = 5 * s.i + 3 ∨ k = 5 * s.i + 4) with
      rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Vector.getElem_set, show 5 * s.i + 4 ≠ 5 * s.i by omega,
        show 5 * s.i + 3 ≠ 5 * s.i by omega, show 5 * s.i + 2 ≠ 5 * s.i by omega,
        show 5 * s.i + 1 ≠ 5 * s.i by omega, show 5 * s.i + 4 ≠ 5 * s.i + 1 by omega,
        show 5 * s.i + 3 ≠ 5 * s.i + 1 by omega, show 5 * s.i + 2 ≠ 5 * s.i + 1 by omega,
        show 5 * s.i + 4 ≠ 5 * s.i + 2 by omega, show 5 * s.i + 3 ≠ 5 * s.i + 2 by omega,
        show 5 * s.i + 4 ≠ 5 * s.i + 3 by omega, ↓reduceIte, show (5 * s.i) % 5 = 0 by omega,
        show (5 * s.i + 1) % 5 = 1 by omega, show (5 * s.i + 2) % 5 = 2 by omega,
        show (5 * s.i + 3) % 5 = 3 by omega, show (5 * s.i + 4) % 5 = 4 by omega,
        encodeCompress10Quad]
      first
      | (rw [h.hb0, u64_and_ff_eq_u8, h.hc0, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod])
      | ( rw [h.hb1, u64_and_ff_eq_u8, hce0, hce1]
          exact
            congrArg UInt8.toNat
              (encodeCompress10_byte123 _ _ 8 (Or.inr (Or.inr rfl)) hlt0 hlt1).symm)
      | ( rw [h.hb2, u64_and_ff_eq_u8, hce1, hce2]
          exact
            congrArg UInt8.toNat
              (encodeCompress10_byte123 _ _ 6 (Or.inr (Or.inl rfl)) hlt1 hlt2).symm)
      | ( rw [h.hb3, u64_and_ff_eq_u8, hce2, hce3]
          exact congrArg UInt8.toNat (encodeCompress10_byte123 _ _ 4 (Or.inl rfl) hlt2 hlt3).symm)
      | ( rw [h.hb4, u64_and_ff_eq_u8, hce3]
          exact congrArg UInt8.toNat (encodeCompress10_byte4 _ hlt3).symm)

private theorem u64_decode10_nat (x y : UInt8) (s1 s2 : Nat) (hs1 : s1 ≤ 6) (hs2 : s2 = 8 - s1) :
    (((x.toUInt64 >>> UInt64.ofNat s1) ||| (y.toUInt64 <<< UInt64.ofNat s2)) &&& 0x3FF).toNat =
      ((x.toNat >>> s1) ||| (y.toNat <<< s2)) &&& 0x3FF := by
  have hy := y.toNat_lt
  have hpow : 2 ^ s2 ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt2 : y.toNat <<< s2 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (by omega)
  rw [UInt64.toNat_and, show (0x3FF : UInt64).toNat = 0x3FF from rfl, UInt64.toNat_or,
    UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show s1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show s2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show s1 < 64 by omega),
    Nat.mod_eq_of_lt (show s2 < 64 by omega), Nat.mod_eq_of_lt hlt2]

public theorem and_0x3ff_lt (w : UInt64) : (w &&& 0x3FF).toNat < 2 ^ 10 := by
  rw [UInt64.toNat_and, show (0x3FF : UInt64).toNat = 2 ^ 10 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- Inputs and outputs for one 5-byte block step of `decodeDecompress10`. This is data carrying
the input byte vector, polynomial accumulator, block index, and four decompressed coefficients. -/
public structure Decode10Step (n : Nat) where
  /-- input byte vector of length `poly10Bytes` -/
  inp : Vector UInt8 n
  /-- current output polynomial before writing quad `i` -/
  f : Vector UInt64 256
  /-- block index in `0..63` -/
  i : Nat
  /-- decompressed coefficient `4 * i` -/
  r0 : UInt64
  /-- decompressed coefficient `4 * i + 1` -/
  r1 : UInt64
  /-- decompressed coefficient `4 * i + 2` -/
  r2 : UInt64
  /-- decompressed coefficient `4 * i + 3` -/
  r3 : UInt64

/-- Proof-only preconditions for one 5-byte block step of `decodeDecompress10`. -/
public structure Decode10StepHyp {n : Nat} (s : Decode10Step n) : Prop where
  /-- block index lies in `0..63` -/
  hi : s.i < 64
  /-- input length equals `poly10Bytes` -/
  hn : n = poly10Bytes
  /-- current polynomial satisfies `PolyBound` -/
  hpb : PolyBound s.f
  /-- prefix `0 .. 4 * i - 1` matches `decodeDecompress10Spec` -/
  hinv : ∀ k < 4 * s.i, s.f[k]!.toNat = (decodeDecompress10Spec s.inp.toList)[k]!
  /-- `r0` is reduced modulo `q` -/
  hr0_lt : s.r0.toNat < q
  /-- `r1` is reduced modulo `q` -/
  hr1_lt : s.r1.toNat < q
  /-- `r2` is reduced modulo `q` -/
  hr2_lt : s.r2.toNat < q
  /-- `r3` is reduced modulo `q` -/
  hr3_lt : s.r3.toNat < q
  /-- `r0` equals `decompressSpec 10` on the first 10-bit chunk -/
  hr0 :
    s.r0.toNat =
      decompressSpec 10
        (((s.inp[5 * s.i]'(by
                    unfold poly10Bytes at hn; omega)).toUInt64 |||
              ((s.inp[5 * s.i + 1]'(by
                      unfold poly10Bytes at hn; omega)).toUInt64 <<<
                8)) &&&
            0x3FF).toNat
  /-- `r1` equals `decompressSpec 10` on the second 10-bit chunk -/
  hr1 :
    s.r1.toNat =
      decompressSpec 10
        ((((s.inp[5 * s.i + 1]'(by
                      unfold poly10Bytes at hn; omega)).toUInt64 >>>
                2) |||
              ((s.inp[5 * s.i + 2]'(by
                      unfold poly10Bytes at hn; omega)).toUInt64 <<<
                6)) &&&
            0x3FF).toNat
  /-- `r2` equals `decompressSpec 10` on the third 10-bit chunk -/
  hr2 :
    s.r2.toNat =
      decompressSpec 10
        ((((s.inp[5 * s.i + 2]'(by
                      unfold poly10Bytes at hn; omega)).toUInt64 >>>
                4) |||
              ((s.inp[5 * s.i + 3]'(by
                      unfold poly10Bytes at hn; omega)).toUInt64 <<<
                4)) &&&
            0x3FF).toNat
  /-- `r3` equals `decompressSpec 10` on the fourth 10-bit chunk -/
  hr3 :
    s.r3.toNat =
      decompressSpec 10
        ((((s.inp[5 * s.i + 3]'(by
                      unfold poly10Bytes at hn; omega)).toUInt64 >>>
                6) |||
              ((s.inp[5 * s.i + 4]'(by
                      unfold poly10Bytes at hn; omega)).toUInt64 <<<
                2)) &&&
            0x3FF).toNat

/-- Output polynomial after writing the 4 decompressed coefficients of `s`. -/
@[expose]
public def Decode10Step.next {n : Nat} (s : Decode10Step n) (hi : s.i < 64) : Vector UInt64 256 :=
  (((s.f.set (4 * s.i) s.r0 (by omega)).set (4 * s.i + 1) s.r1 (by omega)).set (4 * s.i + 2) s.r2
        (by omega)).set
    (4 * s.i + 3) s.r3 (by omega)

/-- Preserve `PolyBound` after writing one decompressed 4-coefficient quad. -/
private theorem decode10_step_polyBound {n : Nat} (s : Decode10Step n) (h : Decode10StepHyp s) :
    PolyBound (s.next h.hi) := by
  intro k hk
  simp only [Decode10Step.next, Vector.getElem_set]
  split
  · exact h.hr3_lt
  · split
    · exact h.hr2_lt
    · split
      · exact h.hr1_lt
      · split
        · exact h.hr0_lt
        · exact h.hpb k hk

/-- Writing one 4-coefficient decompressed quad preserves `PolyBound` and advances the
`decodeDecompress10` prefix invariant. -/
public theorem decodeDecompress10_step_spec {n : Nat} (s : Decode10Step n) (h : Decode10StepHyp s) :
    PolyBound (s.next h.hi) ∧
      ∀ k < 4 * (s.i + 1), (s.next h.hi)[k]!.toNat = (decodeDecompress10Spec s.inp.toList)[k]! := by
  refine ⟨decode10_step_polyBound s h, ?_⟩
  have hn : n = poly10Bytes := h.hn
  subst hn
  have hi : s.i < 64 := h.hi
  have h320 : poly10Bytes = 320 := rfl
  intro k hk
  dsimp only [Decode10Step.next] at hk ⊢
  rw [getElem!_pos _ k (by omega)]
  by_cases hk_old : k < 4 * s.i
  · simp only [Vector.getElem_set, show 4 * s.i + 3 ≠ k by omega, show 4 * s.i + 2 ≠ k by omega,
      show 4 * s.i + 1 ≠ k by omega, show 4 * s.i ≠ k by omega, ↓reduceIte]
    have hp := h.hinv k hk_old
    rwa [getElem!_pos s.f k (by omega)] at hp
  · have hget :
      ∀ off (hoff : off < 5),
        s.inp.toList[5 * s.i + off]? = some (s.inp[5 * s.i + off]'(by omega)) :=
      fun off hoff => by
      have hlt : 5 * s.i + off < s.inp.toList.length :=
        Nat.lt_of_lt_of_eq (by omega) Vector.length_toList.symm
      rw [List.getElem?_eq_getElem hlt, Vector.getElem_toList]
    have hget0 : s.inp.toList[5 * s.i]? = some (s.inp[5 * s.i]'(by omega)) := by
      simpa only [Nat.add_zero] using hget 0 (by omega)
    have hshr0 : ∀ w : UInt64, w >>> UInt64.ofNat 0 = w := fun w =>
      UInt64.toNat_inj.mp
        (by
          rw [UInt64.toNat_shiftRight, show (UInt64.ofNat 0).toNat % 64 = 0 from rfl,
            Nat.shiftRight_zero])
    rw [getElem!_pos (decodeDecompress10Spec s.inp.toList) k (by omega)]
    rcases (by omega : k = 4 * s.i ∨ k = 4 * s.i + 1 ∨ k = 4 * s.i + 2 ∨ k = 4 * s.i + 3) with rfl |
      rfl | rfl | rfl
    all_goals
      simp only [Vector.getElem_set, show 4 * s.i + 3 ≠ 4 * s.i by omega,
        show 4 * s.i + 2 ≠ 4 * s.i by omega, show 4 * s.i + 1 ≠ 4 * s.i by omega,
        show 4 * s.i + 3 ≠ 4 * s.i + 1 by omega, show 4 * s.i + 2 ≠ 4 * s.i + 1 by omega,
        show 4 * s.i + 3 ≠ 4 * s.i + 2 by omega, ↓reduceIte, decodeDecompress10Spec,
        Vector.getElem_ofFn, show (4 * s.i) / 4 = s.i by omega,
        show (4 * s.i + 1) / 4 = s.i by omega, show (4 * s.i + 2) / 4 = s.i by omega,
        show (4 * s.i + 3) / 4 = s.i by omega, show (4 * s.i) % 4 = 0 by omega,
        show (4 * s.i + 1) % 4 = 1 by omega, show (4 * s.i + 2) % 4 = 2 by omega,
        show (4 * s.i + 3) % 4 = 3 by omega, hget0, hget 1 (by omega), hget 2 (by omega),
        hget 3 (by omega), hget 4 (by omega), Option.getD_some]
      first
      | ( rw [h.hr0]
          have h0 :=
            u64_decode10_nat (s.inp[5 * s.i]'(by omega)) (s.inp[5 * s.i + 1]'(by omega)) 0 8
              (by omega) rfl
          rw [Nat.shiftRight_zero, hshr0] at h0
          exact congrArg (decompressSpec 10) h0)
      | ( rw [h.hr1]
          exact congrArg (decompressSpec 10) (u64_decode10_nat _ _ 2 6 (by omega) rfl))
      | ( rw [h.hr2]
          exact congrArg (decompressSpec 10) (u64_decode10_nat _ _ 4 4 (by omega) rfl))
      | ( rw [h.hr3]
          exact congrArg (decompressSpec 10) (u64_decode10_nat _ _ 6 2 (by omega) rfl))

public theorem encodeCompress4_byte (c0 c1 : Nat) (hc0 : c0 < 16) (hc1 : c1 < 16) :
    UInt8.ofNat (c0 + c1 * 16) =
      UInt8.ofNat ((UInt64.ofNat c0 ||| (UInt64.ofNat c1 <<< 4)).toNat) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show c0 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c1 * 2 ^ 4 < 2 ^ 64 by omega), ← Nat.shiftLeft_eq,
    nat_or_shiftLeft_eq_add _ _ 4 hc0]

public theorem u8_and_0x0f_eq (b : UInt8) : (b.toUInt64 &&& 0x0F).toNat = b.toNat % 16 := by
  rw [UInt64.toNat_and, UInt8.toNat_toUInt64, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem u8_shr4_eq (b : UInt8) : (b.toUInt64 >>> 4).toNat = b.toNat / 16 := by
  rw [UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftRight_eq_div_pow]

public theorem u8_and_0x0f_lt (b : UInt8) : (b.toUInt64 &&& 0x0F).toNat < 2 ^ 4 := by
  rw [UInt64.toNat_and, show (0x0F : UInt64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

public theorem u8_shr4_lt (b : UInt8) : (b.toUInt64 >>> 4).toNat < 2 ^ 4 := by
  rw [UInt64.toNat_shiftRight, show (4 : UInt64).toNat % 64 = 4 from rfl, Nat.shiftRight_eq_div_pow,
    UInt8.toNat_toUInt64]
  have := b.toNat_lt
  omega

public theorem u64_shr_and1_eq (b : UInt8) (j : Nat) (hj : j < 8) :
    ((b.toUInt64 >>> UInt64.ofNat j) &&& 1).toNat = (b.toNat / 2 ^ j) % 2 := by
  have hj' : (UInt64.ofNat j).toNat % 64 = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
    omega
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, hj',
    Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem and_1_lt (w : UInt64) : (w &&& 1).toNat < 2 ^ 1 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- Merging compressed bit `bit` at position `j` adds `bit * 2 ^ j` to byte accumulator `acc`. -/
public theorem encodeCompress1_step {acc : UInt8} {bit j : Nat} (hacc : acc.toNat < 2 ^ j)
    (hbit : bit < 2) (hj : j < 8) :
    (acc ||| UInt8.ofNat (((UInt64.ofNat bit <<< UInt64.ofNat j).toNat) % 256)).toNat =
        acc.toNat + bit * 2 ^ j ∧
      (acc ||| UInt8.ofNat (((UInt64.ofNat bit <<< UInt64.ofNat j).toNat) % 256)).toNat <
        2 ^ (j + 1) := by
  have h2j : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (show j ≤ 7 by omega)
  have hle : bit * 2 ^ j ≤ 2 ^ j := by rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl <;> simp
  have hval :
    (UInt8.ofNat (((UInt64.ofNat bit <<< UInt64.ofNat j).toNat) % 256)).toNat = bit * 2 ^ j := by
    rw [UInt8.toNat_ofNat', UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 64 by omega),
      Nat.mod_eq_of_lt (show bit < 2 ^ 64 by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show bit * 2 ^ j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [UInt8.toNat_or, hval, ← Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add _ _ _ hacc,
    Nat.shiftLeft_eq]
  refine ⟨rfl, ?_⟩
  rw [Nat.pow_succ]
  omega

public theorem list_finRange8_or_eq (b : Nat → Nat) (hb : ∀ k < 8, b k < 2) :
    (List.finRange 8).foldl (fun acc (j : Fin 8) => acc ||| (b j.val <<< j.val)) 0 =
      (List.range 8).foldl (fun acc k => acc + b k * 2 ^ k) 0 := by
  have h :
    ∀ n,
      n ≤ 8 →
        (List.range n).foldl (fun acc k => acc ||| (b k <<< k)) 0 =
            (List.range n).foldl (fun acc k => acc + b k * 2 ^ k) 0 ∧
          (List.range n).foldl (fun acc k => acc + b k * 2 ^ k) 0 < 2 ^ n := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨ih_eq, ih_lt⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih_eq]
      rw [nat_or_shiftLeft_eq_add _ _ _ ih_lt]
      have hk := hb k (by omega)
      have hle : b k * 2 ^ k ≤ 2 ^ k := by
        rcases (by omega : b k = 0 ∨ b k = 1) with h0 | h0 <;> simp [h0]
      refine ⟨rfl, ?_⟩
      rw [Nat.pow_succ]
      omega
  exact (h 8 (Nat.le_refl 8)).1

public theorem u64_sampleNTT_d1 (b0 b1 : UInt8) :
    (b0.toUInt64 ||| ((b1.toUInt64 &&& 0x0F) <<< 8)).toNat =
      b0.toNat ||| ((b1.toNat &&& 0x0F) <<< 8) := by
  have hb1 : (b1.toNat &&& 0x0F) <<< 8 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, show (0x0F : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt b1.toNat (by decide : 0 < 2 ^ 4)
    omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and,
    show (0x0F : UInt64).toNat = 0x0F from rfl, show (8 : UInt64).toNat % 64 = 8 from rfl,
    UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt hb1]

public theorem u64_sampleNTT_d2 (b1 b2 : UInt8) :
    ((b1.toUInt64 >>> 4) ||| (b2.toUInt64 <<< 4)).toNat =
      (b1.toNat >>> 4) ||| (b2.toNat <<< 4) := by
  have hb2 : b2.toNat <<< 4 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have := b2.toNat_lt
    omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
    show (4 : UInt64).toNat % 64 = 4 from rfl, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
    Nat.mod_eq_of_lt hb2]

private theorem bit_le1 (x : UInt64) : (x &&& (1 : UInt64)).toNat ≤ 1 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

/-- Sum two single-bit extractions from `d` without `UInt64` overflow, bounded by 2. -/
private theorem cbd2_pair_le2 (d : UInt64) (s1 s2 : UInt64) :
    (((d >>> s1) &&& 1) +% ((d >>> s2) &&& 1)).toNat =
        ((d >>> s1) &&& 1).toNat + ((d >>> s2) &&& 1).toNat ∧
      (((d >>> s1) &&& 1) +% ((d >>> s2) &&& 1)).toNat ≤ 2 := by
  have h1 := bit_le1 (d >>> s1)
  have h2 := bit_le1 (d >>> s2)
  have hadd :
    (((d >>> s1) &&& 1) +% ((d >>> s2) &&& 1)).toNat =
      ((d >>> s1) &&& 1).toNat + ((d >>> s2) &&& 1).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, by omega⟩

/-- Right-shifting a `UInt64` by zero leaves it unchanged. -/
private theorem u64_shr0 (d : UInt64) : d >>> (0 : UInt64) = d :=
  UInt64.toNat_inj.mp
    (by
      rw [UInt64.toNat_shiftRight, show (0 : UInt64).toNat % 64 = 0 from rfl, Nat.shiftRight_zero])

public theorem cbd2_diff_lt (d : UInt64) :
    let x := (d &&& (1 : UInt64)) + ((d >>> 1) &&& (1 : UInt64))
    let y := ((d >>> 2) &&& (1 : UInt64)) + ((d >>> 3) &&& (1 : UInt64))
    ((x + qU64) - y).toNat < 2 * q := by
  intro x y
  have hx : x.toNat ≤ 2 := by simpa only [u64_shr0] using (cbd2_pair_le2 d 0 1).2
  have hy : y.toNat ≤ 2 := (cbd2_pair_le2 d 2 3).2
  have hxq : (x + qU64).toNat = x.toNat + 3329 := by
    rw [UInt64.toNat_add, show qU64.toNat = 3329 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hyle : y ≤ x + qU64 :=
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by omega) (Nat.le_of_eq hxq.symm))
  rw [UInt64.toNat_sub_of_le _ _ hyle, hxq]
  unfold q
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
  have hw : w.toNat = wn := by
    have := b1.toNat_lt
    have hsh : b1.toNat <<< 8 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
      show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.mod_eq_of_lt hsh]
  have hj4 : (4 *% UInt64.ofNat j).toNat % 64 = 4 * j := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat', show (4 : UInt64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hd : d.toNat = dn := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hj4, hw]
    rfl
  have hsh : ∀ k : UInt64, k.toNat < 64 → (d >>> k).toNat = dn >>> k.toNat := fun k hk => by
    rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, hd]
  have hx : x.toNat = xn := by
    have h1 := (cbd2_pair_le2 d 0 1).1
    rw [u64_shr0] at h1
    rw [h1]
    simp only [UInt64.toNat_and, hd, hsh 1 (by decide), show (1 : UInt64).toNat = 1 from rfl]
    rfl
  have hy : y.toNat = yn := by
    rw [(cbd2_pair_le2 d 2 3).1]
    simp only [UInt64.toNat_and, hsh 2 (by decide), hsh 3 (by decide),
      show (2 : UInt64).toNat = 2 from rfl, show (3 : UInt64).toNat = 3 from rfl,
      show (1 : UInt64).toNat = 1 from rfl]
    rfl
  have hx_le : xn ≤ 2 :=
    Nat.le_trans (Nat.le_of_eq hx.symm) (by simpa only [u64_shr0] using (cbd2_pair_le2 d 0 1).2)
  have hy_le : yn ≤ 2 := Nat.le_trans (Nat.le_of_eq hy.symm) (cbd2_pair_le2 d 2 3).2
  have hxq : (x +% qU64).toNat = xn + 3329 := by
    rw [UInt64.toNat_add, hx, show qU64.toNat = 3329 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hyle : y ≤ x +% qU64 :=
    UInt64.le_iff_toNat_le.mpr (by simpa only [hxq, hy] using (by omega : yn ≤ xn + 3329))
  rw [UInt64.toNat_sub_of_le _ _ hyle, hxq, hy]

public theorem not_and_1_lt_256 {w : UInt64} (h : ¬(w &&& (1 : UInt64)).toNat < 256) : False := by
  have := bit_le1 w
  omega

public theorem u64_nz_u8 (d : UInt8) :
    (((d.toUInt64 ||| (0 -% d.toUInt64)) >>> 63) &&& 1) = if d = 0 then 0 else 1 := by
  by_cases hd : d = 0
  · subst hd
    decide
  · simp only [hd, ↓reduceIte]
    have hpos : 0 < d.toNat := Nat.pos_of_ne_zero (fun h => hd (UInt8.toNat_inj.mp h))
    have hlt := d.toNat_lt
    apply UInt64.toNat_inj.mp
    have hsub : (0 -% d.toUInt64).toNat = 2 ^ 64 - d.toNat := by
      rw [UInt64.toNat_sub 0 d.toUInt64, show (0 : UInt64).toNat = 0 from rfl, UInt8.toNat_toUInt64,
        Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have h63 : ((d.toUInt64 ||| (0 -% d.toUInt64)) >>> 63).toNat = 1 := by
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 from rfl,
        Nat.shiftRight_eq_div_pow, UInt64.toNat_or, UInt8.toNat_toUInt64, hsub]
      have htb : (d.toNat ||| (2 ^ 64 - d.toNat)).testBit 63 = true := by
        rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq (x := 2 ^ 64 - d.toNat) (i := 63),
          decide_eq_true (by omega), Bool.or_true]
      have := Nat.ge_two_pow_of_testBit htb
      have :=
        Nat.or_lt_two_pow (show d.toNat < 2 ^ 64 by omega) (show 2 ^ 64 - d.toNat < 2 ^ 64 by omega)
      omega
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, h63]
    rfl

public theorem u8_or_eq_zero (x y : UInt8) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h => ?_, fun ⟨hx, hy⟩ => by simp [hx, hy]⟩
  have h0 : x.toNat ||| y.toNat = 0 := (UInt8.toNat_or x y).symm.trans (congrArg UInt8.toNat h)
  refine
    ⟨UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => ?_),
      UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => ?_)⟩
  all_goals
    have := congrArg (·.testBit i) h0
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
    first
    | simpa using this.1
    | simpa using this.2

public theorem u8_xor_eq_zero (x y : UInt8) : (x ^^^ y) = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h0 : x.toNat ^^^ y.toNat = 0 := (UInt8.toNat_xor x y).symm.trans (congrArg UInt8.toNat h)
  exact
    UInt8.toNat_inj.mp
      (Nat.eq_of_testBit_eq fun i => by
        have := congrArg (·.testBit i) h0
        simp only [Nat.testBit_xor, Nat.zero_testBit] at this
        cases hx : x.toNat.testBit i <;> cases hy : y.toNat.testBit i <;> simp_all)

public theorem matRowNTTSpec_unfold (rho : List UInt8) (trans : Bool) (r : UInt8)
    (vec : Vector (Vector Nat 256) 3) :
    matRowNTTSpec rho trans r vec =
      polyAddSpec
        (polyAddSpec
          (polyAddSpec zeroPolySpec
            (mulNttsSpec
              (if trans then sampleNTTSpec rho r (UInt8.ofNat 0)
              else sampleNTTSpec rho (UInt8.ofNat 0) r)
              vec[0]!))
          (mulNttsSpec
            (if trans then sampleNTTSpec rho r (UInt8.ofNat 1)
            else sampleNTTSpec rho (UInt8.ofNat 1) r)
            vec[1]!))
        (mulNttsSpec
          (if trans then sampleNTTSpec rho r (UInt8.ofNat 2)
          else sampleNTTSpec rho (UInt8.ofNat 2) r)
          vec[2]!) := by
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
      polyAddSpec
        (polyAddSpec (polyAddSpec zeroPolySpec (mulNttsSpec a[0] b[0])) (mulNttsSpec a[1] b[1]))
        (mulNttsSpec a[2] b[2]) :=
  rfl

/-! ## Streaming SHAKE128 helpers for `sampleNTT` -/

private theorem len_stateBytes (st : List UInt64) (n : Nat) :
    (Sha3.stateBytes st n).length = n := by simp [Sha3.stateBytes]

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
    ∀ (n m : Nat) (st : List UInt64),
      m < n →
        ((Sha3.squeezeStream rate n st).drop (rate * m)).take rate =
          Sha3.stateBytes (Nat.repeat Sha3.keccakF1600Spec m st) rate
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | _ + 1, 0, st, _ => by
    simp only [Nat.mul_zero, List.drop_zero, Sha3.squeezeStream, Nat.repeat]
    rw [List.take_append_of_le_length (Nat.le_of_eq (len_stateBytes st rate).symm),
      List.take_of_length_le (Nat.le_of_eq (len_stateBytes st rate))]
  | n + 1, m + 1, st, hm => by
    simp only [Sha3.squeezeStream, Nat.mul_succ, Nat.add_comm (rate * m) rate]
    rw [List.drop_append, len_stateBytes, Nat.add_sub_cancel_left,
      List.drop_of_length_le
        (Nat.le_trans (Nat.le_of_eq (len_stateBytes st rate)) (Nat.le_add_right ..)),
      List.nil_append, squeezeStream_drop_take rate n m _ (Nat.lt_of_succ_lt_succ hm),
      repeat_apply_comm, Nat.repeat]

/-- Block `m < 16` of the 2688-byte SHAKE128 stream equals `stateBytes` after `m` extra permutations. -/
public theorem shake128Spec_block_eq (msg : List UInt8) (m : Nat) (hm : m < 16) :
    ((Sha3.shake128Spec msg (16 * Sha3.shake128Rate)).drop (Sha3.shake128Rate * m)).take
        Sha3.shake128Rate =
      Sha3.stateBytes
        (Nat.repeat Sha3.keccakF1600Spec m (Sha3.absorbSpec Sha3.shake128Rate Sha3.shakeDomain msg))
        Sha3.shake128Rate := by
  unfold Sha3.shake128Spec Sha3.spongeSpec Sha3.squeezeBytes Sha3.shake128Rate Sha3.shakeDomain
  have h16 : (16 * 168 + 168 - 1) / 168 = 16 := rfl
  rw [h16]
  have hlen : (Sha3.squeezeStream 168 16 (Sha3.absorbSpec 168 0x1f msg)).length = 16 * 168 := by
    rw [len_squeezeStream]
  rw [List.take_of_length_le (Nat.le_of_eq hlen)]
  exact squeezeStream_drop_take 168 16 m _ hm

/-- Extract 8 bytes from `rho` in little-endian order at offset `8 * w`. -/
@[expose]
public def le64OfRho (rho : Vector UInt8 seedBytes) (w : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc b => acc ||| ((rho.toList.getD (8 * w + b) 0).toUInt64 <<< UInt64.ofNat (8 * b))) 0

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
@[expose]
public def sampleNTTInitLanes (rho : Vector UInt8 seedBytes) (j i : UInt8) : List UInt64 :=
  (List.range 25).map fun k =>
    if k < 4 then le64OfRho rho k
    else
      if k = 4 then j.toUInt64 ||| (i.toUInt64 <<< 8) ||| (Sha3.shakeDomain.toUInt64 <<< 16)
      else if k = 20 then shakePadFinalByte.toUInt64 <<< 56 else 0

private theorem padTail_sampleNTT_getD (rho : Vector UInt8 seedBytes) (j i : UInt8) (idx : Nat) :
    (Sha3.padTail (rho.toList ++ [j, i]) Sha3.shake128Rate Sha3.shakeDomain).getD idx 0 =
      if idx < seedBytes then rho.toList.getD idx 0
      else
        if idx = seedBytes then j
        else
          if idx = seedBytes + 1 then i
          else
            if idx = seedBytes + 2 then Sha3.shakeDomain
            else if idx = Sha3.shake128Rate - 1 then shakePadFinalByte else 0 := by
  dsimp only [seedBytes, Sha3.shake128Rate, Sha3.shakeDomain, shakePadFinalByte]
  have hlen : (rho.toList ++ [j, i]).length = 34 := by simp
  unfold Sha3.padTail Sha3.padFinalBit
  rw [hlen]
  dsimp only
  have h167_base :
    (((rho.toList ++ [j, i]) ++ List.replicate (168 - 34) (0 : UInt8)).set 34 0x1f).getD 167 0 =
      0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_append_right (by omega), List.getElem?_replicate]
    simp [hlen]
  rw [show (168 : Nat) - 1 = 167 from rfl, h167_base, show (0 : UInt8) ^^^ 0x80 = 0x80 from rfl,
    List.getD_eq_getElem?_getD]
  rcases
    (by omega :
      idx = 167 ∨
        idx = 34 ∨
        idx < 32 ∨
        idx = 32 ∨ idx = 33 ∨ (idx ≠ 167 ∧ idx ≠ 34 ∧ ¬idx < 32 ∧ idx ≠ 32 ∧ idx ≠ 33)) with
    rfl | rfl | h32 | rfl | rfl | ⟨h167, h34, h32, h32', h33⟩
  · simp
  · simp
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_append_left (by omega),
      List.getElem?_append_left (Nat.lt_of_lt_of_eq h32 Vector.length_toList.symm)]
    simp [h32, List.getD_eq_getElem?_getD]
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_append_left (by omega), List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ite_eq_right h32,
      ite_eq_right h32', ite_eq_right h33, ite_eq_right h34, ite_eq_right h167,
      List.getElem?_append_right (by omega), List.getElem?_replicate]
    split <;> rfl

/-- Absorbing `rho ++ [j, i]` into SHAKE128 equals permuting `sampleNTTInitLanes rho j i`. -/
public theorem absorbSpec_sampleNTT (rho : Vector UInt8 seedBytes) (j i : UInt8) :
    Sha3.absorbSpec Sha3.shake128Rate Sha3.shakeDomain (rho.toList ++ [j, i]) =
      Sha3.keccakF1600Spec (sampleNTTInitLanes rho j i) := by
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
    rw [Sha3.lane, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hk]
  rw [hlane0, UInt64.zero_xor, show Sha3.shake128Rate / 8 = 21 from rfl, Nat.zero_add]
  rcases (by omega : k < 4 ∨ k = 4 ∨ k = 20 ∨ (k < 21 ∧ ¬k < 4 ∧ k ≠ 4 ∧ k ≠ 20) ∨ ¬k < 21) with
    hk4 | rfl | rfl | ⟨hk21, hnk4, hne4, hne20⟩ | hge21
  · rw [ite_eq_left (by omega), ite_eq_left hk4, le64OfRho_eq_le64OfBytes, Sha3.le64OfBytes,
      Sha3.le64OfBytes]
    have hg :
      ∀ b,
        b < 8 →
          (Sha3.padTail (rho.toList ++ [j, i]) Sha3.shake128Rate Sha3.shakeDomain).getD (k * 8 + b)
              0 =
            rho.toList.getD (8 * k + b) 0 :=
      fun b _ => by
      rw [padTail_sampleNTT_getD, ite_eq_left (show k * 8 + b < 32 by omega), Nat.mul_comm]
    dsimp only
    simp only [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega), hg 4 (by omega),
      hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left rfl, Sha3.le64OfBytes]
    dsimp only
    simp only [padTail_sampleNTT_getD, seedBytes, Sha3.shake128Rate, Sha3.shakeDomain,
      shakePadFinalByte]
    simp
  · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl, Sha3.le64OfBytes]
    dsimp only
    simp only [padTail_sampleNTT_getD, seedBytes, Sha3.shake128Rate, Sha3.shakeDomain,
      shakePadFinalByte]
    simp
  · rw [ite_eq_left hk21, ite_eq_right hnk4, ite_eq_right hne4, ite_eq_right hne20,
      Sha3.le64OfBytes]
    have hg :
      ∀ b,
        b < 8 →
          (Sha3.padTail (rho.toList ++ [j, i]) Sha3.shake128Rate Sha3.shakeDomain).getD (k * 8 + b)
              0 =
            0 :=
      fun b _ => by
      rw [padTail_sampleNTT_getD]
      unfold seedBytes Sha3.shake128Rate
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    rw [hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega), hg 4 (by omega),
      hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]
    rfl
  · rw [ite_eq_right hge21, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- Helper for `toByteMask` extraction of byte `b` from lane `w` matching `Sha3.stateByte`. -/
public theorem stateByte_eq_mask {st : Vector UInt64 25} {w b : Nat} {out : UInt8} (hw : w < 21)
    (hb : b < 8) (hout : out.toNat = ((st[w]'(by omega) >>> UInt64.ofNat (8 * b)) &&& 0xFF).toNat) :
    out = Sha3.stateByte st.toList (8 * w + b) := by
  apply UInt8.toNat_inj.mp
  unfold Sha3.stateByte Sha3.lane
  have hwlt : w < st.toList.length := by
    rw [Vector.length_toList]
    omega
  rw [show (8 * w + b) / 8 = w by omega, show (8 * w + b) % 8 = b by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwlt, Option.getD_some,
    Vector.getElem_toList, Nat.mul_comm b 8]
  rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (and_ff_lt _), hout]

/-! ## K-PKE domain predicates and vector helpers -/

/-- Every polynomial in a 3-element module vector is reduced modulo `q`. -/
@[expose]
public def PolyVecBound (v : Vector (Poly Secrecy.secret) 3) : Prop :=
  ∀ r (hr : r < 3), PolyBound v[r]

/-- Extract the pure `Nat` coefficient vectors of a 3-polynomial module vector. -/
@[expose]
public def polyVecCoeffs (v : Vector (Poly Secrecy.secret) 3) : Vector (Vector Nat 256) 3 :=
  Vector.ofFn fun i => polyCoeffs v[i]

/-- Rewrite a 3-element `List.range 3` flatten indexed by `v[j]!` into `List.finRange 3` indexed by `(polyVecCoeffs v)[i.val]`. -/
public theorem flatten_range3_polyVec {α : Type} (v : Vector (Poly Secrecy.secret) 3)
    (F : Nat → Vector Nat 256 → List α) :
    ((List.range 3).map fun j => F j (polyCoeffs v[j]!)).flatten =
      ((List.finRange 3).map fun (i : Fin 3) => F i.val (polyVecCoeffs v)[i.val]).flatten := by
  simp only [show List.range 3 = [0, 1, 2] from rfl, show List.finRange 3 = [0, 1, 2] from rfl,
    List.map_cons, List.map_nil, polyVecCoeffs, Vector.getElem_ofFn, getElem!_pos v 0 (by decide),
    getElem!_pos v 1 (by decide), getElem!_pos v 2 (by decide)]
  rfl

/-- Folding over `List.range 3` equals folding over `List.finRange 3`. -/
public theorem foldl_range3_eq_finRange3 {α : Type _} (f : α → Nat → α) (init : α) :
    (List.range 3).foldl f init =
      (List.finRange 3).foldl (fun a (i : Fin 3) => f a i.val) init := by
  rw [show List.range 3 = [0, 1, 2] from rfl,
    show List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] by decide]
  rfl

/-- Reassembling a list from a prefix `take off = pref` and a suffix write with `l0.length ≤ k` yields `pref ++ suff`. -/
public theorem list_pack_suffix {α : Type _} {off k : Nat} {l0 l1 pref suff : List α}
    (hpref : l0.take off = pref) (hset : l1 = l0.take off ++ suff ++ l0.drop k)
    (hk : l0.length ≤ k) : l1 = pref ++ suff := by
  rw [hset, hpref, List.drop_of_length_le hk, List.append_nil]

end Millipede.Lib.Crypto.MlKem
