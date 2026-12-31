module
public import Millipede.Meta
public import Millipede.Lib.Crypto.MlKemNtt
public import Millipede.Lib.Crypto.MlKemSpec
public import Millipede.Lib.Crypto.Sha3
import Millipede.Lib.Proof

open Millipede
open Millipede.Lib.Crypto.MlKem
set_option experimental.vcgen true
set_option mp.constantTime true

/-!
# Constant-time FIPS 203 ML-KEM-768

Self-contained constant-time ML-KEM-768 implementation in Millipede:
- FIPS 202 SHA3-256, SHA3-512, SHAKE128, and SHAKE256 via `Millipede.Lib.Crypto.Sha3`
- Constant-time `Compress_d`, `Decompress_d`, `ByteEncode_d`, `ByteDecode_d`, `SamplePolyCBD_2`, and public `SampleNTT`
- K-PKE (`KeyGen`, `Encrypt`, `Decrypt`) and ML-KEM-768 (`KeyGen_internal`, `Encaps_internal`, `Decaps_internal`)
  with public key modulus validation, decapsulation key hash verification, and branchless implicit rejection.

Pure FIPS 203 specifications and algebraic/bit-packing proof helpers live in
`Millipede.Lib.Crypto.MlKemSpec`.
-/

namespace Millipede.Lib.Crypto.MlKem

-- Secrecy label variable for constant-time polymorphic helpers.
variable {ℓ : Secrecy}

/-! ## Byte-slice primitives -/

set_option mp.autoProve false in
-- Truncate the low 8 bits of a 64-bit word without triggering overflow VCs.
mp def inline toByteMask (w : Labeled ℓ UInt64) ensures result = (w &&& 0xFF) : Labeled ℓ UInt8 :=
  (w &&& 0xFF).toUInt8

mp prove toByteMask by
  intro w
  mp_vcgen
  · simp only [toByteMask.Post]
    rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (and_ff_lt w)]
    rfl
  all_goals exfalso
  all_goals have := and_ff_lt w
  all_goals contradiction

/-- Two lists of length at most `k` that agree on their first `k` elements also agree on `m`. -/
private theorem list_take_of_ge {α : Type} {xs ys : List α} {k m : Nat} (hx : xs.length ≤ k)
    (hy : ys.length ≤ k) (hinv : xs.take k = ys.take k) : xs.take m = ys.take m := by
  rw [list_eq_of_take_eq hx hy hinv]

set_option mp.autoProve false in
-- Copy bytes between same-length slices (`≤ 2048` bytes).
mp def copySlice (dst : &mut [Labeled ℓ UInt8]) (src : &[Labeled ℓ UInt8]) requires
  src.len = dst.len ∧ dst.len ≤ 2048 ensures dst'.toList = src.toList : Unit := do
  for i in 0...<min dst.len 2048
      invariant pref _ => dst'.toList.take pref.length = src.toList.take pref.length do
    dst[i] := src[i]

mp prove copySlice by
  mp_vcgen
  all_goals
    try simp only [copySlice.Pre, copySlice.Post, Slice.len, decide_eq_true_eq, Nat.zero_add] at *
  mp_case obligation => mp_arith
  mp_case loop_entry.i => simp [List.take_zero]
  mp_case loop_step.i.then =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    exact
      list_take_of_ge (Nat.le_trans (Nat.le_of_eq Vector.length_toList) (by omega)) (by omega) hinv
  mp_case loop_step.i.else =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    simp only [List.length_append, List.length_singleton]
    exact Millipede.Lib.Proof.slice_copy_step ⟨by omega, by omega, rfl, hinv⟩
  mp_case loop_exit =>
    rw [length_range_usize] at hinv
    exact
      list_eq_of_take_eq (Nat.le_trans (Nat.le_of_eq Vector.length_toList) (by omega)) (by omega)
        hinv

set_option mp.autoProve false in
-- Promote public slice bytes into a secret slice (`≤ 2048` bytes).
mp def widenSlice (dst : &mut [Secret UInt8]) (src : &[UInt8]) requires
  src.len = dst.len ∧ dst.len ≤ 2048 ensures dst'.toList = src.toList : Unit := do
  for i in 0...<min dst.len 2048
      invariant pref _ => dst'.toList.take pref.length = src.toList.take pref.length do
    let s : Secret UInt8 := src[i]
    dst[i] := s

mp prove widenSlice by
  mp_vcgen
  all_goals
    try simp only [widenSlice.Pre, widenSlice.Post, Slice.len, decide_eq_true_eq, Nat.zero_add] at *
  mp_case obligation => mp_arith
  mp_case loop_entry.i => simp [List.take_zero]
  mp_case loop_step.i.then =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    exact
      list_take_of_ge (Nat.le_trans (Nat.le_of_eq Vector.length_toList) (by omega)) (by omega) hinv
  mp_case loop_step.i.else =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    simp only [List.length_append, List.length_singleton]
    exact Millipede.Lib.Proof.slice_copy_step ⟨by omega, by omega, rfl, hinv⟩
  mp_case loop_exit =>
    rw [length_range_usize] at hinv
    exact
      list_eq_of_take_eq (Nat.le_trans (Nat.le_of_eq Vector.length_toList) (by omega)) (by omega)
        hinv

set_option mp.autoProve false in
-- Declassify secret bytes into a public output slice (ciphertext or public key per FIPS 203).
mp def declassifySlice (dst : &mut [UInt8]) (src : &[Secret UInt8]) requires
  src.len = dst.len ∧ dst.len ≤ 2048 ensures dst'.toList = src.toList : Unit := do
  for i in 0...<min dst.len 2048
      invariant pref _ => dst'.toList.take pref.length = src.toList.take pref.length do
    dst[i] := declassify (src[i])

mp prove declassifySlice by
  mp_vcgen
  all_goals
    try
      simp only [declassifySlice.Pre, declassifySlice.Post, Slice.len, decide_eq_true_eq,
        Nat.zero_add] at *
  mp_case obligation => mp_arith
  mp_case loop_entry.i => simp [List.take_zero]
  mp_case loop_step.i.then =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    exact
      list_take_of_ge (Nat.le_trans (Nat.le_of_eq Vector.length_toList) (by omega)) (by omega) hinv
  mp_case loop_step.i.else =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    simp only [List.length_append, List.length_singleton]
    exact Millipede.Lib.Proof.slice_copy_step ⟨by omega, by omega, rfl, hinv⟩
  mp_case loop_exit =>
    rw [length_range_usize] at hinv
    exact
      list_eq_of_take_eq (Nat.le_trans (Nat.le_of_eq Vector.length_toList) (by omega)) (by omega)
        hinv

/-! ## Zero-initialized buffer allocators -/

set_option maxRecDepth 16384 in
set_option mp.autoProve false in
-- Allocate a zeroed 128-byte secret buffer for 4-bit compressed ciphertext blocks.
private mp def zeroSec128 (_u : Unit) ensures True : Arr (Secret UInt8) poly4Bytes := do
  let a : Arr (Secret UInt8) poly4Bytes := .replicate _ 0
  return a

set_option maxRecDepth 16384 in
mp prove zeroSec128 by
  mp_vcgen
  all_goals
    first
    | trivial
    | simp [zeroSec128.Post]

set_option maxRecDepth 32768 in
set_option mp.autoProve false in
-- Allocate a zeroed 320-byte secret buffer for 10-bit compressed polynomial blocks.
private mp def zeroSec320 (_u : Unit) ensures True : Arr (Secret UInt8) poly10Bytes := do
  let a : Arr (Secret UInt8) poly10Bytes := .replicate _ 0
  return a

set_option maxRecDepth 32768 in
mp prove zeroSec320 by
  mp_vcgen
  all_goals
    first
    | trivial
    | simp [zeroSec320.Post]

set_option maxRecDepth 32768 in
set_option mp.autoProve false in
-- Allocate a zeroed 384-byte secret buffer for 12-bit encoded polynomial blocks.
private mp def zeroSec384 (_u : Unit) ensures True : Arr (Secret UInt8) poly12Bytes := do
  let a : Arr (Secret UInt8) poly12Bytes := .replicate _ 0
  return a

set_option maxRecDepth 32768 in
mp prove zeroSec384 by
  mp_vcgen
  all_goals
    first
    | trivial
    | simp [zeroSec384.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1088-byte secret ciphertext buffer.
private mp def zeroSec1088 (_u : Unit) ensures True : Arr (Secret UInt8) ctBytes := do
  let a : Arr (Secret UInt8) ctBytes := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroSec1088 by
  mp_vcgen
  all_goals
    first
    | trivial
    | simp [zeroSec1088.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1152-byte secret K-PKE decryption-key buffer.
private mp def zeroSec1152 (_u : Unit) ensures True : Arr (Secret UInt8) dkPkeBytes := do
  let a : Arr (Secret UInt8) dkPkeBytes := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroSec1152 by
  mp_vcgen
  all_goals
    first
    | trivial
    | simp [zeroSec1152.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1153-byte buffer (strictly larger than `seedBytes + 1120` so slicing never hits full length).
private mp def zeroLab1153 (_u : Unit) ensures True : Arr (Labeled ℓ UInt8) 1153 := do
  let a : Arr (Labeled ℓ UInt8) 1153 := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroLab1153 by
  mp_vcgen
  all_goals
    first
    | trivial
    | simp [zeroLab1153.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1184-byte public encapsulation-key buffer.
private mp def zeroPub1184 (_u : Unit) ensures True : Arr UInt8 ekBytes := do
  let a : Arr UInt8 ekBytes := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroPub1184 by
  mp_vcgen
  all_goals
    first
    | trivial
    | simp [zeroPub1184.Post]

/-! ## FIPS 202 wrappers via `Millipede.Lib.Crypto.Sha3` -/

/-- Rewrite the written slice `b` inside a slice-update equation using `b = x` and `x = y`. -/
private theorem list_slice_write_eq {a b x y p s : List UInt8} (hcp : b = x) (hy : x = y)
    (hset : a = p ++ b ++ s) : a = p ++ y ++ s := by rw [hset, hcp, hy]

/-- Writing `in1` of length 32 at `0..32` then `in2` at `32..32 + in2.length` sets the prefix to `in1 ++ in2`. -/
private theorem concat_two_buf {l0 l1 l2 in1 in2 : List UInt8} (hlen1 : in1.length = 32)
    (hl1 : l1 = l0.take 0 ++ in1 ++ l0.drop 32)
    (hl2 : l2 = l1.take 32 ++ in2 ++ l1.drop (32 + (32 + in2.length - 32))) :
    List.take (32 + in2.length) l2 = in1 ++ in2 := by
  simp only [show 32 + in2.length - 32 = in2.length by omega] at hl2
  rw [← hlen1] at hl1 hl2 ⊢
  exact list_take_concat_two hl1 hl2

/-- Chain a slice-prefix hash identity onto `Sha3.sha3_512Spec`. -/
private theorem sha3_two_finish {out x l2 in1 in2 : List UInt8}
    (hres : List.take (32 + in2.length) l2 = in1 ++ in2) (hout : out = Sha3.sha3_512Spec x)
    (hx : x = List.take (32 + in2.length) l2) : out = Sha3.sha3_512Spec (in1 ++ in2) := by
  rw [hout, hx, hres]

/-- Chain a slice-prefix XOF identity onto `Sha3.shake256Spec`. -/
private theorem shake_two_finish {a b x y l2 in1 in2 : List UInt8}
    (hres : List.take (32 + in2.length) l2 = in1 ++ in2) (hsh : b = Sha3.shake256Spec x y.length)
    (ha : a = b) (hx : x = List.take (32 + in2.length) l2) :
    a = Sha3.shake256Spec (in1 ++ in2) y.length := by rw [ha, hsh, hx, hres]

-- Two-part SHA3-512 hash (`G` in FIPS 203).
set_option maxRecDepth 16384 in
set_option mp.autoProve false in
mp def sha3_512Two (in1 in2 : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) 64) requires
  in1.len = seedBytes ∧ in2.len ≤ 64 ensures
  out'.toList = Sha3.sha3_512Spec (in1.toList ++ in2.toList) : Unit := do
  let mut buf : Arr (Labeled ℓ UInt8) 128 := .replicate _ 0
  copySlice (&mut buf[0...<seedBytes]) in1
  copySlice (&mut buf[seedBytes...<seedBytes + in2.len]) in2
  Sha3.sha3_512 (&buf[0...<seedBytes + in2.len]) (&mut out)

set_option maxRecDepth 16384 in
mp prove sha3_512Two by
  mp_vcgen
  all_goals
    try
      simp only [sha3_512Two.Pre, sha3_512Two.Post, copySlice.Pre, copySlice.Post,
        Sha3.sha3_512.Pre, Sha3.sha3_512.Post, Slice.len, Slice.toList_ofVector,
        Slice.toList_toVector, Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize,
        sizeMax, Nat.zero_add, Nat.sub_zero, List.drop_zero, true_and, and_true, if_true] at *
  all_goals
    repeat
      (first
        | rw [if_pos (by omega)] at *
        | rw [if_neg (by omega)] at *)
  mp_case post =>
    first
    | omega
    | ( simp only [*, List.length_take, List.length_drop, List.length_append, Vector.length_toList]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( have h1 := list_slice_write_eq h_copySlice (y := in1.toList) (by assumption) (by assumption)
        have h2 :=
          list_slice_write_eq h_copySlice_2 (y := in2.toList) (by assumption) (by assumption)
        exact sha3_two_finish (concat_two_buf h_pre.1 h1 h2) h_sha3_512 (by assumption))
  all_goals
    try simp only [*, List.length_take, List.length_drop, List.length_append, Vector.length_toList]
    first
    | trivial
    | omega
    | (constructor <;> omega)

-- Two-part SHAKE256 output up to 136 bytes (`J` and `PRF_2` in FIPS 203).
set_option mp.autoProve false in
mp def shake256Two (in1 in2 : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8]) requires
  in1.len = seedBytes ∧ in2.len ≤ 1120 ∧ out.len ≤ 136 ensures
  out'.toList = Sha3.shake256Spec (in1.toList ++ in2.toList) out.len : Unit := do
  let mut buf := zeroLab1153 ()
  copySlice (&mut buf[0...<seedBytes]) in1
  copySlice (&mut buf[seedBytes...<seedBytes + in2.len]) in2
  Sha3.shake256 (&buf[0...<seedBytes + in2.len]) out

mp prove shake256Two by
  mp_vcgen
  all_goals
    try
      simp only [shake256Two.Pre, shake256Two.Post, copySlice.Pre, copySlice.Post,
        Sha3.shake256.Pre, Sha3.shake256.Post, zeroLab1153.Pre, Slice.len, Slice.toList_ofVector,
        Slice.toList_toVector, Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize,
        sizeMax, Nat.zero_add, Nat.sub_zero, List.drop_zero, true_and, and_true, if_true] at *
  all_goals
    repeat
      (first
        | rw [if_pos (by omega)] at *
        | rw [if_neg (by omega)] at *)
  mp_case post =>
    first
    | omega
    | ( simp only [*, List.length_take, List.length_drop, List.length_append, Vector.length_toList]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( have h1 := list_slice_write_eq h_copySlice (y := in1.toList) (by assumption) (by assumption)
        have h2 :=
          list_slice_write_eq h_copySlice_2 (y := in2.toList) (by assumption) (by assumption)
        have hf :=
          shake_two_finish (concat_two_buf h_pre.1 h1 h2) h_shake256 (by assumption) (by assumption)
        rw [hf]
        simp only [*, Slice.len, Slice.toVector])
  all_goals
    try simp only [*, List.length_take, List.length_drop, List.length_append, Vector.length_toList]
    first
    | trivial
    | omega
    | (constructor <;> omega)

/-! ## Compression, decompression, and serialization -/

set_option mp.autoProve false in
-- Constant-time FIPS 203 `Compress_d` via exact Barrett division for `d ∈ {1, 4, 10, 12}`.
public mp def inline compressD (d : UInt64) (x : Labeled ℓ UInt64) requires
  (d = 1 ∨ d = 4 ∨ d = 10 ∨ d = 12) ∧ x < q ensures result < 2 ^ d ∧ result = compressSpec d x :
  Labeled ℓ UInt64 := ((((x <<< d) +% 1664) *% 5160670) >>> 34) &&& ((1 <<< d) -% 1)

mp prove compressD by
  intro d x
  vcgen [compressD]
  all_goals simp only [compressD.Pre, compressD.Post, Scalar.toNat] at *
  · rcases ‹(_ = _ ∨ _) ∧ _› with ⟨hd, hx⟩
    have h12 : d.toNat ≤ 12 := by rcases hd with h | h | h | h <;> omega
    exact toNat_compressD d x h12 hx
  all_goals
    exfalso
    have h34 : (34 : UInt64).toNat = 34 := rfl
    rcases ‹(_ = _ ∨ _) ∧ _› with ⟨hd, _⟩
    rcases hd with h | h | h | h <;> omega

set_option mp.autoProve false in
-- Constant-time FIPS 203 `Decompress_d` for `1 ≤ d ≤ 12`.
public mp def inline decompressD (d : UInt64) (y : Labeled ℓ UInt64) requires
  1 ≤ d ∧ d ≤ 12 ∧ y < 2 ^ d ensures result < q ∧ result = decompressSpec d y : Labeled ℓ UInt64 :=
  (y *% qU64 +% (1 <<< (d -% 1))) >>> d

mp prove decompressD by
  intro d y
  vcgen [decompressD]
  all_goals simp only [decompressD.Pre, decompressD.Post, Scalar.toNat] at *
  · rcases ‹1 ≤ d.toNat ∧ _› with ⟨hd1, hd12, hy⟩
    exact toNat_decompressD d y hd1 hd12 hy
  all_goals
    exfalso
    rcases ‹1 ≤ d.toNat ∧ _› with ⟨hd1, _, _⟩
    have h1led : (1 : UInt64) ≤ d :=
      UInt64.le_iff_toNat_le.mpr
        (by
          rw [show (1 : UInt64).toNat = 1 from rfl]
          exact hd1)
    have hdm1 : (d - 1 : UInt64).toNat = d.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ h1led, show (1 : UInt64).toNat = 1 from rfl]
    omega

set_option mp.autoProve false in
-- Fill a polynomial with zeros (`PolyBound` and `zeroPolySpec` postcondition).
mp def zeroPoly (f : &mut Poly ℓ) ensures PolyBound f' ∧ polyCoeffs f' = zeroPolySpec : Unit := do
  for k in 0...<256
      invariant pref _ => ∀ m (hm : m < 256), m < pref.length → f'[m].toNat < q ∧ f'[m].toNat = 0 do
    f[k] := 0

mp prove zeroPoly by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 256) (by with_reducible assumption)
  all_goals try simp only [Scalar.bound_usize, sizeMax, id_eq] at *
  mp_case obligation =>
    exfalso
    omega
  mp_case loop_entry.k =>
    simp only [List.length_nil] at *
    omega
  mp_case loop_step.k =>
    intro m hm hlt
    simp only [Vector.getElem_set, List.length_append, List.length_singleton] at *
    split
    · simp
    · exact hinv m hm (by omega)
  mp_case loop_exit.k =>
    simp only [zeroPoly.Post, PolyBound, length_range_usize] at *
    refine ⟨fun m hm => (hinv m hm (by omega)).1, polyCoeffs_eq_of_forall _ _ fun m hm => ?_⟩
    simp only [zeroPolySpec, Vector.getElem_replicate]
    exact (hinv m hm (by omega)).2
  all_goals exfalso
  all_goals omega

set_option mp.autoProve false in
-- Encode a polynomial in 12-bit form (`ByteEncode_12`).
public mp def byteEncode12 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8]) requires
  out.len == poly12Bytes ensures out'.toList = byteEncode12Spec (polyCoeffs f) : Unit := do
  for i in 0...<128
      invariant pref _ =>
      out'.toList.length = poly12Bytes ∧
        ∀ k (_hk : k < 3 * pref.length), out'.toList[k]? = (byteEncode12Spec (polyCoeffs f))[k]? do
    let t0 := f[2 * i]
    let t1 := f[2 * i + 1]
    out[3 * i] := toByteMask t0
    out[3 * i + 1] := toByteMask (((t0 >>> 8) &&& 0x0F) ||| ((t1 &&& 0x0F) <<< 4))
    out[3 * i + 2] := toByteMask (t1 >>> 4)

mp prove byteEncode12 by
  mp_vcgen
  mp_case obligation => mp_arith [byteEncode12.Pre]
  mp_case loop_entry.i =>
    simp only [byteEncode12.Pre, Slice.len, beq_iff_eq] at h_pre
    exact ⟨by simp only [Vector.length_toList, h_pre], fun _ hk => by simp at hk⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 128) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    rcases hinv with ⟨hlen, hinv⟩
    simp only [Vector.toList_set, List.length_set, List.length_append, List.length_singleton,
      Nat.zero_add, toByteMask.Post] at *
    refine ⟨hlen, fun k hk => ?_⟩
    have h384 : poly12Bytes = 384 := rfl
    have hmk :
      ∀ (r : UInt8) (m x : Nat),
        r.toNat = x &&& 255 →
          (byteEncode12Spec (polyCoeffs f))[m]? = some (UInt8.ofNat (x &&& 255)) →
          some r = (byteEncode12Spec (polyCoeffs f))[m]? :=
      fun r m x hr hs => by
      have hlt : x &&& 255 < 256 := by
        rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by decide)
      rw [hs]
      exact
        congrArg some (UInt8.toNat_inj.mp (by rw [hr, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]))
    simp only [List.getElem?_set, List.length_set, hlen]
    rcases
      (by omega :
        k < 3 * pref.length ∨
          k = 3 * pref.length ∨ k = 3 * pref.length + 1 ∨ k = 3 * pref.length + 2) with
      hlt0 | rfl | rfl | rfl
    · simp only [show ¬3 * pref.length + 2 = k by omega, show ¬3 * pref.length + 1 = k by omega,
        show ¬3 * pref.length = k by omega, ↓reduceIte]
      exact hinv k hlt0
    all_goals
      simp only [show ¬3 * pref.length + 2 = 3 * pref.length by omega,
        show ¬3 * pref.length + 1 = 3 * pref.length by omega,
        show ¬3 * pref.length + 2 = 3 * pref.length + 1 by omega, ↓reduceIte,
        show 3 * pref.length < 384 by omega, show 3 * pref.length + 1 < 384 by omega,
        show 3 * pref.length + 2 < 384 by omega]
      first
      | refine hmk _ _ _ h_toByteMask ?_
      | refine hmk _ _ _ h_toByteMask_2 ?_
      | refine hmk _ _ _ h_toByteMask_3 ?_
      rw [byteEncode12Spec_getElem? _ _ (by omega)]
      simp only [polyCoeffs, Vector.getElem_map, show (3 * pref.length) / 3 = pref.length by omega,
        show (3 * pref.length + 1) / 3 = pref.length by omega,
        show (3 * pref.length + 2) / 3 = pref.length by omega,
        show (3 * pref.length) % 3 = 0 by omega, show (3 * pref.length + 1) % 3 = 1 by omega,
        show (3 * pref.length + 2) % 3 = 2 by omega, ← byteEncode12_byte0, ← byteEncode12_byte1,
        ← byteEncode12_byte2]
  mp_case loop_exit.i =>
    simp only [byteEncode12.Post, length_range_usize] at *
    exact list_eq_of_forall_getElem? hinv.1 (byteEncode12Spec_len _) hinv.2
  all_goals
    first
    | trivial
    | mp_arith [byteEncode12.Pre, toByteMask.Pre]

set_option mp.autoProve false in
-- Decode a 12-bit polynomial (`ByteDecode_12`), reducing modulo `q` cleanly via `condSubQ`.
public mp def byteDecode12 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ) requires
  inp.len == poly12Bytes ensures PolyBound f' ∧ polyCoeffs f' = byteDecode12Spec inp.toList :
  Unit := do
  zeroPoly (&mut f)
  for i in 0...<128
      invariant pref _ =>
      PolyBound f' ∧
        ∀ k (hk : k < 256), k < 2 * pref.length → f'[k].toNat = (byteDecode12Spec inp.toList)[k] do
    let b0 := inp[3 * i].toUInt64
    let b1 := inp[3 * i + 1].toUInt64
    let b2 := inp[3 * i + 2].toUInt64
    let t0 := b0 ||| ((b1 &&& 0x0F) <<< 8)
    let t1 := (b1 >>> 4) ||| (b2 <<< 4)
    f[2 * i] := condSubQ t0
    f[2 * i + 1] := condSubQ t1

mp prove byteDecode12 by
  mp_vcgen
  mp_case obligation => mp_arith [byteDecode12.Pre]
  mp_case loop_entry.i => exact ⟨h_zeroPoly.1, fun _ _ hlt => by simp at hlt⟩
  mp_case loop_exit.i =>
    simp only [byteDecode12.Post, length_range_usize] at *
    exact ⟨hinv.1, polyCoeffs_eq_of_forall _ _ fun k hk => hinv.2 k hk (by omega)⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 128) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try
      simp only [byteDecode12.Pre, Slice.len, beq_iff_eq, List.length_append, List.length_singleton,
        Nat.zero_add, condSubQ.Post] at *
    refine ⟨fun k hk => ?_, fun k hk hlt => ?_⟩
    · simp only [Vector.getElem_set]
      split <;>
        first
        | exact h_condSubQ_2.1
        |
          (split <;>
              first
              | exact h_condSubQ.1
              | exact hinv.1 k hk)
    · have hget : ∀ m (hm : m < inp.toList.length), inp.toList[m]? = some (inp.toVector[m]'hm) :=
        fun m hm => List.getElem?_eq_getElem hm
      simp only [Vector.getElem_set]
      rcases (by omega : k < 2 * pref.length ∨ k = 2 * pref.length ∨ k = 2 * pref.length + 1) with
        hlt0 | rfl | rfl
      · simp only [show ¬2 * pref.length + 1 = k by omega, show ¬2 * pref.length = k by omega,
          ↓reduceIte]
        exact hinv.2 k hk hlt0
      · simp only [show ¬2 * pref.length + 1 = 2 * pref.length by omega, ↓reduceIte]
        rw [h_condSubQ.2, u64_t0_eq, byteDecode12Spec_get _ _ hk]
        simp only [byteDecode12RawAt, show (2 * pref.length) / 2 = pref.length by omega,
          show ((2 * pref.length % 2) == 0) = true by simp [Nat.mul_mod_right], ite_true,
          hget (3 * pref.length) (by omega), hget (3 * pref.length + 1) (by omega),
          Option.getD_some]
      · simp only [↓reduceIte]
        rw [h_condSubQ_2.2, u64_t1_eq, byteDecode12Spec_get _ _ hk]
        simp only [byteDecode12RawAt, show (2 * pref.length + 1) / 2 = pref.length by omega,
          show ((2 * pref.length + 1) % 2 == 0) = false by simp [Nat.add_mod], Bool.false_eq_true,
          ite_false, hget (3 * pref.length + 1) (by omega), hget (3 * pref.length + 2) (by omega),
          Option.getD_some]
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.condSubQ =>
    have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    simp only [byteDecode12.Pre, condSubQ.Pre, Slice.len, beq_iff_eq, UInt64.reduceToNat,
      Nat.zero_add] at *
    first
    | ( rw [u64_t0_eq]
        have := UInt8.toNat_lt inp.toVector[3 * i]
        omega)
    | ( rw [u64_t1_eq]
        have := UInt8.toNat_lt inp.toVector[3 * i + 1]
        have := UInt8.toNat_lt inp.toVector[3 * i + 2]
        omega)
  all_goals
    first
    | trivial
    | mp_arith [zeroPoly.Pre]

/-- Witnessing one index `j < 256` with `f j ≥ q` falsifies the `List.range 256` modulus check. -/
private theorem all_range256_false_of_ge {f : Nat → Nat} {j : Nat} (hj : j < 256) (hge : q ≤ f j) :
    ((List.range 256).all fun k => decide (f k < q)) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h j hj
  omega

set_option mp.autoProve false in
-- Validate that all 256 12-bit coefficients of polynomial `polyIdx` in `ek` are `< q`.
private mp def checkPolyModulus (ek : &Arr UInt8 ekBytes) (polyIdx : usize) requires
  polyIdx < 3 ensures
  result =
    (List.range 256).all fun j =>
      decide (byteDecode12RawAt ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes) j < q) :
  Bool := do
  let base := poly12Bytes * polyIdx
  for i in 0...<128
      invariant pref _ =>
      (∀ b,
          result = some b →
            b = false ∧
              ((List.range 256).all fun j =>
                  decide
                    (byteDecode12RawAt ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes)
                        j <
                      q)) =
                false) ∧
        (result = none →
          ∀ j (_hj : j < 2 * pref.length),
            byteDecode12RawAt ((ek.toList.drop (poly12Bytes * polyIdx)).take poly12Bytes) j < q) do
    let b0 := ek[base + 3 * i].toUInt64
    let b1 := ek[base + 3 * i + 1].toUInt64
    let b2 := ek[base + 3 * i + 2].toUInt64
    let t0 := b0 ||| ((b1 &&& 0x0F) <<< 8)
    let t1 := (b1 >>> 4) ||| (b2 <<< 4)
    if qU64 ≤ t0 || qU64 ≤ t1 then
      return false
  return true

mp prove checkPolyModulus by
  mp_vcgen
  mp_case obligation => mp_arith [checkPolyModulus.Pre]
  mp_case loop_entry.i =>
    exact ⟨fun _ => rfl, (fun b h => by cases h), (fun _ j hj => by simp at hj)⟩
  mp_case loop_step.i.then.then =>
    have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    mp_step [checkPolyModulus.Pre]
    refine ⟨fun h => False.elim (h trivial), fun b hb => ?_, (fun h => by cases h)⟩
    cases hb
    refine ⟨rfl, all_range256_false_of_ge (j := 2 * i) (by omega) ?_⟩
    have hdec := (byteDecode12RawAt_ek ek polyIdx i (by omega) (by omega)).1
    have ht0 := u64_t0_eq ek[384 * polyIdx + 3 * i] ek[384 * polyIdx + 3 * i + 1]
    dsimp only [poly12Bytes, ekBytes, q] at hdec ⊢
    omega
  mp_case loop_step.i.else.then =>
    have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    mp_step [checkPolyModulus.Pre]
    refine ⟨fun h => False.elim (h trivial), fun b hb => ?_, (fun h => by cases h)⟩
    cases hb
    refine ⟨rfl, all_range256_false_of_ge (j := 2 * i + 1) (by omega) ?_⟩
    have hdec := (byteDecode12RawAt_ek ek polyIdx i (by omega) (by omega)).2
    have ht1 := u64_t1_eq ek[384 * polyIdx + 3 * i + 1] ek[384 * polyIdx + 3 * i + 2]
    dsimp only [poly12Bytes, ekBytes, q] at hdec ⊢
    omega
  mp_case loop_step.i.else.else =>
    have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    simp only [checkPolyModulus.Pre, mp_scalar, mp_state, UInt64.reduceToNat, List.length_append,
      List.length_singleton] at *
    refine ⟨(fun _ => by trivial), (fun _ h => by cases h), fun _ j hj => ?_⟩
    have hdec := byteDecode12RawAt_ek ek polyIdx i (by omega) (by omega)
    have ht0 := u64_t0_eq ek[384 * polyIdx + 3 * i] ek[384 * polyIdx + 3 * i + 1]
    have ht1 := u64_t1_eq ek[384 * polyIdx + 3 * i + 1] ek[384 * polyIdx + 3 * i + 2]
    dsimp only [poly12Bytes, ekBytes] at hdec
    rcases (by omega : j < 2 * pref.length ∨ j = 2 * pref.length ∨ j = 2 * pref.length + 1) with
      hjlt | rfl | rfl
    · exact hinv.2.2 (hinv.1 (by simp)) j hjlt
    · rw [show 2 * pref.length = 2 * i by omega, hdec.1, ← ht0]
      omega
    · rw [show 2 * pref.length + 1 = 2 * i + 1 by omega, hdec.2, ← ht1]
      omega
  mp_case loop_step.i.then.else => exact False.elim (‹¬true = true› rfl)
  mp_case loop_exit.i =>
    try simp only [checkPolyModulus.Post, length_range_usize] at *
    first
    | ( obtain ⟨rfl, hfalse⟩ := hinv.2.1 _ ‹result = some _›
        exact hfalse.symm)
    | ( symm
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
        exact hinv.2.2 (by trivial))
  all_goals mp_arith [checkPolyModulus.Pre]

set_option mp.autoProve false in
-- Validate the FIPS 203 public encapsulation key modulus check (`ek` coefficients `< q`).
public mp def checkEkModulus (ek : &Arr UInt8 ekBytes) ensures
  result = checkEkModulusSpec ek.toList : Bool := do
  if !checkPolyModulus (&ek) 0 then
    return false
  if !checkPolyModulus (&ek) 1 then
    return false
  return checkPolyModulus (&ek) 2

mp prove checkEkModulus by
  mp_vcgen
  all_goals
    try
      simp only [checkPolyModulus.Pre, checkPolyModulus.Post, checkEkModulus.Post,
        checkEkModulusSpec, show List.range 3 = [0, 1, 2] from rfl, List.all_cons, List.all_nil,
        Bool.and_true, decide_eq_true_eq, Scalar.bound_usize, sizeMax] at *
  all_goals
    first
    | omega
    |
      (simp_all only [Bool.not_eq_true', Bool.false_and, Bool.and_false, Bool.true_and,
          Bool.not_eq_false', Bool.and_self])

set_option mp.autoProve false in
-- Compress `f` (`d = 10`) and encode into 320 bytes (`ByteEncode_10 ∘ Compress_10`).
public mp def encodeCompress10 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8]) requires
  PolyBound f ∧ out.len == poly10Bytes ensures out'.toList = encodeCompress10Spec (polyCoeffs f) :
  Unit := do
  for i in 0...<64
      invariant pref _ =>
      out'.toList.length = poly10Bytes ∧
        ∀ k (_hk : k < 5 * pref.length),
          out'.toList[k]? = (encodeCompress10Spec (polyCoeffs f))[k]? do
    let c0 := compressD 10 (f[4 * i])
    let c1 := compressD 10 (f[4 * i + 1])
    let c2 := compressD 10 (f[4 * i + 2])
    let c3 := compressD 10 (f[4 * i + 3])
    out[5 * i] := toByteMask c0
    out[5 * i + 1] := toByteMask ((c0 >>> 8) ||| (c1 <<< 2))
    out[5 * i + 2] := toByteMask ((c1 >>> 6) ||| (c2 <<< 4))
    out[5 * i + 3] := toByteMask ((c2 >>> 4) ||| (c3 <<< 6))
    out[5 * i + 4] := toByteMask (c3 >>> 2)

mp prove encodeCompress10 by
  mp_vcgen
  mp_case obligation => mp_arith [encodeCompress10.Pre]
  mp_case loop_entry.i =>
    simp only [encodeCompress10.Pre, Slice.len, beq_iff_eq] at h_pre
    refine ⟨by simp only [Vector.length_toList, h_pre.2], fun k hk => ?_⟩
    simp only [List.length_nil] at hk
    omega
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 64) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    simp only [encodeCompress10.Pre, Slice.len, beq_iff_eq, compressD.Post, toByteMask.Post,
      UInt64.reduceToNat, List.length_append, List.length_singleton, Nat.zero_add] at *
    exact
      encodeCompress10_step_spec
        { f := f, out := out', i := pref.length, c0 := _, c1 := _, c2 := _, c3 := _, b0 := _,
          b1 := _, b2 := _, b3 := _, b4 := _ }
        ⟨show pref.length < 64 by omega, h_pre.2, h_compressD.2, h_compressD_2.2, h_compressD_3.2,
          h_compressD_4.2, h_toByteMask, h_toByteMask_2, h_toByteMask_3, h_toByteMask_4,
          h_toByteMask_5, hinv.2⟩
  mp_case loop_exit.i =>
    simp only [encodeCompress10.Post, length_range_usize] at *
    exact list_eq_of_forall_getElem? hinv.1 (encodeCompress10Spec_len _) hinv.2
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.compressD =>
    have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
    simp only [encodeCompress10.Pre, compressD.Pre] at *
    exact ⟨by decide, h_pre.1 _ (by omega)⟩
  all_goals
    first
    | trivial
    | mp_arith [encodeCompress10.Pre]

set_option mp.autoProve false in
-- Decode 320 bytes and decompress (`Decompress_10 ∘ ByteDecode_10`).
public mp def decodeDecompress10 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ) requires
  inp.len == poly10Bytes ensures PolyBound f' ∧ polyCoeffs f' = decodeDecompress10Spec inp.toList :
  Unit := do
  zeroPoly (&mut f)
  for i in 0...<64
      invariant pref _ =>
      PolyBound f' ∧
        (∀ k < 4 * pref.length, f'[k]!.toNat = (decodeDecompress10Spec inp.toList)[k]!) do
    let b0 := inp[5 * i].toUInt64
    let b1 := inp[5 * i + 1].toUInt64
    let b2 := inp[5 * i + 2].toUInt64
    let b3 := inp[5 * i + 3].toUInt64
    let b4 := inp[5 * i + 4].toUInt64
    let y0 := (b0 ||| (b1 <<< 8)) &&& 0x3FF
    let y1 := ((b1 >>> 2) ||| (b2 <<< 6)) &&& 0x3FF
    let y2 := ((b2 >>> 4) ||| (b3 <<< 4)) &&& 0x3FF
    let y3 := ((b3 >>> 6) ||| (b4 <<< 2)) &&& 0x3FF
    f[4 * i] := decompressD 10 y0
    f[4 * i + 1] := decompressD 10 y1
    f[4 * i + 2] := decompressD 10 y2
    f[4 * i + 3] := decompressD 10 y3

mp prove decodeDecompress10 by
  mp_vcgen
  mp_case obligation => mp_arith [decodeDecompress10.Pre]
  mp_case pre.Millipede.Lib.Crypto.MlKem.decompressD => exact ⟨by decide, by decide, and_0x3ff_lt _⟩
  mp_case loop_entry.i => exact ⟨h_zeroPoly.1, fun k hk => by simp at hk⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 64) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    simp only [decodeDecompress10.Pre, Slice.len, beq_iff_eq, decompressD.Post, UInt64.reduceToNat,
      List.length_append, List.length_singleton, Nat.zero_add] at *
    exact
      decodeDecompress10_step_spec
        { inp := inp.toVector, f := f', i := pref.length, r0 := _, r1 := _, r2 := _, r3 := _ }
        ⟨show pref.length < 64 by omega, h_pre, hinv.1, hinv.2, h_decompressD.1, h_decompressD_2.1,
          h_decompressD_3.1, h_decompressD_4.1, h_decompressD.2, h_decompressD_2.2,
          h_decompressD_3.2, h_decompressD_4.2⟩
  mp_case loop_exit.i =>
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    have hlen : ({ lo := 0, hi := 64 } : Range Nat).toList.length = 64 := length_range_usize 64
    refine ⟨hpb_f, Vector.ext fun k hk => ?_⟩
    have hk_len := hinv_k k (by omega)
    rw [getElem!_pos f' k hk, getElem!_pos (decodeDecompress10Spec inp.toList) k hk] at hk_len
    rw [getElem_polyCoeffs _ k hk]
    exact hk_len
  all_goals
    first
    | trivial
    | exact h_zeroPoly.1
    | mp_arith [decodeDecompress10.Pre]

set_option mp.autoProve false in
-- Compress `f` (`d = 4`) and encode into 128 bytes (`ByteEncode_4 ∘ Compress_4`).
public mp def encodeCompress4 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8]) requires
  PolyBound f ∧ out.len == poly4Bytes ensures out'.toList = encodeCompress4Spec (polyCoeffs f) :
  Unit := do
  for i in 0...<poly4Bytes
      invariant pref _ =>
      out'.toList.length = poly4Bytes ∧
        ∀ k (_hk : k < pref.length), out'.toList[k]? = (encodeCompress4Spec (polyCoeffs f))[k]? do
    let c0 := compressD 4 (f[2 * i])
    let c1 := compressD 4 (f[2 * i + 1])
    out[i] := toByteMask (c0 ||| (c1 <<< 4))

mp prove encodeCompress4 by
  mp_vcgen
  mp_case obligation => mp_arith [encodeCompress4.Pre]
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.compressD =>
    have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    simp only [encodeCompress4.Pre, compressD.Pre] at *
    exact ⟨by decide, h_pre.1 _ (by omega)⟩
  mp_case loop_entry.i =>
    simp only [encodeCompress4.Pre, Slice.len, beq_iff_eq] at h_pre
    exact ⟨by simp only [Vector.length_toList, h_pre.2], fun _ hk => by simp at hk⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 128) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    rcases hinv with ⟨hlen', hinv⟩
    simp only [Vector.toList_set, List.length_set, List.length_append, List.length_singleton,
      Nat.zero_add, compressD.Post, toByteMask.Post, UInt64.reduceToNat] at *
    refine ⟨hlen', fun k hk => ?_⟩
    have hc0_lt : compressSpec 4 f[2 * pref.length].toNat < 16 := compressSpec_lt 4 _
    have hc1_lt : compressSpec 4 f[2 * pref.length + 1].toNat < 16 := compressSpec_lt 4 _
    have htoU64 : ∀ {c : UInt64} {v : Nat}, v < 16 → c.toNat = v → c = UInt64.ofNat v :=
      fun hv hc =>
      UInt64.toNat_inj.mp (hc.trans (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))
    have hc0_eq := htoU64 hc0_lt h_compressD.2
    have hc1_eq := htoU64 hc1_lt h_compressD_2.2
    simp only [List.getElem?_set]
    split
    · subst_vars
      have h128 : poly4Bytes = 128 := rfl
      rw [if_pos (by omega), encodeCompress4Spec, List.getElem?_ofFn, dite_eq_left (by omega)]
      simp only [getElem_polyCoeffs]
      congr 1
      apply UInt8.toNat_inj.mp
      rw [h_toByteMask, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, ←
        UInt8.toNat_ofNat']
      exact congrArg UInt8.toNat (encodeCompress4_byte _ _ hc0_lt hc1_lt).symm
    · exact hinv k (by omega)
  mp_case loop_exit.i =>
    simp only [encodeCompress4.Post, length_range_usize] at *
    exact
      list_eq_of_forall_getElem? hinv.1 (by simp only [encodeCompress4Spec, List.length_ofFn])
        hinv.2
  all_goals
    first
    | trivial
    | mp_arith [encodeCompress4.Pre]

set_option mp.autoProve false in
-- Decode 128 bytes and decompress (`Decompress_4 ∘ ByteDecode_4`).
public mp def decodeDecompress4 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ) requires
  inp.len == poly4Bytes ensures PolyBound f' ∧ polyCoeffs f' = decodeDecompress4Spec inp.toList :
  Unit := do
  zeroPoly (&mut f)
  for i in 0...<poly4Bytes
      invariant pref _ =>
      PolyBound f' ∧
        (∀ k < 2 * pref.length, f'[k]!.toNat = (decodeDecompress4Spec inp.toList)[k]!) do
    let b := inp[i].toUInt64
    let y0 := b &&& 0x0F
    let y1 := b >>> 4
    f[2 * i] := decompressD 4 y0
    f[2 * i + 1] := decompressD 4 y1

mp prove decodeDecompress4 by
  mp_vcgen
  mp_case obligation => mp_arith [decodeDecompress4.Pre]
  mp_case decompressD =>
    first
    | exact ⟨by decide, by decide, u8_and_0x0f_lt _⟩
    | exact ⟨by decide, by decide, u8_shr4_lt _⟩
  mp_case loop_entry.i => exact ⟨h_zeroPoly.1, fun _ hk => by simp at hk⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 128) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try
      simp only [decodeDecompress4.Pre, Slice.len, beq_iff_eq, Scalar.toNat, Scalar.bound_usize,
        sizeMax, id_eq, UInt64.reduceToNat, List.length_append, List.length_singleton, Nat.zero_add,
        decompressD.Post] at *
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Vector.getElem_set]
      split <;> try exact h_decompressD_2.1
      split <;>
        first
        | exact h_decompressD.1
        | exact hpb_f k hk
    · have hk256 : k < 256 := by omega
      rw [getElem!_pos _ k hk256]
      simp only [Vector.getElem_set]
      by_cases hk_old : k < 2 * pref.length
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have h := hinv_k k hk_old
        rwa [getElem!_pos f' k hk256] at h
      · have hlen_inp : pref.length < inp.toList.length := by omega
        have hslice : inp.toVector[pref.length]'hlen_inp = inp.toList[pref.length]'hlen_inp :=
          (Vector.getElem_toList hlen_inp).symm
        rcases (by omega : k = 2 * pref.length ∨ k = 2 * pref.length + 1) with rfl | rfl
        · rw [ite_eq_right (by omega), ite_eq_left rfl, h_decompressD.2, hslice, u8_and_0x0f_eq,
            getElem!_pos (decodeDecompress4Spec inp.toList) _ hk256]
          simp only [decodeDecompress4Spec, Vector.getElem_ofFn,
            show 2 * pref.length / 2 = pref.length by omega, List.getElem?_eq_getElem hlen_inp,
            Option.getD_some, show ((2 * pref.length % 2) == 0) = true by simp [Nat.mul_mod_right],
            ite_true]
        · rw [ite_eq_left rfl, h_decompressD_2.2, hslice, u8_shr4_eq,
            getElem!_pos (decodeDecompress4Spec inp.toList) _ hk256]
          simp only [decodeDecompress4Spec, Vector.getElem_ofFn,
            show (2 * pref.length + 1) / 2 = pref.length by omega,
            List.getElem?_eq_getElem hlen_inp, Option.getD_some,
            show ((2 * pref.length + 1) % 2 == 0) = false by simp [Nat.add_mod], Bool.false_eq_true,
            ite_false]
  mp_case loop_exit.i =>
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    have hlen : ({ lo := 0, hi := 128 } : Range Nat).toList.length = 128 := length_range_usize 128
    refine ⟨hpb_f, Vector.ext fun k hk => ?_⟩
    rw [getElem_polyCoeffs _ k hk, ← getElem!_pos f' k hk, ←
      getElem!_pos (decodeDecompress4Spec inp.toList) k hk]
    exact hinv_k k (by omega)
  all_goals
    first
    | trivial
    | exact h_zeroPoly.1
    | assumption

set_option mp.autoProve false in
-- Compress 8 consecutive coefficients starting at `8 * byteIdx` into one byte.
private mp def encodeCompress1Byte (f : &Poly ℓ) (byteIdx : usize) requires
  PolyBound f ∧ byteIdx < seedBytes ensures
  result =
    (List.finRange 8).foldl
      (fun acc (j : Fin 8) =>
        acc ||| (compressSpec 1 (polyCoeffs f)[8 * byteIdx + j.val]! <<< j.val))
      0 :
  Labeled ℓ UInt8 := do
  let mut acc : Labeled ℓ UInt8 := 0
  for j in 0...<8
      invariant jpref acc' =>
      acc'.toNat =
          (List.range jpref.length).foldl
            (fun s k => s + compressSpec 1 f[8 * byteIdx + k]!.toNat * 2 ^ k) 0 ∧
        acc'.toNat < 2 ^ jpref.length do
    let bit := compressD 1 (f[8 * byteIdx + j])
    acc := acc ||| toByteMask (bit <<< j.toUInt64)
  return acc

mp prove encodeCompress1Byte by
  mp_vcgen
  mp_case obligation =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 8) ‹_›
    simp only [encodeCompress1Byte.Pre, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.toNat_ofNat'] at *
    omega
  mp_case loop_entry.j => exact ⟨by simp, by decide⟩
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.compressD =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 8) ‹_›
    simp only [encodeCompress1Byte.Pre, compressD.Pre, Scalar.toNat, Scalar.bound_usize, sizeMax,
      id_eq] at *
    exact ⟨by decide, h_pre.1 _ (by omega)⟩
  mp_case pre.Millipede.Lib.Crypto.MlKem.toByteMask => trivial
  mp_case loop_step.j =>
    rcases Range.split_usize (n := 8) ‹_› with ⟨rfl, hj_lt⟩
    obtain ⟨hacc_eq, hacc_lt⟩ := hinv
    simp only [encodeCompress1Byte.Pre, compressD.Post, toByteMask.Post,
      show UInt64.toNat 1 = 1 from rfl] at *
    have hbit_lt : compressSpec 1 f[8 * byteIdx + jpref.length].toNat < 2 := compressSpec_lt 1 _
    have hr_eq :
      ∀ (r' : UInt8) (b : UInt64),
        toByteMask.Post (b <<< UInt64.ofNat jpref.length) r' →
          b.toNat = compressSpec 1 f[8 * byteIdx + jpref.length].toNat →
          r' =
            UInt8.ofNat
              ((UInt64.ofNat (compressSpec 1 f[8 * byteIdx + jpref.length].toNat) <<<
                    UInt64.ofNat jpref.length).toNat %
                256) :=
      fun r' b hm hn => by
      have hb : b = UInt64.ofNat (compressSpec 1 f[8 * byteIdx + jpref.length].toNat) :=
        UInt64.toNat_inj.mp (hn.trans (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))
      subst hb
      exact
        UInt8.toNat_inj.mp
          (by
            rw [hm, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
              show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod])
    have hstep := encodeCompress1_step hacc_lt hbit_lt (by omega)
    rw [hr_eq _ _ h_toByteMask h_compressD.2]
    refine ⟨?_, by simpa [List.length_append, List.length_singleton] using hstep.2⟩
    simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rw [hstep.1, hacc_eq, getElem!_pos f (8 * byteIdx + jpref.length) (by omega)]
  mp_case
    loop_exit.j =>
    simp only [encodeCompress1Byte.Pre, encodeCompress1Byte.Post, length_range_usize] at *
    rw [hinv.1, ←
      list_finRange8_or_eq (fun m => compressSpec 1 f[8 * byteIdx + m]!.toNat)
        (fun _ _ => compressSpec_lt 1 _)]
    congr 2
    funext acc j
    rw [getElem!_pos (polyCoeffs f) (8 * byteIdx + j.val) (by omega), getElem_polyCoeffs,
      getElem!_pos f (8 * byteIdx + j.val) (by omega)]

set_option mp.autoProve false in
-- Compress `f` (`d = 1`) and encode into 32 message bytes (`ByteEncode_1 ∘ Compress_1`).
public mp def encodeCompress1 (f : &Poly ℓ) (out : &mut Arr (Labeled ℓ UInt8) seedBytes) requires
  PolyBound f ensures out'.toList = encodeCompress1Spec (polyCoeffs f) : Unit := do
  for i in 0...<seedBytes
      invariant pref _ =>
      ∀ k (_hk : k < pref.length), out'.toList[k]? = (encodeCompress1Spec (polyCoeffs f))[k]? do
    out[i] := encodeCompress1Byte (&f) i

mp prove encodeCompress1 by
  mp_vcgen
  mp_case obligation =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 32) ‹_›
    omega
  mp_case loop_entry.i => simp at *
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.encodeCompress1Byte =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 32) ‹_›
    simp only [encodeCompress1.Pre, encodeCompress1Byte.Pre, Scalar.bound_usize, sizeMax] at *
    exact ⟨h_pre, by omega, by omega⟩
  mp_case loop_step.i =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 32) ‹_›
    simp only [encodeCompress1Byte.Post, Vector.toList_set, List.length_append,
      List.length_singleton, List.getElem?_set, Vector.length_toList] at *
    intro k hk
    by_cases heq : pref.length = k
    · subst heq
      rw [if_pos rfl, if_pos (by omega), encodeCompress1Spec, List.getElem?_ofFn,
        dite_eq_left (by omega)]
      congr 1
      apply UInt8.toNat_inj.mp
      have hfold_eq :
        (List.finRange 8).foldl
            (fun acc (j : Fin 8) =>
              acc ||| compressSpec 1 (polyCoeffs f)[8 * pref.length + j.val] <<< j.val)
            0 =
          (List.finRange 8).foldl
            (fun acc (j : Fin 8) =>
              acc ||| compressSpec 1 (polyCoeffs f)[8 * pref.length + j.val]! <<< j.val)
            0 := by
        congr 2
        funext acc j
        rw [getElem!_pos (polyCoeffs f) (8 * pref.length + j.val) (by omega)]
      have hmod_lt :
        (List.finRange 8).foldl
            (fun acc (j : Fin 8) =>
              acc ||| compressSpec 1 (polyCoeffs f)[8 * pref.length + j.val]! <<< j.val)
            0 <
          256 := by
        rw [← h_encodeCompress1Byte]
        exact UInt8.toNat_lt _
      rw [h_encodeCompress1Byte, UInt8.toNat_ofNat', hfold_eq, Nat.mod_eq_of_lt hmod_lt]
    · rw [if_neg heq]
      exact hinv k (by omega)
  mp_case loop_exit.i =>
    simp only [encodeCompress1.Post, length_range_usize] at *
    exact list_eq_of_forall_getElem? (by simp) (by rw [encodeCompress1Spec, List.length_ofFn]) hinv

set_option mp.autoProve false in
-- Decode one message byte into 8 decompressed coefficients at `8 * byteIdx .. 8 * byteIdx + 7`.
private mp def decodeDecompress1Byte (b : Labeled ℓ UInt8) (byteIdx : usize)
  (f : &mut Poly ℓ) requires byteIdx < seedBytes ∧ PolyBound f ensures
  PolyBound f' ∧
    (∀ k < 8 * byteIdx, f'[k]! = f[k]!) ∧
    (∀ j < 8, f'[8 * byteIdx + j]!.toNat = decompressSpec 1 ((b >>> j) &&& 1)) :
  Unit := do
  let bw := b.toUInt64
  for j in 0...<8
      invariant jpref _ =>
      PolyBound f' ∧
        (∀ k < 8 * byteIdx, f'[k]! = f[k]!) ∧
        (∀ t < jpref.length,
          f'[8 * byteIdx + t]!.toNat = decompressSpec 1 ((b.toNat >>> t) &&& 1)) do
    let bit := (bw >>> j.toUInt64) &&& 1
    f[8 * byteIdx + j] := decompressD 1 bit

mp prove decodeDecompress1Byte by
  mp_vcgen
  mp_case obligation =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 8) ‹_›
    simp only [decodeDecompress1Byte.Pre, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.toNat_ofNat'] at *
    omega
  mp_case pre.Millipede.Lib.Crypto.MlKem.decompressD => exact ⟨by decide, by decide, and_1_lt _⟩
  mp_case loop_entry.j => exact ⟨h_pre.2.1, fun _ _ => rfl, fun _ ht => by simp at ht⟩
  mp_case loop_step.j =>
    rcases Range.split_usize (n := 8) ‹_› with ⟨rfl, _⟩
    obtain ⟨hpb_f, hprev, hcur⟩ := hinv
    simp only [decodeDecompress1Byte.Pre, decompressD.Post, List.length_append,
      List.length_singleton] at *
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun t ht => ?_⟩
    · simp only [Vector.getElem_set]
      split
      · exact h_decompressD.1
      · exact hpb_f k hk
    · rw [getElem!_pos _ k (by omega), Vector.getElem_set, if_neg (by omega), ←
        getElem!_pos f' k (by omega)]
      exact hprev k hk
    · rw [getElem!_pos _ (8 * byteIdx + t) (by omega), Vector.getElem_set]
      by_cases hteq : t = jpref.length
      · subst hteq
        rw [if_pos rfl, h_decompressD.2, u64_shr_and1_eq b jpref.length (by omega)]
        simp only [show UInt64.toNat 1 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      · rw [if_neg (by omega), ← getElem!_pos f' (8 * byteIdx + t) (by omega)]
        exact hcur t (by omega)
  mp_case loop_exit.j => simpa only [decodeDecompress1Byte.Post, length_range_usize] using hinv

set_option mp.autoProve false in
-- Decode 32 message bytes and decompress (`Decompress_1 ∘ ByteDecode_1`).
public mp def decodeDecompress1 (inp : &Arr (Labeled ℓ UInt8) seedBytes) (f : &mut Poly ℓ) ensures
  PolyBound f' ∧ polyCoeffs f' = decodeDecompress1Spec inp.toList : Unit := do
  zeroPoly (&mut f)
  for i in 0...<seedBytes
      invariant pref _ =>
      PolyBound f' ∧
        (∀ k < 8 * pref.length, f'[k]!.toNat = (decodeDecompress1Spec inp.toList)[k]!) do
    decodeDecompress1Byte inp[i] i (&mut f)

mp prove decodeDecompress1 by
  mp_vcgen
  mp_case obligation =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 32) ‹_›
    omega
  mp_case pre.Millipede.Lib.Crypto.MlKem.zeroPoly => trivial
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.decodeDecompress1Byte =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 32) ‹_›
    simp only [decodeDecompress1Byte.Pre, Scalar.bound_usize, sizeMax] at *
    exact ⟨by omega, hinv.1, by omega⟩
  mp_case loop_entry.i => exact ⟨h_zeroPoly.1, fun _ hk => by simp at hk⟩
  mp_case loop_step.i =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 32) ‹_›
    obtain ⟨hpb', hprev, hcur⟩ := h_decodeDecompress1Byte
    refine ⟨hpb', fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hk_old : k < 8 * pref.length
    · rw [hprev k hk_old]
      exact hinv.2 k hk_old
    · have hbyte := hcur (k % 8) (by omega)
      rw [show 8 * pref.length + k % 8 = k by omega] at hbyte
      rw [hbyte, getElem!_pos (decodeDecompress1Spec inp.toList) k (by omega),
        decodeDecompress1Spec, Vector.getElem_ofFn]
      simp only [show k / 8 = pref.length by omega,
        List.getElem?_eq_getElem
            (Nat.lt_of_lt_of_eq (by omega : pref.length < seedBytes) Vector.length_toList.symm),
        Option.getD_some, Vector.getElem_toList]
  mp_case loop_exit.i =>
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    have hlen : ({ lo := 0, hi := 32 } : Range Nat).toList.length = 32 := length_range_usize 32
    refine ⟨hpb_f, Vector.ext fun k hk => ?_⟩
    rw [getElem_polyCoeffs _ k hk, ← getElem!_pos f' k hk, ←
      getElem!_pos (decodeDecompress1Spec inp.toList) k hk]
    exact hinv_k k (by omega)

/-! ## Sampling algorithms (`SampleNTT` and `SamplePolyCBD_2`) -/

set_option mp.autoProve false in
-- Conditionally append one rejection-sampled candidate coefficient, returning the updated index.
private mp def sampleNTTPush (a : &mut Poly Secrecy.public) (p : usize) (cand : UInt64) requires
  p ≤ 256 ∧ PolyBound a ensures
  result ≤ 256 ∧ PolyBound a' ∧ (polyCoeffs a', result) = sampleNTTPushSpec (polyCoeffs a) p cand :
  usize := do
  let mut idx := p
  if cand < qU64 then
    if idx < 256 then
      a[idx] := cand
      idx := idx + 1
  return idx

mp prove sampleNTTPush by
  mp_vcgen
  all_goals
    try
      simp only [sampleNTTPush.Pre, sampleNTTPush.Post, UInt64.lt_iff_toNat_lt, decide_eq_true_eq,
        Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat] at *
  mp_case post.then.then =>
    rcases h_pre with ⟨_hp, hpb, _⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro m hm
      simp only [Vector.getElem_set]
      split
      · unfold q
        omega
      · exact hpb m hm
    · simp only [sampleNTTPushSpec, show cand.toNat < q from h_then, ↓reduceIte,
        show p < 256 from h_then_2, ↓reduceDIte, Prod.mk.injEq, and_true]
      exact
        Vector.ext fun m hm => by
          simp only [getElem_polyCoeffs _ m hm, Vector.getElem_set]
          split <;> rfl
  mp_case post.then.else =>
    rcases h_pre with ⟨hp, hpb, _⟩
    refine ⟨by omega, hpb, ?_⟩
    simp only [sampleNTTPushSpec, show cand.toNat < q from h_then, ↓reduceIte, dif_neg h_else]
  mp_case post.else =>
    rcases h_pre with ⟨hp, hpb, _⟩
    refine ⟨by omega, hpb, ?_⟩
    simp only [sampleNTTPushSpec, if_neg h_else]
  all_goals omega

set_option mp.autoProve false in
-- Rejection-sample up to 112 candidate coefficients from a single 168-byte SHAKE128 block.
mp def sampleNTTBlock (blk : &Arr UInt8 Sha3.shake128Rate) (a : &mut Poly Secrecy.public)
  (p : usize) requires p ≤ 256 ∧ PolyBound a ensures
  result ≤ 256 ∧
    PolyBound a' ∧ (polyCoeffs a', result) = sampleNTTBlockSpec blk.toList (polyCoeffs a) p :
  usize := do
  let mut idx := p
  for k in 0...<56
      invariant pref _ =>
      idx' ≤ 256 ∧
        PolyBound a' ∧
          (polyCoeffs a', idx') =
            (List.range pref.length).foldl
              (fun (st : Vector Nat 256 × Nat) m =>
                let b0 := (blk.toList[3 * m]?.getD 0).toNat
                let b1 := (blk.toList[3 * m + 1]?.getD 0).toNat
                let b2 := (blk.toList[3 * m + 2]?.getD 0).toNat
                let d1 := b0 ||| ((b1 &&& 0x0F) <<< 8)
                let d2 := (b1 >>> 4) ||| (b2 <<< 4)
                let st1 := sampleNTTPushSpec st.1 st.2 d1
                sampleNTTPushSpec st1.1 st1.2 d2)
              (polyCoeffs a, p) do
    let b0 := blk[3 * k].toUInt64
    let b1 := blk[3 * k + 1].toUInt64
    let b2 := blk[3 * k + 2].toUInt64
    let d1 := b0 ||| ((b1 &&& 0x0F) <<< 8)
    let d2 := (b1 >>> 4) ||| (b2 <<< 4)
    idx := sampleNTTPush (&mut a) idx d1
    idx := sampleNTTPush (&mut a) idx d2
  return idx

mp prove sampleNTTBlock by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize (n := 56) ‹_ = _ ++ _ :: _›
    try
      simp only [sampleNTTBlock.Pre, Scalar.toNat, Scalar.bound, sizeMax, id_eq,
        UInt64.reduceToNat] at *
    omega
  mp_case loop_entry.k => exact ⟨h_pre.1, h_pre.2.1, rfl⟩
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.sampleNTTPush =>
    have := Range.split_usize (n := 56) ‹_ = _ ++ _ :: _›
    simp only [sampleNTTPush.Pre, Scalar.bound_usize, sizeMax] at *
    first
    | exact ⟨hinv.1, hinv.2.1, Nat.lt_of_le_of_lt hinv.1 (by decide)⟩
    |
      exact
        ⟨h_sampleNTTPush.1, h_sampleNTTPush.2.1, Nat.lt_of_le_of_lt h_sampleNTTPush.1 (by decide)⟩
  mp_case loop_step.k =>
    rcases Range.split_usize (n := 56) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    refine ⟨h_sampleNTTPush_2.1, h_sampleNTTPush_2.2.1, ?_⟩
    simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have h1f := congrArg Prod.fst h_sampleNTTPush.2.2
    have h1s := congrArg Prod.snd h_sampleNTTPush.2.2
    have hf := congrArg Prod.fst hinv.2.2
    have hs := congrArg Prod.snd hinv.2.2
    dsimp only at h1f h1s hf hs
    have hget : ∀ m (hm : m < 168), blk.toList[m]?.getD (0 : UInt8) = blk[m] := fun m hm => by
      rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq hm Vector.length_toList.symm),
        Option.getD_some, Vector.getElem_toList]
    rw [h_sampleNTTPush_2.2.2, h1f, h1s, hf, hs, u64_sampleNTT_d1, u64_sampleNTT_d2,
      hget (3 * pref.length) (by omega), hget (3 * pref.length + 1) (by omega),
      hget (3 * pref.length + 2) (by omega)]
  mp_case loop_exit.k =>
    simpa only [sampleNTTBlock.Post, sampleNTTBlockSpec, length_range_usize] using hinv
  all_goals try have := Range.split_usize (n := 56) ‹_ = _ ++ _ :: _›
  all_goals
    try
      simp only [sampleNTTBlock.Pre, Scalar.toNat, Scalar.bound, sizeMax, id_eq,
        UInt64.reduceToNat] at *
  all_goals omega

set_option mp.autoProve false in
-- Pack 8 bytes of `rho` starting at `8 * w` into one little-endian 64-bit Keccak lane.
private mp def loadRhoLane (rho : &Arr UInt8 seedBytes) (w : usize) requires w < 4 ensures
  result = (le64OfRho rho w).toNat : UInt64 := do
  let mut lane : UInt64 := 0
  for b in 0...<8
      invariant bpref lane' =>
      lane' =
        (List.range bpref.length).foldl
          (fun acc t => acc ||| ((rho.toList.getD (8 * w + t) 0).toUInt64 <<< UInt64.ofNat (8 * t)))
          0 do
    lane := lane ||| (rho[8 * w + b].toUInt64 <<< (8 * b).toUInt64)
  return lane

mp prove loadRhoLane by
  mp_vcgen
  mp_case obligation =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 8) ‹_›
    simp only [loadRhoLane.Pre, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.toNat_ofNat'] at *
    omega
  mp_case loop_entry.b => rfl
  mp_case loop_step.b =>
    rcases Range.split_usize (n := 8) ‹_› with ⟨rfl, _⟩
    simp only [loadRhoLane.Pre] at h_pre
    simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, hinv]
    have hlt : 8 * w + bpref.length < rho.toList.length := by
      rw [Vector.length_toList]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      Vector.getElem_toList]
  mp_case loop_exit.b =>
    simpa only [loadRhoLane.Post, le64OfRho, length_range_usize] using congrArg UInt64.toNat hinv

set_option mp.autoProve false in
-- Absorb `rho || j || i` with SHAKE128 padding into a 25-lane Keccak state and permute.
private mp def sampleNTTInit (rho : &Arr UInt8 seedBytes) (j i : UInt8)
  (st : &mut Arr UInt64 25) ensures
  st'.toList =
    Sha3.absorbSpec Sha3.shake128Rate Sha3.shakeDomain
      (rho.toList ++ [UInt8.ofNat j, UInt8.ofNat i]) :
  Unit := do
  for k in 0...<25
      invariant pref _ => ∀ m (_hm : m < pref.length), st'[m]! = 0 do
    st[k] := 0
  st[0] := loadRhoLane (&rho) 0
  st[1] := loadRhoLane (&rho) 1
  st[2] := loadRhoLane (&rho) 2
  st[3] := loadRhoLane (&rho) 3
  st[4] := j.toUInt64 ||| (i.toUInt64 <<< 8) ||| (Sha3.shakeDomain.toUInt64 <<< 16)
  st[20] := shakePadFinalByte.toUInt64 <<< 56
  Sha3.keccakF1600 (&mut st)

mp prove sampleNTTInit by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize (n := 25) (by with_reducible assumption)
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
    first
    | trivial
    | decide
    | omega
  mp_case loop_entry.k =>
    exfalso
    simp only [List.length_nil] at *
    omega
  mp_case loop_step.k =>
    rcases Range.split_usize (n := 25) ‹_› with ⟨rfl, _⟩
    intro m hm
    simp only [List.length_append, List.length_singleton] at hm
    rw [getElem!_pos _ m (by omega), Vector.getElem_set]
    split
    · rfl
    · have h := hinv m (by omega)
      rwa [getElem!_pos _ m (by omega)] at h
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.loadRhoLane =>
    simp only [loadRhoLane.Pre, Scalar.bound_usize, sizeMax]
    exact ⟨by decide, by decide⟩
  mp_case pre.Millipede.Lib.Crypto.Sha3.keccakF1600 => trivial
  mp_case
    loop_exit.k =>
    simp only [sampleNTTInit.Post, Sha3.keccakF1600.Post, loadRhoLane.Post, length_range_usize] at *
    rw [h_keccakF1600, UInt8.ofNat_toNat, UInt8.ofNat_toNat, absorbSpec_sampleNTT]
    congr 1
    refine
      list_eq_of_forall_getElem? (n := 25) (by simp) (by simp [sampleNTTInitLanes]) fun m hm => ?_
    have hmlt : m < 25 := hm
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq hmlt Vector.length_toList.symm),
      Vector.getElem_toList, sampleNTTInitLanes, List.getElem?_map, List.getElem?_range hmlt,
      Option.map_some]
    congr 1
    simp only [Vector.getElem_set]
    have hzero : st'[m] = 0 := by
      have h := hinv m hmlt
      rwa [getElem!_pos _ m hmlt] at h
    rcases
      (by omega :
        m = 0 ∨
          m = 1 ∨
          m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 20 ∨ (m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 20)) with
      rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3, h4, h20⟩
    · simp [UInt64.toNat_inj.mp h_loadRhoLane]
    · simp [UInt64.toNat_inj.mp h_loadRhoLane_2]
    · simp [UInt64.toNat_inj.mp h_loadRhoLane_3]
    · simp [UInt64.toNat_inj.mp h_loadRhoLane_4]
    · simp
      rfl
    · simp
      rfl
    · simp [h0, h1, h2, h3, h4, h20, h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, h20.symm,
        show ¬m < 4 by omega, hzero]

set_option mp.autoProve false in
-- Extract one 168-byte SHAKE128 output block from the first 21 lanes of Keccak state `st`.
private mp def keccakExtract168 (st : &Arr UInt64 25)
  (blk : &mut Arr UInt8 Sha3.shake128Rate) ensures
  blk'.toList = Sha3.stateBytes st.toList Sha3.shake128Rate : Unit := do
  for w in 0...<21
      invariant pref _ =>
      ∀ k (_hk : k < 8 * pref.length),
        blk'.toList[k]? = (Sha3.stateBytes st.toList Sha3.shake128Rate)[k]? do
    let lane := st[w]
    for b in 0...<8
        invariant bpref _ =>
        (∀ k (_hk : k < 8 * w),
            blk'.toList[k]? = (Sha3.stateBytes st.toList Sha3.shake128Rate)[k]?) ∧
          (∀ k,
            8 * w ≤ k →
              k < 8 * w + bpref.length →
              blk'.toList[k]? = (Sha3.stateBytes st.toList Sha3.shake128Rate)[k]?) do
      blk[8 * w + b] := toByteMask (lane >>> (8 * b).toUInt64)

mp prove keccakExtract168 by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize (n := 21) (by with_reducible assumption)
    try have := Range.split_usize (n := 8) (by with_reducible assumption)
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
    first
    | trivial
    | decide
    | omega
  mp_case loop_entry.w => simp at *
  mp_case loop_entry.b =>
    rcases Range.split_usize (n := 21) ‹_› with ⟨rfl, _⟩
    refine ⟨hinv, fun _ _ _ => ?_⟩
    simp only [List.length_nil] at *
    omega
  mp_case loop_step.b =>
    rcases Range.split_usize (n := 21) ‹_› with ⟨rfl, _⟩
    rcases Range.split_usize (n := 8) ‹_› with ⟨rfl, _⟩
    simp only [toByteMask.Post, List.length_append, List.length_singleton] at *
    refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
    · rw [Vector.toList_set, List.getElem?_set_ne (by omega)]
      exact hinv.1 k hk
    · rw [Vector.toList_set]
      by_cases heq : k = 8 * pref.length + bpref.length
      · subst heq
        rw [List.getElem?_set_self (Nat.lt_of_lt_of_eq (by omega) Vector.length_toList.symm),
          Sha3.stateBytes, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
        exact congrArg some (stateByte_eq_mask (by omega) (by omega) h_toByteMask)
      · rw [List.getElem?_set_ne (Ne.symm heq)]
        exact hinv.2 k hk1 (by omega)
  mp_case loop_exit.b =>
    rcases Range.split_usize (n := 21) ‹_› with ⟨rfl, _⟩
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < 8 * pref.length
    · exact hinv.1 k hlt
    · rw [length_range_usize] at hinv
      exact hinv.2 k (by omega) (by omega)
  mp_case loop_exit.w =>
    simp only [keccakExtract168.Post, length_range_usize] at *
    exact list_eq_of_forall_getElem? (by simp) (by simp [Sha3.stateBytes]) hinv
  all_goals try simp only [toByteMask.Pre] at *
  all_goals
    first
    | trivial
    | decide
    | omega

/-- Proof-only loop invariant for `sampleNTT` after `step` squeeze blocks of `SHAKE128(rho || j || i)`. -/
private structure SampleNTTInv (rho : List UInt8) (j i : UInt8) (step idx : Nat)
    (a : Vector UInt64 256) (st : Vector UInt64 25) : Prop where
  /-- accepted coefficient count stays within 256 -/
  hIdx : idx ≤ 256
  /-- all coefficients written so far are reduced modulo `q` -/
  hBound : PolyBound a
  /-- Keccak state matches `step` permutations whenever fewer than 256 coefficients were accepted -/
  hState :
    idx < 256 →
      st.toList =
        Nat.repeat Sha3.keccakF1600Spec step
          (Sha3.absorbSpec Sha3.shake128Rate Sha3.shakeDomain (rho ++ [j, i]))
  /-- polynomial coefficients and count match the `step`-block reference fold -/
  hFold :
    (polyCoeffs a, idx) =
      (List.range step).foldl
        (fun (acc : Vector Nat 256 × Nat) m =>
          if acc.2 < 256 then
            let bslice :=
              ((Sha3.shake128Spec (rho ++ [j, i]) (16 * Sha3.shake128Rate)).drop
                    (Sha3.shake128Rate * m)).take
                Sha3.shake128Rate
            sampleNTTBlockSpec bslice acc.1 acc.2
          else acc)
        (zeroPolySpec, 0)

set_option maxRecDepth 8192 in
set_option mp.autoProve false in
-- FIPS 203 Algorithm 7 (`SampleNTT`): rejection sample 256 NTT coefficients from public `SHAKE128(rho || j || i)`.
public mp def sampleNTT (rho : &Arr UInt8 seedBytes) (j i : UInt8)
  (a : &mut Poly Secrecy.public) ensures
  PolyBound a' ∧ polyCoeffs a' = sampleNTTSpec rho.toList (UInt8.ofNat j) (UInt8.ofNat i) : Unit :=
  do
  zeroPoly (&mut a)
  let mut st : Arr UInt64 25 := .replicate _ 0
  sampleNTTInit (&rho) j i (&mut st)
  let mut blk : Arr UInt8 Sha3.shake128Rate := .replicate _ 0
  let mut idx : usize := 0
  for b in 0...<16
      invariant pref _ => SampleNTTInv rho.toList j i pref.length idx' a' st' do
    if idx < 256 then
      keccakExtract168 (&st) (&mut blk)
      idx := sampleNTTBlock (&blk) (&mut a) idx
      Sha3.keccakF1600 (&mut st)

mp prove sampleNTT by
  mp_vcgen
  mp_case loop_entry.b =>
    exact
      ⟨by omega, h_zeroPoly.1, fun _ => by
        simpa only [List.length_nil, Nat.repeat, sampleNTTInit.Post, UInt8.ofNat_toNat] using
          h_sampleNTTInit,
        Prod.ext h_zeroPoly.2 rfl⟩
  mp_case loop_step.b.else =>
    rcases Range.split_usize (n := 16) ‹_› with ⟨rfl, _⟩
    have hge : ¬idx' < 256 := by simpa only [decide_eq_true_eq] using h_else
    refine ⟨hinv.hIdx, hinv.hBound, fun hlt => absurd hlt hge, ?_⟩
    simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← hinv.hFold, ite_eq_right hge]
  mp_case pre.Millipede.Lib.Crypto.MlKem.sampleNTTBlock.then =>
    have := hinv.hIdx
    exact ⟨hinv.hIdx, hinv.hBound, by omega⟩
  mp_case loop_step.b.then =>
    rcases Range.split_usize (n := 16) ‹_› with ⟨rfl, hlen_b⟩
    simp only [sampleNTTBlock.Post, keccakExtract168.Post, Sha3.keccakF1600.Post] at *
    have hlt : idx' < 256 := by simpa only [decide_eq_true_eq] using h_then
    refine ⟨h_sampleNTTBlock.1, h_sampleNTTBlock.2.1, fun _ => ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Nat.repeat, h_keccakF1600,
        hinv.hState hlt]
    · simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      have hf := congrArg Prod.fst hinv.hFold
      have hs := congrArg Prod.snd hinv.hFold
      dsimp only at hf hs
      rw [h_sampleNTTBlock.2.2, h_keccakExtract168, hinv.hState hlt, ←
        shake128Spec_block_eq _ pref.length (by omega), ← hf, ← hs, ite_eq_left hlt]
  mp_case
    loop_exit.b =>
    simp only [sampleNTT.Post, sampleNTTSpec, length_range_usize, UInt8.ofNat_toNat] at *
    exact ⟨hinv.hBound, congrArg Prod.fst hinv.hFold⟩
  all_goals try have := Range.split_usize (n := 16) (by with_reducible assumption)
  all_goals try have := hinv.hIdx
  all_goals
    try simp only [zeroPoly.Pre, sampleNTTInit.Pre, keccakExtract168.Pre, Sha3.keccakF1600.Pre] at *
  all_goals
    first
    | trivial
    | decide
    | omega

set_option mp.autoProve false in
-- Extract one centered-binomial coefficient (`η = 2`) from 2 packed bytes at nibble `j < 4`.
private mp def cbd2Coeff (b0 b1 : Labeled ℓ UInt8) (j : UInt64) requires j < 4 ensures
  result < q ∧
    result =
               (let wn := b0 ||| (b1 <<< 8)
                let dn := (wn >>> (4 * j)) &&& 0x0F
                let xn := (dn &&& 1) + ((dn >>> 1) &&& 1)
                let yn := ((dn >>> 2) &&& 1) + ((dn >>> 3) &&& 1)
                (xn + q - yn) % q) :
  Labeled ℓ UInt64 := do
  let w := b0.toUInt64 ||| (b1.toUInt64 <<< 8)
  let d := (w >>> (4 *% j)) &&& 0x0F
  let x := (d &&& 1) +% ((d >>> 1) &&& 1)
  let y := ((d >>> 2) &&& 1) +% ((d >>> 3) &&& 1)
  return condSubQ ((x +% qU64) -% y)

mp prove cbd2Coeff by
  mp_vcgen
  all_goals
    simp only [cbd2Coeff.Pre, cbd2Coeff.Post, condSubQ.Pre, condSubQ.Post, Scalar.toNat,
      UInt64.toNat_mul, UInt64.reduceToNat] at *
  mp_case pre.Millipede.Lib.Crypto.MlKem.condSubQ => exact cbd2_diff_lt _
  mp_case post =>
    refine ⟨h_condSubQ.1, h_condSubQ.2.trans ?_⟩
    have hj : j = UInt64.ofNat j.toNat := (UInt64.ofNat_toNat (x := j)).symm
    have hspec := cbd2_coeff_eq b0 b1 j.toNat h_pre
    simpa only [← hj] using hspec
  all_goals omega

set_option mp.autoProve false in
-- Decode 128 PRF bytes into a 256-coefficient centered-binomial polynomial (`η = 2`).
private mp def cbd2FromBuf (buf : &Arr (Labeled ℓ UInt8) poly4Bytes) (f : &mut Poly ℓ) ensures
  PolyBound f' ∧
    polyCoeffs f' =
      Vector.ofFn
        (fun k =>
          let b0 := (buf.toList[2 * (k.val / 4)]?.getD 0).toNat
          let b1 := (buf.toList[2 * (k.val / 4) + 1]?.getD 0).toNat
          let w := b0 ||| (b1 <<< 8)
          let d := (w >>> (4 * (k.val % 4))) &&& 0x0F
          let x := (d &&& 1) + ((d >>> 1) &&& 1)
          let y := ((d >>> 2) &&& 1) + ((d >>> 3) &&& 1)
          (x + q - y) % q) :
  Unit := do
  zeroPoly (&mut f)
  for i in 0...<64
      invariant pref _ =>
      PolyBound f' ∧
        ∀ k (hk : k < 256),
          k < 4 * pref.length →
            f'[k].toNat =
              (let b0 := (buf.toList[2 * (k / 4)]?.getD 0).toNat
           let b1 := (buf.toList[2 * (k / 4) + 1]?.getD 0).toNat
              let w := b0 ||| (b1 <<< 8)
              let d := (w >>> (4 * (k % 4))) &&& 0x0F
              let x := (d &&& 1) + ((d >>> 1) &&& 1)
              let y := ((d >>> 2) &&& 1) + ((d >>> 3) &&& 1)
              (x + q - y) % q) do
    let b0 := buf[2 * i]
    let b1 := buf[2 * i + 1]
    f[4 * i] := cbd2Coeff b0 b1 0
    f[4 * i + 1] := cbd2Coeff b0 b1 1
    f[4 * i + 2] := cbd2Coeff b0 b1 2
    f[4 * i + 3] := cbd2Coeff b0 b1 3

mp prove cbd2FromBuf by
  mp_vcgen
  mp_case obligation => mp_arith
  mp_case pre.Millipede.Lib.Crypto.MlKem.zeroPoly => trivial
  mp_case pre.Millipede.Lib.Crypto.MlKem.cbd2Coeff =>
    simp only [cbd2Coeff.Pre]
    decide
  mp_case loop_entry.i => exact ⟨h_zeroPoly.1, fun _ _ hk => by simp at hk⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 64) ‹_› with ⟨rfl, _⟩
    simp only [cbd2Coeff.Post, UInt64.reduceToNat, List.length_append, List.length_singleton] at *
    refine ⟨fun k hk => ?_, fun k hk hlt => ?_⟩
    · simp only [Vector.getElem_set]
      split <;> try exact h_cbd2Coeff_4.1
      split <;> try exact h_cbd2Coeff_3.1
      split <;> try exact h_cbd2Coeff_2.1
      split <;>
        first
        | exact h_cbd2Coeff.1
        | exact hinv.1 k hk
    · have hget : ∀ m (hm : m < 128), buf.toList[m]?.getD (0 : UInt8) = buf[m] := fun m hm => by
        simp [List.getElem?_eq_getElem (show m < buf.toList.length by simp [hm])]
      simp only [Vector.getElem_set]
      by_cases hlt0 : k < 4 * pref.length
      · simp only [show ¬4 * pref.length + 3 = k by omega, show ¬4 * pref.length + 2 = k by omega,
          show ¬4 * pref.length + 1 = k by omega, show ¬4 * pref.length = k by omega, ↓reduceIte]
        exact hinv.2 k hk hlt0
      · rcases
          (by omega :
            k = 4 * pref.length ∨
              k = 4 * pref.length + 1 ∨ k = 4 * pref.length + 2 ∨ k = 4 * pref.length + 3) with
          rfl | rfl | rfl | rfl
        all_goals
          simp only [show ¬4 * pref.length + 3 = 4 * pref.length by omega,
            show ¬4 * pref.length + 2 = 4 * pref.length by omega,
            show ¬4 * pref.length + 1 = 4 * pref.length by omega,
            show ¬4 * pref.length + 3 = 4 * pref.length + 1 by omega,
            show ¬4 * pref.length + 2 = 4 * pref.length + 1 by omega,
            show ¬4 * pref.length + 3 = 4 * pref.length + 2 by omega, ↓reduceIte,
            show 4 * pref.length / 4 = pref.length by omega,
            show (4 * pref.length + 1) / 4 = pref.length by omega,
            show (4 * pref.length + 2) / 4 = pref.length by omega,
            show (4 * pref.length + 3) / 4 = pref.length by omega,
            show 4 * pref.length % 4 = 0 by omega, show (4 * pref.length + 1) % 4 = 1 by omega,
            show (4 * pref.length + 2) % 4 = 2 by omega,
            show (4 * pref.length + 3) % 4 = 3 by omega, hget (2 * pref.length) (by omega),
            hget (2 * pref.length + 1) (by omega)]
          first
          | exact h_cbd2Coeff.2
          | exact h_cbd2Coeff_2.2
          | exact h_cbd2Coeff_3.2
          | exact h_cbd2Coeff_4.2
  mp_case loop_exit.i =>
    rw [length_range_usize] at hinv
    refine ⟨hinv.1, Vector.ext fun k hk => ?_⟩
    simp only [getElem_polyCoeffs _ k hk, Vector.getElem_ofFn]
    exact hinv.2 k hk (by omega)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 8 (`SamplePolyCBD_2`): constant-time centered binomial sampling from `PRF_2(sigma, n)`.
public mp def samplePolyCBD2 (sigma : &Arr (Labeled ℓ UInt8) seedBytes) (n : UInt8)
  (f : &mut Poly ℓ) ensures
  PolyBound f' ∧ polyCoeffs f' = samplePolyCBD2Spec sigma.toList (UInt8.ofNat n) : Unit := do
  let nArr : Arr UInt8 1 := #v[n]
  let mut nLab : Arr (Labeled ℓ UInt8) 1 := .replicate _ 0
  let n0 : Labeled ℓ UInt8 := nArr[0]
  nLab[0] := n0
  let mut buf : Arr (Labeled ℓ UInt8) poly4Bytes := .replicate _ 0
  shake256Two (&sigma[0...<seedBytes]) (&nLab[0...<1]) (&mut buf[0...<poly4Bytes])
  cbd2FromBuf (&buf) (&mut f)

mp prove samplePolyCBD2 by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [shake256Two.Pre, shake256Two.Post, cbd2FromBuf.Pre, cbd2FromBuf.Post,
        samplePolyCBD2.Post, Slice.len, Slice.toList_ofVector, Vector.length_toList,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  mp_case post =>
    first
    | decide
    | omega
    | ( try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( refine ⟨h_cbd2FromBuf.1, ?_⟩
        rw [h_cbd2FromBuf.2, UInt8.ofNat_toNat]
        simp only [*, samplePolyCBD2Spec, vector1_set_toList, Vector.length_toList, poly4Bytes])
  all_goals
    try simp only [*, Vector.length_toList, List.length_take, List.length_drop, List.length_append]
    first
    | trivial
    | decide
    | omega
    | (constructor <;> omega)
    | exact ⟨rfl, by decide, by decide⟩

/-! ## K-PKE and ML-KEM-768 -/

set_option maxRecDepth 16384 in
set_option mp.autoProve false in
-- Allocate a fresh zero-initialized polynomial satisfying `PolyBound`.
mp def newZeroPoly (_u : Unit) ensures PolyBound result : Poly ℓ := do
  let mut f : Poly ℓ := .replicate _ 0
  zeroPoly (&mut f)
  return f

set_option maxRecDepth 16384 in
mp prove newZeroPoly by
  mp_vcgen
  all_goals try simp only [newZeroPoly.Post, zeroPoly.Pre] at *
  all_goals
    first
    | trivial
    | exact h_zeroPoly.1

set_option mp.autoProve false in
-- Constant-time byte-slice inequality check returning `1` if any byte differs and `0` if equal.
mp def ctNeqSlice (a : &[Secret UInt8]) (b : &[UInt8]) requires a.len = b.len ∧ a.len ≤ 2048 ensures
  result = if a.toList = b.toList then 0 else 1 : Secret UInt8 := do
  let mut diff : Secret UInt8 := 0
  for i in 0...<min a.len 2048
      invariant pref _ => (diff' = 0 ↔ ∀ k < pref.length, a.toList[k]? = b.toList[k]?) do
    let bi : Secret UInt8 := b[i]
    diff := diff ||| (a[i] ^^^ bi)
  let dw : Secret UInt64 := diff.toUInt64
  let nz : Secret UInt64 := ((dw ||| (0 -% dw)) >>> 63) &&& 1
  return nz.toUInt8

mp prove ctNeqSlice by
  mp_vcgen
  mp_case obligation =>
    first
    | exact False.elim (not_and_1_lt_256 ‹_›)
    | mp_arith [ctNeqSlice.Pre]
  mp_case loop_entry.i => exact ⟨fun _ k hk => by simp at hk, fun _ => rfl⟩
  mp_case loop_step.i.then =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    simp only [ctNeqSlice.Pre, Slice.len, decide_eq_true_eq, length_range_usize] at *
    refine ⟨fun hd k _ => ?_, fun h => hinv.mpr fun k hk => h k (by omega)⟩
    by_cases hk_lt : k < pref.length
    · exact hinv.mp hd k hk_lt
    · rw [List.getElem?_eq_none (by omega : a.toList.length ≤ k),
        List.getElem?_eq_none (by omega : b.toList.length ≤ k)]
  mp_case loop_step.i.else =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    simp only [List.length_append, List.length_singleton, u8_or_eq_zero, u8_xor_eq_zero,
      Nat.zero_add] at *
    constructor
    · rintro ⟨hd, heq⟩ k hk
      by_cases hk_lt : k < pref.length
      · exact hinv.mp hd k hk_lt
      · subst_vars
        rw [show k = pref.length by omega,
          List.getElem?_eq_getElem (by omega : pref.length < a.toList.length),
          List.getElem?_eq_getElem (by omega : pref.length < b.toList.length)]
        exact congrArg some heq
    · intro h
      refine ⟨hinv.mpr (fun k hk => h k (by omega)), ?_⟩
      have hk := h pref.length (by omega)
      rw [List.getElem?_eq_getElem (by omega : pref.length < a.toList.length),
        List.getElem?_eq_getElem (by omega : pref.length < b.toList.length)] at hk
      exact Option.some.inj hk
  mp_case
    loop_exit.i =>
    simp only [ctNeqSlice.Pre, ctNeqSlice.Post, Slice.len, length_range_usize] at *
    rw [u64_nz_u8]
    have h_all : diff' = 0 ↔ a.toList = b.toList := by
      rw [hinv]
      exact
        ⟨fun h => list_eq_of_forall_getElem? rfl (by omega) fun k hk => h k (by omega), fun h k _ =>
          by rw [h]⟩
    by_cases h1 : diff' = 0
    · rw [ite_eq_left h1, ite_eq_left (h_all.mp h1)]
      decide
    · rw [ite_eq_right h1, ite_eq_right (fun heq => h1 (h_all.mpr heq))]
      decide

set_option mp.autoProve false in
-- Widen a public polynomial into a secret polynomial while preserving every coefficient.
private mp def widenPoly (src : &Poly Secrecy.public) (dst : &mut Poly Secrecy.secret) requires
  PolyBound src ensures PolyBound dst' ∧ polyCoeffs dst' = polyCoeffs src : Unit := do
  for i in 0...<256
      invariant pref _ =>
      ∀ m (hm : m < 256), m < pref.length → dst'[m].toNat < q ∧ dst'[m].toNat = src[m].toNat do
    let v : Secret UInt64 := src[i]
    dst[i] := v

mp prove widenPoly by
  mp_vcgen
  all_goals try simp only [widenPoly.Pre, widenPoly.Post] at *
  mp_case obligation =>
    try have := Range.split_usize (n := 256) (by with_reducible assumption)
    first
    | trivial
    | omega
  mp_case loop_entry.i =>
    simp only [List.length_nil] at *
    omega
  mp_case
    loop_step.i =>
    rcases Range.split_usize (n := 256) (by with_reducible assumption) with ⟨rfl, _⟩
    intro m hm hlt
    simp only [List.length_append, List.length_singleton, Vector.getElem_set] at hlt ⊢
    split
    · subst_vars
      exact ⟨h_pre _ hm, rfl⟩
    · exact hinv m hm (by omega)
  mp_case loop_exit.i =>
    rw [length_range_usize] at hinv
    refine ⟨fun m hm => (hinv m hm (by omega)).1, Vector.ext fun m hm => ?_⟩
    rw [getElem_polyCoeffs _ m hm, getElem_polyCoeffs _ m hm]
    exact (hinv m hm (by omega)).2

set_option mp.autoProve false in
-- Compute row `row` of `A * vec` when `trans = false` or `A^T * vec` when `trans = true`.
mp def matRowNTT (rho : &Arr UInt8 seedBytes) (trans : Bool) (row : UInt8)
  (vec : &Arr (Poly Secrecy.secret) 3) (acc : &mut Poly Secrecy.secret) requires
  PolyVecBound vec ensures
  PolyBound acc' ∧
    polyCoeffs acc' = matRowNTTSpec rho.toList trans (UInt8.ofNat row) (polyVecCoeffs vec) :
  Unit := do
  zeroPoly (&mut acc)
  let mut aPub := newZeroPoly ()
  let mut aSec := newZeroPoly ()
  let mut prod := newZeroPoly ()
  for c in 0...<3
      invariant pref _ =>
      PolyBound acc' ∧
        polyCoeffs acc' =
          (List.range pref.length).foldl
            (fun ac j =>
              let a :=
                if trans then sampleNTTSpec rho.toList row (UInt8.ofNat j)
                else sampleNTTSpec rho.toList (UInt8.ofNat j) row
              polyAddSpec ac (mulNttsSpec a (polyCoeffs vec[j]!)))
            zeroPolySpec do
    let rIdx : UInt8 := if trans then row else c.toUInt8
    let cIdx : UInt8 := if trans then c.toUInt8 else row
    sampleNTT (&rho) rIdx cIdx (&mut aPub)
    widenPoly (&aPub) (&mut aSec)
    let vc := vec[c]
    mulNtts (&aSec) (&vc) (&mut prod)
    let accCur := acc
    polyAdd (&accCur) (&prod) (&mut acc)

mp prove matRowNTT by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  all_goals
    try
      simp only [matRowNTT.Pre, matRowNTT.Post, zeroPoly.Pre, sampleNTT.Pre, widenPoly.Pre,
        widenPoly.Post, mulNtts.Pre, polyAdd.Pre, newZeroPoly.Post] at *
  mp_case loop_entry.c => exact ⟨h_zeroPoly.1, h_zeroPoly.2⟩
  mp_case loop_step.c =>
    all_goals
      ( rcases Range.split_usize (n := 3) (by with_reducible assumption) with ⟨rfl, _⟩
        refine ⟨h_polyAdd.1, ?_⟩
        rw [polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd.2, hinv.2, h_mulNtts.2,
          h_widenPoly.2, h_sampleNTT.2, List.length_append, List.length_singleton, List.range_succ,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          getElem!_pos vec pref.length (by omega)]
        have hrow : UInt8.ofNat row.toNat = row := UInt8.ofNat_toNat
        have hpref : UInt8.ofNat (UInt8.ofNat pref.length).toNat = UInt8.ofNat pref.length :=
          UInt8.ofNat_toNat
        cases trans
        · first
          | exact False.elim (Bool.false_ne_true (by assumption))
          | rw [if_neg Bool.false_ne_true, hrow, hpref]
        · first
          | exact False.elim ((by assumption : ¬true = true) rfl)
          | rw [if_pos rfl, hrow, hpref])
  mp_case loop_exit.c =>
    refine ⟨hinv.1, ?_⟩
    rw [hinv.2, length_range_usize, matRowNTTSpec_unfold, show List.range 3 = [0, 1, 2] by decide,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, UInt8.ofNat_toNat]
    simp only [polyVecCoeffs, getElem!_pos, Vector.getElem_ofFn, Fin.val_zero, Fin.val_one,
      Fin.val_two]
  all_goals
    first
    | trivial
    | omega
    | exact h_sampleNTT.1
    | exact ⟨h_widenPoly.1, h_pre _ (by omega)⟩
    | exact ⟨hinv.1, h_mulNtts.1⟩

set_option mp.autoProve false in
-- Matrix-vector NTT multiplication computing `A * vec` or `A^T * vec`.
mp def matVecMulNTT (rho : &Arr UInt8 seedBytes) (trans : Bool) (vec : &Arr (Poly Secrecy.secret) 3)
  (out : &mut Arr (Poly Secrecy.secret) 3) requires PolyVecBound vec ensures
  PolyVecBound out' ∧ polyVecCoeffs out' = matVecMulNTTSpec rho.toList trans (polyVecCoeffs vec) :
  Unit := do
  let mut acc := newZeroPoly ()
  for r in 0...<3
      invariant pref _ =>
      ∀ k (hk : k < 3),
        k < pref.length →
          PolyBound out'[k] ∧
            polyCoeffs out'[k] =
              matRowNTTSpec rho.toList trans (UInt8.ofNat k) (polyVecCoeffs vec) do
    matRowNTT (&rho) trans (r.toUInt8) (&vec) (&mut acc)
    out[r] := acc

mp prove matVecMulNTT by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  all_goals try simp only [matVecMulNTT.Pre, matVecMulNTT.Post, matRowNTT.Pre, matRowNTT.Post] at *
  mp_case obligation =>
    exfalso
    omega
  mp_case loop_entry.r =>
    simp only [List.length_nil] at *
    exfalso
    omega
  mp_case loop_step.r =>
    intro k hk hlt
    simp only [Vector.getElem_set]
    split
    case isTrue h_eq =>
      refine ⟨h_matRowNTT.1, ?_⟩
      have h_nat : (UInt8.ofNat r).toNat = r := by simp [Nat.mod_eq_of_lt (by omega : r < 256)]
      rw [← h_eq, h_matRowNTT.2, h_nat]
    case isFalse h_ne =>
      simp only [List.length_append, List.length_singleton] at *
      exact hinv k hk (by omega)
  mp_case loop_exit.r =>
    rw [length_range_usize] at hinv
    refine ⟨fun k hk => (hinv k hk (by omega)).1, Vector.ext fun k hk => ?_⟩
    simp only [polyVecCoeffs, Vector.getElem_ofFn, matVecMulNTTSpec]
    exact (hinv k hk (by omega)).2
  all_goals
    first
    | trivial
    | ( exfalso
        omega)
    | omega
    | exact h_pre

set_option mp.autoProve false in
-- Sample a 3-polynomial noise vector via `SamplePolyCBD_2` and forward-NTT each polynomial.
mp def sampleVecCBD2 (sigma : &Arr (Secret UInt8) seedBytes) (off : UInt8)
  (v : &mut Arr (Poly Secrecy.secret) 3) requires off ≤ 3 ensures
  PolyVecBound v' ∧ polyVecCoeffs v' = sampleVecCBD2Spec sigma.toList off : Unit := do
  let mut tmp := newZeroPoly ()
  for i in 0...<3
      invariant pref _ =>
      ∀ r (hr : r < 3),
        r < pref.length →
          PolyBound v'[r] ∧
            polyCoeffs v'[r] =
              nttSpec (samplePolyCBD2Spec sigma.toList (UInt8.ofNat (off.toNat + r))) do
    samplePolyCBD2 (&sigma) ((off.toUsize + i).toUInt8) (&mut tmp)
    ntt (&mut tmp)
    v[i] := tmp

mp prove sampleVecCBD2 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  mp_case
    obligation =>
    simp only [sampleVecCBD2.Pre, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq] at *
    have : off.toNat ≤ (3 : UInt8).toNat := h_pre
    omega
  mp_case loop_entry.i =>
    exfalso
    simp only [List.length_nil] at *
    omega
  mp_case loop_step.i =>
    intro r hr hlt
    simp only [Vector.getElem_set]
    split
    · subst_vars
      refine ⟨h_ntt.1, ?_⟩
      rw [h_ntt.2, h_samplePolyCBD2.2, UInt8.ofNat_toNat]
    · simp only [List.length_append, List.length_singleton] at hlt
      exact hinv r hr (by omega)
  mp_case loop_exit.i =>
    rw [length_range_usize] at hinv
    refine ⟨fun r hr => (hinv r hr (by omega)).1, Vector.ext fun r hr => ?_⟩
    simp only [polyVecCoeffs, Vector.getElem_ofFn, sampleVecCBD2Spec]
    exact (hinv r hr (by omega)).2
  all_goals
    first
    | trivial
    | exact h_samplePolyCBD2.1

set_option mp.autoProve false in
-- Compute the NTT-domain inner product of two 3-polynomial vectors.
mp def innerProdNTT (a b : &Arr (Poly Secrecy.secret) 3) (out : &mut Poly Secrecy.secret) requires
  PolyVecBound a ∧ PolyVecBound b ensures
  PolyBound out' ∧ polyCoeffs out' = innerProdNTTSpec (polyVecCoeffs a) (polyVecCoeffs b) : Unit :=
  do
  zeroPoly (&mut out)
  let mut prod := newZeroPoly ()
  for i in 0...<3
      invariant pref _ =>
      PolyBound out' ∧
        polyCoeffs out' =
          (List.range pref.length).foldl
            (fun acc j => polyAddSpec acc (mulNttsSpec (polyCoeffs a[j]!) (polyCoeffs b[j]!)))
            zeroPolySpec do
    let ai := a[i]
    let bi := b[i]
    mulNtts (&ai) (&bi) (&mut prod)
    let accCur := out
    polyAdd (&accCur) (&prod) (&mut out)

mp prove innerProdNTT by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  all_goals
    try simp only [innerProdNTT.Pre, innerProdNTT.Post, zeroPoly.Pre, mulNtts.Pre, polyAdd.Pre] at *
  mp_case obligation =>
    first
    | trivial
    | ( exfalso
        omega)
    | omega
  mp_case loop_entry.i => exact ⟨h_zeroPoly.1, h_zeroPoly.2⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 3) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    refine ⟨h_polyAdd.1, ?_⟩
    rw [polyCoeffs_polyAdd h_polyAdd.2, hinv.2, h_mulNtts.2]
    simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, getElem!_pos a pref.length (by omega),
      getElem!_pos b pref.length (by omega)]
  mp_case loop_exit.i =>
    refine ⟨hinv.1, ?_⟩
    rw [hinv.2, length_range_usize, innerProdNTTSpec_unfold,
      show List.range 3 = [0, 1, 2] by decide]
    simp only [List.foldl_cons, List.foldl_nil, polyVecCoeffs, Vector.getElem_ofFn,
      getElem!_pos a 0 (by decide), getElem!_pos a 1 (by decide), getElem!_pos a 2 (by decide),
      getElem!_pos b 0 (by decide), getElem!_pos b 1 (by decide), getElem!_pos b 2 (by decide)]
  all_goals
    first
    | trivial
    | ( exfalso
        omega)
    | omega
    | exact Secrecy.secret
    | exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩
    | exact ⟨hinv.1, h_mulNtts.1⟩

set_option mp.autoProve false in
-- Add a 3-polynomial vector `b` into `a` coefficientwise modulo `q`.
private mp def polyVecAddInPlace (a : &mut Arr (Poly Secrecy.secret) 3)
  (b : &Arr (Poly Secrecy.secret) 3) requires PolyVecBound a ∧ PolyVecBound b ensures
  PolyVecBound a' ∧
    polyVecCoeffs a' =
      Vector.ofFn (n := 3) fun (i : Fin 3) =>
        polyAddSpec (polyVecCoeffs a)[i.val] (polyVecCoeffs b)[i.val] :
  Unit := do
  let mut tmp := newZeroPoly ()
  for i in 0...<3
      invariant pref _ =>
      PolyVecBound a' ∧
        ∀ r (hr : r < 3),
          polyCoeffs a'[r] =
            if r < pref.length then polyAddSpec (polyCoeffs a[r]) (polyCoeffs b[r])
            else polyCoeffs a[r] do
    let ai := a[i]
    let bi := b[i]
    polyAdd (&ai) (&bi) (&mut tmp)
    a[i] := tmp

mp prove polyVecAddInPlace by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  all_goals try simp only [polyVecAddInPlace.Pre, polyVecAddInPlace.Post, polyAdd.Pre] at *
  mp_case obligation =>
    first
    | trivial
    | ( exfalso
        omega)
    | omega
  mp_case loop_entry.i =>
    refine ⟨h_pre.1, fun r hr => ?_⟩
    rw [ite_eq_right (by simp)]
  mp_case
    loop_step.i =>
    rcases Range.split_usize (n := 3) (by with_reducible assumption) with ⟨rfl, _⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [Vector.getElem_set]
      split
      · exact h_polyAdd.1
      · exact hinv.1 k hk
    · simp only [Vector.getElem_set, List.length_append, List.length_singleton]
      split
      · rename_i h_eq
        subst h_eq
        have h_ai := hinv.2 pref.length hk
        rw [ite_eq_right (by omega)] at h_ai
        rw [ite_eq_left (by omega), polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd.2, h_ai]
      · have h_ar := hinv.2 k hk
        by_cases hk' : k < pref.length
        · rw [ite_eq_left hk'] at h_ar
          rw [ite_eq_left (by omega)]
          exact h_ar
        · rw [ite_eq_right hk'] at h_ar
          rw [ite_eq_right (by omega)]
          exact h_ar
  mp_case loop_exit.i =>
    refine ⟨hinv.1, Vector.ext fun r hr => ?_⟩
    simp only [polyVecCoeffs, Vector.getElem_ofFn]
    have h_r := hinv.2 r hr
    rw [length_range_usize, ite_eq_left hr] at h_r
    exact h_r
  all_goals
    first
    | trivial
    | omega
    | exact ⟨hinv.1 _ (by omega), h_pre.2 _ (by omega)⟩

set_option mp.autoProve false in
-- Encode a 3-polynomial secret vector into `dkPkeBytes` using 12-bit packing.
private mp def encodePolyVec12 (v : &Arr (Poly Secrecy.secret) 3)
  (out : &mut Arr (Secret UInt8) dkPkeBytes) ensures
  out'.toList =
    ((List.finRange 3).map fun (i : Fin 3) => byteEncode12Spec (polyVecCoeffs v)[i.val]).flatten :
  Unit := do
  for i in 0...<3
      invariant pref _ =>
      out'.toList.take (poly12Bytes * pref.length) =
        ((List.range pref.length).map fun j => byteEncode12Spec (polyCoeffs v[j]!)).flatten do
    let vi := v[i]
    byteEncode12 (&vi) (&mut out[poly12Bytes * i...<poly12Bytes * (i + 1)])

mp prove encodePolyVec12 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by omega)] at *)
  all_goals
    try
      simp only [encodePolyVec12.Post, byteEncode12.Pre, byteEncode12.Post, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, List.length_take, List.length_drop,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  mp_case obligation => mp_arith
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.byteEncode12 =>
    simp only [*, Vector.length_toList, List.length_take, List.length_drop, beq_iff_eq, Nat.min_def]
    split <;> omega
  mp_case loop_entry.i => simp
  mp_case loop_step.i =>
    first
    | decide
    | omega
    | ( simp only [*, Vector.length_toList, List.length_take, List.length_drop, Nat.min_def]
        try split
        all_goals
          first
          | omega
          | (constructor <;> omega))
    | ( rcases Range.split_usize (n := 3) (by with_reducible assumption) with ⟨rfl, _⟩
        simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one,
          List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton]
        refine
          slice_write_chunk_step
            (ChunkWriteHyp.mk (off := 384 * pref.length) (len := 384) (byteEncode12Spec_len _)
              (by omega) hinv (flatten_map_len _ 384 _ fun _ => byteEncode12Spec_len _) ?_)
        rw [ite_eq_right (by decide)]
        refine Eq.trans (‹_ = List.take (384 * pref.length) out'.toList ++ _ ++ _›) ?_
        refine
          congrArg2 (· ++ ·) (congrArg2 (· ++ ·) rfl ?_)
            (congrArg (fun k => List.drop k out'.toList) (by omega))
        rw [getElem!_pos v pref.length (by omega)]
        exact h_byteEncode12)
  mp_case loop_exit.i =>
    rw [length_range_usize] at hinv
    have htake : out'.toList.take (poly12Bytes * 3) = out'.toList :=
      List.take_of_length_le (by simp [Vector.length_toList, poly12Bytes, dkPkeBytes])
    rw [← htake, hinv]
    exact flatten_range3_polyVec v (fun _ p => byteEncode12Spec p)
  all_goals
    first
    | trivial
    | decide
    | omega

/-- A slice write at offset `0` sets the prefix of length `n` to `b`. -/
private theorem take_slice_write_0 {l0 l1 b : List UInt8} {n : Nat}
    (h1 : l1 = l0.take 0 ++ b ++ l0.drop n) (hl : b.length = n) : l1.take n = b := by
  rw [h1, List.take_zero, List.nil_append, List.take_left' hl]

/-- Extending a prefix `l1.take m = p` with a slice write at `m` yields `l2.take n = p ++ b`. -/
private theorem take_slice_write_next {l1 l2 p b t : List UInt8} {m n : Nat} (hp : l1.take m = p)
    (h2 : l2 = l1.take m ++ b ++ t) (hl : p.length + b.length = n) : l2.take n = p ++ b := by
  rw [h2, hp, List.take_left' ((List.length_append ..).trans hl)]

set_option mp.autoProve false in
-- FIPS 203 Algorithm 13 (`K-PKE.KeyGen`).
public mp def kpkeKeyGen (d : &Arr (Secret UInt8) seedBytes) (ekPke : &mut Arr UInt8 ekBytes)
  (dkPke : &mut Arr (Secret UInt8) dkPkeBytes) ensures
  (ekPke'.toList, dkPke'.toList) = kPkeKeyGenSpec d.toList : Unit := do
  let kThree : Secret UInt8 := 3
  let kArr : Arr (Secret UInt8) 1 := #v[kThree]
  let mut gOut : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&d[0...<seedBytes]) (&kArr[0...<1]) (&mut gOut)
  let mut rho : Arr UInt8 seedBytes := .replicate _ 0
  let mut sigma : Arr (Secret UInt8) seedBytes := .replicate _ 0
  -- `rho` is explicitly published in `ekPke` per FIPS 203.
  declassifySlice (&mut rho[0...<seedBytes]) (&gOut[0...<seedBytes])
  copySlice (&mut sigma[0...<seedBytes]) (&gOut[seedBytes...<64])
  let zeroP := newZeroPoly ()
  let mut s : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut e : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut t : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  sampleVecCBD2 (&sigma) 0 (&mut s)
  sampleVecCBD2 (&sigma) 3 (&mut e)
  matVecMulNTT (&rho) false (&s) (&mut t)
  polyVecAddInPlace (&mut t) (&e)
  encodePolyVec12 (&s) (&mut dkPke)
  let mut ekSec := zeroSec1152 ()
  encodePolyVec12 (&t) (&mut ekSec)
  declassifySlice (&mut ekPke[0...<dkPkeBytes]) (&ekSec[0...<dkPkeBytes])
  copySlice (&mut ekPke[dkPkeBytes...<ekBytes]) (&rho[0...<seedBytes])

/-- Writing a final suffix slice `off..n` onto a `Vector` whose prefix `0..off` is `pref` produces `pref ++ suff`. -/
private theorem vec_pack_suffix {n off : Nat} {v0 v1 : Vector UInt8 n} {pref suff : List UInt8}
    (hpref : v0.toList.take off = pref)
    (hset : v1.toList = v0.toList.take off ++ suff ++ v0.toList.drop n) :
    v1.toList = pref ++ suff :=
  list_pack_suffix hpref hset (Nat.le_of_eq v0.length_toList)

/-- Writing `s1` of length `off` at `0..off` then `s2` at `off..n` on a `Vector` of length `n` produces `s1 ++ s2`. -/
private theorem vec_pack_two {n off : Nat} {v0 v1 v2 : Vector UInt8 n} {s1 s2 : List UInt8}
    (h1 : v1.toList = v0.toList.take 0 ++ s1 ++ v0.toList.drop off)
    (h2 : v2.toList = v1.toList.take off ++ s2 ++ v1.toList.drop n) (hlen : s1.length = off) :
    v2.toList = s1 ++ s2 :=
  vec_pack_suffix (take_slice_write_0 h1 hlen) h2

mp prove kpkeKeyGen by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [kpkeKeyGen.Post, sha3_512Two.Pre, sha3_512Two.Post, declassifySlice.Pre,
        declassifySlice.Post, copySlice.Pre, copySlice.Post, sampleVecCBD2.Pre, sampleVecCBD2.Post,
        matVecMulNTT.Pre, matVecMulNTT.Post, polyVecAddInPlace.Pre, polyVecAddInPlace.Post,
        encodePolyVec12.Pre, encodePolyVec12.Post, zeroSec1152.Pre, newZeroPoly.Post, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case post =>
    first
    | decide
    | omega
    | ( try clear h_sha3_512Two h_encodePolyVec12 h_encodePolyVec12_2
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( dsimp only [kPkeKeyGenSpec]
        refine Prod.ext ?_ ?_
        · dsimp only
          simp only [Nat.zero_add, Nat.sub_zero, show 1152 + (1184 - 1152) = 1184 from rfl] at *
          rw [vec_pack_two (v0 := ekPke) (off := 1152) (by assumption) (by assumption)
              (by
                try clear h_encodePolyVec12_2 h_encodePolyVec12 h_sha3_512Two
                simp only [*, Vector.length_toList, List.length_take, List.length_drop]
                try decide)]
          simp only [*, h_declassifySlice, h_declassifySlice_2, h_copySlice, h_copySlice_2,
            h_encodePolyVec12_2, h_polyVecAddInPlace.2, h_matVecMulNTT.2, h_sampleVecCBD2.2,
            h_sampleVecCBD2_2.2, h_sha3_512Two, Vector.toList_mk, List.drop_zero, Nat.sub_zero,
            UInt8.reduceToNat, seedBytes]
        · dsimp only
          simp only [*, h_encodePolyVec12, h_sampleVecCBD2.2, h_copySlice, h_sha3_512Two,
            Vector.toList_mk, List.drop_zero, Nat.sub_zero, UInt8.reduceToNat, seedBytes])
  all_goals
    first
    | trivial
    | decide
    | omega
    | exact h_sampleVecCBD2.1
    | exact ⟨h_matVecMulNTT.1, h_sampleVecCBD2_2.1⟩
    | ( try clear h_sha3_512Two
        try clear h_encodePolyVec12
        try clear h_encodePolyVec12_2
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- Decode the three 12-bit polynomials from an encapsulation key into a secret polynomial vector.
private mp def decodePolyVec12 (ekPke : &Arr UInt8 ekBytes)
  (t : &mut Arr (Poly Secrecy.secret) 3) ensures
  PolyVecBound t' ∧
    polyVecCoeffs t' =
      Vector.ofFn fun (i : Fin 3) =>
        byteDecode12Spec ((ekPke.toList.drop (poly12Bytes * i.val)).take poly12Bytes) :
  Unit := do
  let mut tmp := newZeroPoly ()
  let mut ekTmp := zeroSec384 ()
  for i in 0...<3
      invariant pref _ =>
      ∀ j (hj : j < 3),
        j < pref.length →
          PolyBound t'[j] ∧
            polyCoeffs t'[j] =
              byteDecode12Spec ((ekPke.toList.drop (poly12Bytes * j)).take poly12Bytes) do
    widenSlice (&mut ekTmp[0...<poly12Bytes]) (&ekPke[poly12Bytes * i...<poly12Bytes * (i + 1)])
    byteDecode12 (&ekTmp[0...<poly12Bytes]) (&mut tmp)
    t[i] := tmp

mp prove decodePolyVec12 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by omega)] at *)
  all_goals
    try
      simp only [decodePolyVec12.Post, widenSlice.Pre, widenSlice.Post, byteDecode12.Pre,
        byteDecode12.Post, Slice.len, Slice.toList_ofVector, Vector.length_toList, List.length_take,
        List.length_drop, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  mp_case obligation => mp_arith
  mp_case loop_entry.i =>
    simp only [List.length_nil] at *
    omega
  mp_case loop_step.i =>
    first
    | decide
    | omega
    | ( have hlen := congrArg List.length (by assumption : _ = ekTmp'.toList)
        rw [hlen, Vector.length_toList]
        first
        | omega
        | exact ⟨by omega, by omega⟩)
    | ( rcases Range.split_usize (n := 3) (by with_reducible assumption) with ⟨rfl, _⟩
        intro j hj hlt
        simp only [Vector.getElem_set, List.length_append, List.length_singleton] at hlt ⊢
        split
        · subst_vars
          refine ⟨h_byteDecode12.1, ?_⟩
          rw [h_byteDecode12.2]
          congr 1
          try clear hinv hsplit this
          simp only [*, show 384 * (pref.length + 1) - 384 * pref.length = 384 by omega]
        · exact hinv j hj (by omega))
  mp_case pre.Millipede.Lib.Crypto.MlKem.byteDecode12 =>
    try clear hinv hsplit this
    simp only [*, Vector.length_toList, beq_iff_eq]
  mp_case loop_exit.i =>
    rw [length_range_usize] at hinv
    refine ⟨fun j hj => (hinv j hj (by omega)).1, Vector.ext fun j hj => ?_⟩
    simp only [polyVecCoeffs, Vector.getElem_ofFn]
    exact (hinv j hj (by omega)).2
  all_goals
    first
    | trivial
    | decide
    | omega
    | ( have hi3 : i < 3 := by omega
        try clear hinv hsplit this
        simp only [*, Vector.length_toList, List.length_take, List.length_drop]
        first
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- Inverse-NTT, add `e1`, and 10-bit compress the three ciphertext `u` polynomials into `ct[0..ctVOff)`.
private mp def encryptUBlock (u : &Arr (Poly Secrecy.secret) 3)
  (rnd : &Arr (Secret UInt8) seedBytes) (ct : &mut Arr (Secret UInt8) ctBytes) requires
  PolyVecBound u ensures
  ct'.toList.take ctVOff =
    ((List.finRange 3).map fun (i : Fin 3) =>
        encodeCompress10Spec
          (polyAddSpec (invNttSpec (polyVecCoeffs u)[i.val])
            (samplePolyCBD2Spec rnd.toList (UInt8.ofNat (3 + i.val))))).flatten :
  Unit := do
  let mut tmp := newZeroPoly ()
  let mut uSum := newZeroPoly ()
  for i in 0...<3
      invariant pref _ =>
      ct'.toList.take (poly10Bytes * pref.length) =
        ((List.range pref.length).map fun j =>
            encodeCompress10Spec
              (polyAddSpec (invNttSpec (polyCoeffs u[j]!))
                (samplePolyCBD2Spec rnd.toList (UInt8.ofNat (3 + j))))).flatten do
    let mut ui := u[i]
    invNtt (&mut ui)
    samplePolyCBD2 (&rnd) ((3 + i).toUInt8) (&mut tmp)
    polyAdd (&ui) (&tmp) (&mut uSum)
    encodeCompress10 (&uSum) (&mut ct[poly10Bytes * i...<poly10Bytes * (i + 1)])

/-- Normalize the conditional 320-byte slice write inside `encryptUBlock` to an unconditional list equation. -/
private theorem ct_write320_eq {m k : Nat} {a ct : Vector UInt8 1088} {b : Vector UInt8 m}
    (_hk : k < 3)
    (ha :
      if 320 * k = 0 ∧ 320 * (k + 1) - 320 * k = 1088 then a.toList = b.toList
      else
        a.toList =
          List.take (320 * k) ct.toList ++ b.toList ++
            List.drop (320 * k + (320 * (k + 1) - 320 * k)) ct.toList) :
    a.toList =
      List.take (320 * k) ct.toList ++ b.toList ++ List.drop (320 * k + 320) ct.toList := by
  rw [ite_eq_right (by omega)] at ha
  simpa only [show 320 * (k + 1) - 320 * k = 320 by omega] using ha

mp prove encryptUBlock by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  all_goals
    try
      simp only [encryptUBlock.Pre, encryptUBlock.Post, invNtt.Pre, invNtt.Post, samplePolyCBD2.Pre,
        samplePolyCBD2.Post, polyAdd.Pre, polyAdd.Post, encodeCompress10.Pre, encodeCompress10.Post,
        Slice.len, Slice.toList_ofVector, Vector.length_toList, List.length_take, List.length_drop,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  mp_case obligation => mp_arith
  mp_case
    pre.Millipede.Lib.Crypto.MlKem.encodeCompress10 =>
    rw [ite_eq_right (by omega)] at ‹if _ then _ else _›
    refine ⟨h_polyAdd.1, ?_⟩
    have hi3 : i < 3 := by omega
    clear hinv hsplit this h_invNtt h_samplePolyCBD2 h_polyAdd
    simp only [*, List.length_take, List.length_drop, Vector.length_toList, beq_iff_eq]
    omega
  mp_case loop_entry.i => simp
  mp_case loop_step.i =>
    first
    | omega
    | ( have hi3 : pref.length < 3 := by omega
        try clear hinv hsplit this
        try rw [ite_eq_right (by omega)] at ‹if _ then _ else _›
        simp only [*, Vector.length_toList, List.length_take, List.length_drop]
        first
        | omega
        | (constructor <;> omega))
    | ( rcases Range.split_usize (n := 3) (by with_reducible assumption) with ⟨rfl, _⟩
        simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one,
          List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton]
        refine
          slice_write_chunk_step
            (ChunkWriteHyp.mk (off := 320 * pref.length) (len := 320) (encodeCompress10Spec_len _)
              (by omega) hinv (flatten_map_len _ 320 _ fun _ => encodeCompress10Spec_len _) ?_)
        rw [ite_eq_right (by decide)]
        refine (ct_write320_eq (by omega) (by assumption)).trans ?_
        refine congrArg2 (· ++ ·) (congrArg2 (· ++ ·) rfl ?_) rfl
        refine h_encodeCompress10.trans (congrArg encodeCompress10Spec ?_)
        rw [polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd.2, h_invNtt.2, h_samplePolyCBD2.2,
          getElem!_pos u pref.length (by omega), UInt8.ofNat_toNat])
  mp_case loop_exit.i =>
    rw [length_range_usize, show (320 * 3 : Nat) = ctVOff from rfl] at hinv
    exact
      hinv.trans
        (flatten_range3_polyVec u fun j p =>
          encodeCompress10Spec
            (polyAddSpec (invNttSpec p) (samplePolyCBD2Spec rnd.toList (UInt8.ofNat (3 + j)))))
  all_goals
    first
    | trivial
    | omega
    | exact h_pre _ (by omega)
    | exact ⟨h_invNtt.1, h_samplePolyCBD2.1⟩

set_option mp.autoProve false in
-- Compute the ciphertext `v` polynomial and 4-bit compress it into a 128-byte slice.
private mp def encryptVBlock (t y : &Arr (Poly Secrecy.secret) 3)
  (m rnd : &Arr (Secret UInt8) seedBytes) (out : &mut [Secret UInt8]) requires
  PolyVecBound t ∧ PolyVecBound y ∧ out.len = poly4Bytes ensures
  out'.toList =
    encodeCompress4Spec
      (polyAddSpec
        (polyAddSpec (invNttSpec (innerProdNTTSpec (polyVecCoeffs t) (polyVecCoeffs y)))
          (samplePolyCBD2Spec rnd.toList 6))
        (decodeDecompress1Spec m.toList)) :
  Unit := do
  let mut accV := newZeroPoly ()
  innerProdNTT (&t) (&y) (&mut accV)
  invNtt (&mut accV)
  let mut e2 := newZeroPoly ()
  let mut mu := newZeroPoly ()
  let mut tmp := newZeroPoly ()
  let mut vSum := newZeroPoly ()
  samplePolyCBD2 (&rnd) 6 (&mut e2)
  decodeDecompress1 (&m) (&mut mu)
  let accFin := accV
  polyAdd (&accFin) (&e2) (&mut tmp)
  polyAdd (&tmp) (&mu) (&mut vSum)
  encodeCompress4 (&vSum) out

mp prove encryptVBlock by
  mp_vcgen
  all_goals
    try
      simp only [encryptVBlock.Pre, encryptVBlock.Post, innerProdNTT.Pre, innerProdNTT.Post,
        invNtt.Pre, invNtt.Post, samplePolyCBD2.Pre, samplePolyCBD2.Post, decodeDecompress1.Pre,
        decodeDecompress1.Post, polyAdd.Pre, polyAdd.Post, encodeCompress4.Pre,
        encodeCompress4.Post, Slice.len, Slice.toList_ofVector, Slice.toList_toVector, Nat.sub_zero,
        eq_self_iff_true, true_and, and_true, if_true, Scalar.bound_usize, sizeMax,
        UInt8.reduceToNat] at *
  mp_case obligation => mp_arith
  mp_case post =>
    first
    | omega
    | (constructor <;> omega)
    | ( try clear h_encodeCompress4
        try simp only [*, Vector.length_toList]
        first
        | omega
        | (constructor <;> omega))
    | ( have ht := polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd.2
        have hv := polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd_2.2
        simp only [*, h_invNtt.2, h_innerProdNTT.2, h_samplePolyCBD2.2, h_decodeDecompress1.2])
  all_goals
    first
    | trivial
    | omega
    | exact ⟨h_pre.1, h_pre.2.1⟩
    | exact h_innerProdNTT.1
    | exact ⟨h_invNtt.1, h_samplePolyCBD2.1⟩
    | exact ⟨h_polyAdd.1, h_decodeDecompress1.1⟩
    | ( refine ⟨h_polyAdd_2.1, ?_⟩
        simp only [*, beq_iff_eq])

set_option mp.autoProve false in
-- FIPS 203 Algorithm 14 (`K-PKE.Encrypt`).
public mp def kpkeEncrypt (ekPke : &Arr UInt8 ekBytes) (m r : &Arr (Secret UInt8) seedBytes)
  (ct : &mut Arr (Secret UInt8) ctBytes) ensures
  ct'.toList = kPkeEncryptSpec ekPke.toList m.toList r.toList : Unit := do
  let zeroP := newZeroPoly ()
  let mut t : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  decodePolyVec12 (&ekPke) (&mut t)
  let mut rho : Arr UInt8 seedBytes := .replicate _ 0
  copySlice (&mut rho[0...<seedBytes]) (&ekPke[dkPkeBytes...<ekBytes])
  let mut y : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  sampleVecCBD2 (&r) 0 (&mut y)
  let mut u : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  matVecMulNTT (&rho) true (&y) (&mut u)
  encryptUBlock (&u) (&r) (&mut ct)
  encryptVBlock (&t) (&y) (&m) (&r) (&mut ct[ctVOff...<ctBytes])

mp prove kpkeEncrypt by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [kpkeEncrypt.Post, decodePolyVec12.Pre, decodePolyVec12.Post, copySlice.Pre,
        copySlice.Post, sampleVecCBD2.Pre, sampleVecCBD2.Post, matVecMulNTT.Pre, matVecMulNTT.Post,
        encryptUBlock.Pre, encryptUBlock.Post, encryptVBlock.Pre, encryptVBlock.Post, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case post =>
    first
    | decide
    | omega
    | ( try clear h_encryptUBlock h_encryptVBlock
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( rw [vec_pack_suffix h_encryptUBlock (by assumption)]
        simp only [*, h_encryptVBlock, h_matVecMulNTT.2, h_sampleVecCBD2.2, h_decodePolyVec12.2,
          h_copySlice, kPkeEncryptSpec, dkPkeBytes, seedBytes, UInt8.reduceToNat])
  all_goals
    first
    | trivial
    | decide
    | omega
    | exact h_sampleVecCBD2.1
    | exact h_matVecMulNTT.1
    | ( refine ⟨h_decodePolyVec12.1, h_sampleVecCBD2.1, ?_⟩
        try clear h_encryptUBlock
        simp only [*, List.length_take, List.length_drop, Vector.length_toList]
        decide)
    | ( try clear h_encryptUBlock
        try clear h_encryptVBlock
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- Accumulate `∑ i < 3, s[i] * ntt(u[i])` during `K-PKE.Decrypt`.
private mp def decryptAccumU (dkPke : &Arr (Secret UInt8) dkPkeBytes) (ct : &Arr UInt8 ctBytes)
  (acc : &mut Poly Secrecy.secret) ensures
  PolyBound acc' ∧
    polyCoeffs acc' =
      (List.finRange 3).foldl
        (fun a (i : Fin 3) =>
          polyAddSpec a
            (mulNttsSpec
              (byteDecode12Spec ((dkPke.toList.drop (poly12Bytes * i.val)).take poly12Bytes))
              (nttSpec
                (decodeDecompress10Spec
                  ((ct.toList.drop (poly10Bytes * i.val)).take poly10Bytes)))))
        zeroPolySpec :
  Unit := do
  let mut ctSecU := zeroSec320 ()
  zeroPoly (&mut acc)
  let mut u := newZeroPoly ()
  let mut s := newZeroPoly ()
  let mut prod := newZeroPoly ()
  for i in 0...<3
      invariant pref _ =>
      PolyBound acc' ∧
        polyCoeffs acc' =
          (List.range pref.length).foldl
            (fun a j =>
              polyAddSpec a
                (mulNttsSpec
                  (byteDecode12Spec ((dkPke.toList.drop (poly12Bytes * j)).take poly12Bytes))
                  (nttSpec
                    (decodeDecompress10Spec
                      ((ct.toList.drop (poly10Bytes * j)).take poly10Bytes)))))
            zeroPolySpec do
    widenSlice (&mut ctSecU[0...<poly10Bytes]) (&ct[poly10Bytes * i...<poly10Bytes * (i + 1)])
    decodeDecompress10 (&ctSecU[0...<poly10Bytes]) (&mut u)
    ntt (&mut u)
    byteDecode12 (&dkPke[poly12Bytes * i...<poly12Bytes * (i + 1)]) (&mut s)
    mulNtts (&s) (&u) (&mut prod)
    let accCur := acc
    polyAdd (&accCur) (&prod) (&mut acc)

mp prove decryptAccumU by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 3) (by with_reducible assumption)
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by omega)] at *)
  all_goals
    try
      simp only [decryptAccumU.Post, widenSlice.Pre, widenSlice.Post, decodeDecompress10.Pre,
        decodeDecompress10.Post, byteDecode12.Pre, byteDecode12.Post, zeroPoly.Pre, zeroPoly.Post,
        ntt.Pre, ntt.Post, mulNtts.Pre, mulNtts.Post, polyAdd.Pre, polyAdd.Post, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, List.length_take, List.length_drop,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  mp_case obligation => mp_arith
  mp_case loop_entry.i => exact ⟨h_zeroPoly.1, h_zeroPoly.2⟩
  mp_case loop_step.i =>
    first
    | omega
    | ( have hlen := congrArg List.length (by assumption : _ = ctSecU'.toList)
        rw [hlen, Vector.length_toList]
        first
        | omega
        | (constructor <;> omega))
    | ( have hlen := congrArg List.length (by assumption : _ = List.take _ _)
        simp only [hlen, List.length_take, List.length_drop, Vector.length_toList]
        first
        | omega
        | (constructor <;> omega))
    | ( rcases Range.split_usize (n := 3) (by with_reducible assumption) with ⟨rfl, _⟩
        refine ⟨h_polyAdd.1, ?_⟩
        rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil, polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd.2,
          hinv.2, h_mulNtts.2, h_byteDecode12.2, h_ntt.2, h_decodeDecompress10.2]
        try clear hinv hsplit this
        simp only [*, show 384 * (pref.length + 1) - 384 * pref.length = 384 by omega,
          show 320 * (pref.length + 1) - 320 * pref.length = 320 by omega])
  mp_case loop_exit.i =>
    refine ⟨hinv.1, ?_⟩
    rw [hinv.2, length_range_usize, foldl_range3_eq_finRange3]
  all_goals
    first
    | trivial
    | omega
    | exact h_decodeDecompress10.1
    | exact ⟨h_byteDecode12.1, h_ntt.1⟩
    | exact ⟨hinv.1, h_mulNtts.1⟩
    | ( have hi3 : i < 3 := by omega
        try clear hinv hsplit this
        simp only [*, Vector.length_toList, List.length_take, List.length_drop, beq_iff_eq]
        first
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- FIPS 203 Algorithm 15 (`K-PKE.Decrypt`).
public mp def kpkeDecrypt (dkPke : &Arr (Secret UInt8) dkPkeBytes) (ct : &Arr UInt8 ctBytes)
  (mOut : &mut Arr (Secret UInt8) seedBytes) ensures
  mOut'.toList = kPkeDecryptSpec dkPke.toList ct.toList : Unit := do
  let mut acc := newZeroPoly ()
  decryptAccumU (&dkPke) (&ct) (&mut acc)
  invNtt (&mut acc)
  let mut ctSecV := zeroSec128 ()
  widenSlice (&mut ctSecV[0...<poly4Bytes]) (&ct[ctVOff...<ctBytes])
  let mut v := newZeroPoly ()
  decodeDecompress4 (&ctSecV[0...<poly4Bytes]) (&mut v)
  let mut w := newZeroPoly ()
  let accFin := acc
  polySub (&v) (&accFin) (&mut w)
  encodeCompress1 (&w) (&mut mOut)

mp prove kpkeDecrypt by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [kpkeDecrypt.Post, decryptAccumU.Pre, decryptAccumU.Post, invNtt.Pre, invNtt.Post,
        widenSlice.Pre, widenSlice.Post, decodeDecompress4.Pre, decodeDecompress4.Post, polySub.Pre,
        polySub.Post, encodeCompress1.Pre, encodeCompress1.Post, zeroSec128.Pre, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case post =>
    first
    | decide
    | omega
    | ( try clear h_decryptAccumU h_invNtt h_decodeDecompress4 h_polySub h_encodeCompress1
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( rw [h_encodeCompress1, polyCoeffs_polySub (ℓ := Secrecy.secret) h_polySub.2,
          h_decodeDecompress4.2, h_invNtt.2, h_decryptAccumU.2]
        clear h_encodeCompress1 h_polySub h_decodeDecompress4 h_invNtt h_decryptAccumU
        simp only [*, h_widenSlice, kPkeDecryptSpec, ctVOff, poly4Bytes])
  all_goals
    first
    | trivial
    | decide
    | omega
    | exact h_decryptAccumU.1
    | exact ⟨h_decodeDecompress4.1, h_invNtt.1⟩
    | exact h_polySub.1
    | ( try clear h_decryptAccumU
        try clear h_invNtt
        try clear h_decodeDecompress4
        try clear h_polySub
        try clear h_encodeCompress1
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append, beq_iff_eq]
        first
        | decide
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- FIPS 203 Algorithm 16 (`ML-KEM.KeyGen_internal`).
public mp def mlKemKeyGenInternal (d z : &Arr (Secret UInt8) seedBytes)
  (ek : &mut Arr UInt8 ekBytes) (dk : &mut Arr (Secret UInt8) dkBytes) ensures
  (ek'.toList, dk'.toList) = mlKemKeyGenInternalSpec d.toList z.toList : Unit := do
  let mut dkPke := zeroSec1152 ()
  kpkeKeyGen (&d) (&mut ek) (&mut dkPke)
  copySlice (&mut dk[0...<dkPkeBytes]) (&dkPke[0...<dkPkeBytes])
  let mut h : Arr UInt8 seedBytes := .replicate _ 0
  Sha3.sha3_256 (&ek[0...<ekBytes]) (&mut h)
  widenSlice (&mut dk[dkPkeBytes...<dkHOff]) (&ek[0...<ekBytes])
  widenSlice (&mut dk[dkHOff...<dkZOff]) (&h[0...<seedBytes])
  copySlice (&mut dk[dkZOff...<dkBytes]) (&z[0...<seedBytes])

mp prove mlKemKeyGenInternal by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [mlKemKeyGenInternal.Post, kpkeKeyGen.Pre, kpkeKeyGen.Post, copySlice.Pre,
        copySlice.Post, Sha3.sha3_256.Pre, Sha3.sha3_256.Post, widenSlice.Pre, widenSlice.Post,
        zeroSec1152.Pre, Slice.len, Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case post =>
    try
      dsimp only [mlKemKeyGenInternalSpec]
      rw [← h_kpkeKeyGen]
      refine Prod.ext rfl ?_
      dsimp only
      simp only [Nat.zero_add, Nat.sub_zero, show 2368 + (2400 - 2368) = 2400 from rfl] at *
      have hp1 :=
        take_slice_write_0 (l0 := dk.toList) (n := 1152) (by assumption)
          (by
            clear h_kpkeKeyGen h_sha3_256
            simp only [*, Vector.length_toList, List.length_take, List.length_drop]
            try decide)
      have hp2 :=
        take_slice_write_next (n := 2336) hp1 (by assumption)
          (by
            clear h_kpkeKeyGen h_sha3_256
            simp only [*, Vector.length_toList, List.length_take, List.length_drop]
            try decide)
      have hp3 :=
        take_slice_write_next (n := 2368) hp2 (by assumption)
          (by
            clear h_kpkeKeyGen h_sha3_256
            simp only [*, List.length_append, Vector.length_toList, List.length_take,
              List.length_drop]
            try decide)
      rw [vec_pack_suffix hp3 (by assumption)]
      simp only [*, h_copySlice, h_widenSlice, h_widenSlice_2, h_copySlice_2, h_sha3_256]
  all_goals
    first
    | trivial
    | decide
    | omega
    | ( try clear h_kpkeKeyGen
        try clear h_sha3_256
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal`), returning `false` if `ek` fails modulus validation.
public mp def mlKemEncapsInternal (ek : &Arr UInt8 ekBytes) (m : &Arr (Secret UInt8) seedBytes)
  (kOut : &mut Arr (Secret UInt8) seedBytes) (ctOut : &mut Arr UInt8 ctBytes) ensures
  (result = checkEkModulusSpec ek.toList) ∧
    (if result then mlKemEncapsInternalSpec ek.toList m.toList = some (kOut'.toList, ctOut'.toList)
    else mlKemEncapsInternalSpec ek.toList m.toList = none) :
  Bool := do
  if !checkEkModulus (&ek) then
    return false
  let mut h : Arr UInt8 seedBytes := .replicate _ 0
  Sha3.sha3_256 (&ek[0...<ekBytes]) (&mut h)
  let mut hSec : Arr (Secret UInt8) seedBytes := .replicate _ 0
  widenSlice (&mut hSec[0...<seedBytes]) (&h[0...<seedBytes])
  let mut kr : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&m[0...<seedBytes]) (&hSec[0...<seedBytes]) (&mut kr)
  copySlice (&mut kOut[0...<seedBytes]) (&kr[0...<seedBytes])
  let mut r : Arr (Secret UInt8) seedBytes := .replicate _ 0
  copySlice (&mut r[0...<seedBytes]) (&kr[seedBytes...<64])
  let mut ctSec := zeroSec1088 ()
  kpkeEncrypt (&ek) (&m) (&r) (&mut ctSec)
  declassifySlice (&mut ctOut[0...<ctBytes]) (&ctSec[0...<ctBytes])
  return true

mp prove mlKemEncapsInternal by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [mlKemEncapsInternal.Post, mlKemEncapsInternalSpec, checkEkModulus.Pre,
        checkEkModulus.Post, Sha3.sha3_256.Pre, Sha3.sha3_256.Post, widenSlice.Pre, widenSlice.Post,
        sha3_512Two.Pre, sha3_512Two.Post, copySlice.Pre, copySlice.Post, kpkeEncrypt.Pre,
        kpkeEncrypt.Post, declassifySlice.Pre, declassifySlice.Post, zeroSec1088.Pre, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case
    post.then =>
    have hchk : checkEkModulusSpec ek.toList = false := by simpa [h_checkEkModulus] using h_then
    rw [hchk]
    exact ⟨rfl, rfl⟩
  mp_case post.else =>
    first
    | decide
    | omega
    | ( try clear h_sha3_256 h_sha3_512Two h_kpkeEncrypt
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( have hchk : checkEkModulusSpec ek.toList = true := by
          have h1 : ∃ b : Bool, b = checkEkModulusSpec ek.toList ∧ ¬(!b) = true :=
            ⟨_, h_checkEkModulus, by assumption⟩
          rcases h1 with ⟨b, hb1, hb2⟩
          rw [← hb1]
          simpa using hb2
        rw [hchk]
        refine ⟨rfl, ?_⟩
        simp only [ite_true, Option.some.injEq, Prod.mk.injEq, *, h_declassifySlice, h_kpkeEncrypt,
          h_copySlice, h_copySlice_2, h_sha3_512Two, h_widenSlice, h_sha3_256, List.drop_zero,
          Nat.sub_zero, seedBytes])
  all_goals
    first
    | trivial
    | decide
    | omega
    | ( try clear h_sha3_256
        try clear h_sha3_512Two
        try clear h_kpkeEncrypt
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- Validate `dk` hash and embedded `ek` modulus, extracting `ekPub`, `hStored`, and `zSec`.
private mp def mlKemDecapsValidate (dk : &Arr (Secret UInt8) dkBytes)
  (ekPub : &mut Arr UInt8 ekBytes) (hStored zSec : &mut Arr (Secret UInt8) seedBytes) ensures
  (result = mlKemDecapsValidSpec dk.toList) ∧
    ekPub'.toList = (dk.toList.drop dkPkeBytes).take ekBytes ∧
    hStored'.toList = (dk.toList.drop dkHOff).take seedBytes ∧
    zSec'.toList = (dk.toList.drop dkZOff).take seedBytes :
  Bool := do
  -- `ek` embedded in `dk` is the public encapsulation key needed by `SampleNTT` and key validation.
  declassifySlice (&mut ekPub[0...<ekBytes]) (&dk[dkPkeBytes...<dkHOff])
  let mut hCalc : Arr UInt8 seedBytes := .replicate _ 0
  Sha3.sha3_256 (&ekPub[0...<ekBytes]) (&mut hCalc)
  copySlice (&mut hStored[0...<seedBytes]) (&dk[dkHOff...<dkZOff])
  copySlice (&mut zSec[0...<seedBytes]) (&dk[dkZOff...<dkBytes])
  let neqFlag := ctNeqSlice (&hStored[0...<seedBytes]) (&hCalc[0...<seedBytes])
  if declassify neqFlag != 0 || !checkEkModulus (&ekPub) then
    return false
  return true

/-- Relate the `ctNeqSlice` flag to equality between two byte lists. -/
private theorem ctNeq_zero_iff {f : UInt8} {xs ys : List UInt8}
    (hf : f.toNat = if xs = ys then 0 else 1) : f = 0 ↔ ys = xs := by
  constructor
  · intro hf0
    rw [hf0] at hf
    by_cases he : xs = ys
    · exact he.symm
    · simp [he] at hf
  · intro he
    have h0 : f.toNat = 0 := by rw [hf, ite_eq_left he.symm]
    rw [← UInt8.ofNat_toNat (x := f), h0]
    rfl

mp prove mlKemDecapsValidate by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [mlKemDecapsValidate.Post, mlKemDecapsValidSpec, declassifySlice.Pre,
        declassifySlice.Post, Sha3.sha3_256.Pre, Sha3.sha3_256.Post, copySlice.Pre, copySlice.Post,
        ctNeqSlice.Pre, ctNeqSlice.Post, checkEkModulus.Pre, checkEkModulus.Post, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case post =>
    try
      first
      | exact False.elim (‹¬True› trivial)
      | ( refine
            ⟨?_, by simp only [*, h_declassifySlice], by simp only [*, h_copySlice], by
              simp only [*, h_copySlice_2]⟩
          have hf_iff := ctNeq_zero_iff h_ctNeqSlice
          simp only [*, h_copySlice, h_sha3_256, h_declassifySlice,
            show 2336 - 1152 = 1184 from rfl, show 2368 - 2336 = 32 from rfl] at hf_iff
          try simp only [*, h_declassifySlice, show 2336 - 1152 = 1184 from rfl] at h_checkEkModulus
          first
          | ( have hne :
                Sha3.sha3_256Spec ((dk.toList.drop 1152).take 1184) ≠
                  (dk.toList.drop 2336).take 32 := by
                intro he
                have h0 := hf_iff.mpr he
                simp [h0] at h_then
              simp [hne])
          | ( have hchk : checkEkModulusSpec ((dk.toList.drop 1152).take 1184) = false := by
                rw [← h_checkEkModulus]
                simpa using h_then
              simp [hchk])
          | ( have heq_h := hf_iff.mp (by simpa using h_else)
              have hchk : checkEkModulusSpec ((dk.toList.drop 1152).take 1184) = true := by
                rw [← h_checkEkModulus]
                simpa using h_else_2
              simp [heq_h, hchk]))
  all_goals
    first
    | trivial
    | decide
    | omega
    | exact False.elim (‹¬True› trivial)
    | ( try clear h_sha3_256
        try clear h_ctNeqSlice
        try clear h_checkEkModulus
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- Branchlessly select `kr[0..32]` when `neq = 0` or `kBar` when `neq = 1`.
private mp def ctSelectKey32 (kr : &Arr (Secret UInt8) 64) (kBar : &Arr (Secret UInt8) seedBytes)
  (neq : Secret UInt8) (kOut : &mut Arr (Secret UInt8) seedBytes) requires neq = 0 ∨ neq = 1 ensures
  kOut'.toList = if neq == 0 then kr.toList.take seedBytes else kBar.toList : Unit := do
  let mask : Secret UInt8 := 0 -% neq
  for i in 0...<seedBytes
      invariant pref _ =>
      kOut'.toList.take pref.length =
        (if neq == 0 then kr.toList.take seedBytes else kBar.toList).take pref.length do
    let kp := kr[i]
    kOut[i] := kp ^^^ ((kp ^^^ kBar[i]) &&& mask)

mp prove ctSelectKey32 by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
  all_goals try simp only [ctSelectKey32.Pre, ctSelectKey32.Post] at *
  mp_case obligation => mp_arith
  mp_case loop_entry.i => rfl
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 32) ‹_› with ⟨rfl, _⟩
    simp only [List.length_append, List.length_singleton]
    have h01 : neq = 0 ∨ neq = 1 := by
      rcases h_pre with h | h
      · exact Or.inl (UInt8.toNat_inj.mp h)
      · exact Or.inr (UInt8.toNat_inj.mp h)
    refine Millipede.Lib.Proof.slice_copy_step ⟨by omega, ?_, ?_, hinv⟩
    · split <;> simp only [List.length_take, Vector.length_toList, seedBytes] <;> omega
    · rw [xor_select_u8 _ _ neq h01]
      split
      · simp only [List.getElem_take, Vector.getElem_toList]
      · simp only [Vector.getElem_toList]
  mp_case loop_exit.i =>
    rw [length_range_usize] at hinv
    have h01 : neq = 0 ∨ neq = 1 := by
      rcases h_pre with h | h
      · exact Or.inl (UInt8.toNat_inj.mp h)
      · exact Or.inr (UInt8.toNat_inj.mp h)
    have hbeq : (neq == 0) = (neq.toNat == 0) := by rcases h01 with rfl | rfl <;> rfl
    rw [hbeq] at hinv
    have h1 : kOut'.toList.length ≤ 32 := by simp [Vector.length_toList]
    have h2 : (if neq.toNat == 0 then kr.toList.take seedBytes else kBar.toList).length ≤ 32 := by
      split <;> simp [Vector.length_toList, seedBytes]
    exact list_eq_of_take_eq h1 h2 hinv
  all_goals
    first
    | trivial
    | omega

set_option mp.autoProve false in
-- Core Fujisaki-Okamoto re-encapsulation and branchless implicit rejection for `ML-KEM.Decaps_internal`.
private mp def mlKemDecapsCore (dkPke : &Arr (Secret UInt8) dkPkeBytes) (ekPub : &Arr UInt8 ekBytes)
  (hStored zSec : &Arr (Secret UInt8) seedBytes) (ct : &Arr UInt8 ctBytes)
  (kOut : &mut Arr (Secret UInt8) seedBytes) ensures
  kOut'.toList =
      (let mPrime := kPkeDecryptSpec dkPke.toList ct.toList
       let kr := Sha3.sha3_512Spec (mPrime ++ hStored.toList)
       let ctPrime := kPkeEncryptSpec ekPub.toList mPrime ((kr.drop seedBytes).take seedBytes)
       let kBar := Sha3.shake256Spec (zSec.toList ++ ct.toList) seedBytes
       if ctPrime == ct.toList then kr.take seedBytes else kBar) :
  Unit := do
  let mut mPrime : Arr (Secret UInt8) seedBytes := .replicate _ 0
  kpkeDecrypt (&dkPke) (&ct) (&mut mPrime)
  let mut kr : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&mPrime[0...<seedBytes]) (&hStored[0...<seedBytes]) (&mut kr)
  let mut rPrime : Arr (Secret UInt8) seedBytes := .replicate _ 0
  copySlice (&mut rPrime[0...<seedBytes]) (&kr[seedBytes...<64])
  let mut ctSec := zeroSec1088 ()
  kpkeEncrypt (&ekPub) (&mPrime) (&rPrime) (&mut ctSec)
  let mut ctPub := zeroSec1088 ()
  widenSlice (&mut ctPub[0...<ctBytes]) (&ct[0...<ctBytes])
  let mut kBar : Arr (Secret UInt8) seedBytes := .replicate _ 0
  shake256Two (&zSec[0...<seedBytes]) (&ctPub[0...<ctBytes]) (&mut kBar[0...<seedBytes])
  let neq := ctNeqSlice (&ctSec[0...<ctBytes]) (&ct[0...<ctBytes])
  ctSelectKey32 (&kr) (&kBar) neq (&mut kOut)

mp prove mlKemDecapsCore by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [mlKemDecapsCore.Post, kpkeDecrypt.Pre, kpkeDecrypt.Post, sha3_512Two.Pre,
        sha3_512Two.Post, copySlice.Pre, copySlice.Post, kpkeEncrypt.Pre, kpkeEncrypt.Post,
        widenSlice.Pre, widenSlice.Post, shake256Two.Pre, shake256Two.Post, ctNeqSlice.Pre,
        ctNeqSlice.Post, ctSelectKey32.Pre, ctSelectKey32.Post, zeroSec1088.Pre, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case post =>
    first
    | decide
    | omega
    | ( try
          clear h_kpkeDecrypt h_sha3_512Two h_kpkeEncrypt h_shake256Two h_ctNeqSlice h_ctSelectKey32
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( simp only [*, h_ctSelectKey32, h_ctNeqSlice, h_shake256Two, h_widenSlice, h_kpkeEncrypt,
          h_copySlice, h_sha3_512Two, h_kpkeDecrypt, Vector.length_toList, List.drop_zero,
          Nat.sub_zero, seedBytes]
        by_cases h :
            kPkeEncryptSpec ekPub.toList (kPkeDecryptSpec dkPke.toList ct.toList)
                (((Sha3.sha3_512Spec
                          (kPkeDecryptSpec dkPke.toList ct.toList ++ hStored.toList)).drop
                      32).take
                  32) =
              ct.toList <;>
          simp [h])
  all_goals
    first
    | trivial
    | decide
    | omega
    | ( rw [h_ctNeqSlice]
        split <;> simp)
    | ( try clear h_kpkeDecrypt
        try clear h_sha3_512Two
        try clear h_kpkeEncrypt
        try clear h_shake256Two
        try clear h_ctNeqSlice
        try clear h_ctSelectKey32
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))

set_option mp.autoProve false in
-- FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal`) with `dk` hash validation and branchless implicit rejection.
public mp def mlKemDecapsInternal (dk : &Arr (Secret UInt8) dkBytes) (ct : &Arr UInt8 ctBytes)
  (kOut : &mut Arr (Secret UInt8) seedBytes) ensures
  (result = mlKemDecapsValidSpec dk.toList) ∧
    (if result then mlKemDecapsInternalSpec dk.toList ct.toList = some kOut'.toList
    else mlKemDecapsInternalSpec dk.toList ct.toList = none) :
  Bool := do
  let mut ekPub := zeroPub1184 ()
  let mut hStored : Arr (Secret UInt8) seedBytes := .replicate _ 0
  let mut zSec : Arr (Secret UInt8) seedBytes := .replicate _ 0
  if !mlKemDecapsValidate (&dk) (&mut ekPub) (&mut hStored) (&mut zSec) then
    return false
  let mut dkPke := zeroSec1152 ()
  copySlice (&mut dkPke[0...<dkPkeBytes]) (&dk[0...<dkPkeBytes])
  mlKemDecapsCore (&dkPke) (&ekPub) (&hStored) (&zSec) (&ct) (&mut kOut)
  return true

mp prove mlKemDecapsInternal by
  mp_vcgen
  all_goals
    repeat
      (first
        | rw [if_pos (by decide)] at *
        | rw [if_neg (by decide)] at *)
  all_goals
    try
      simp only [zeroPub1184.Pre, zeroSec1152.Pre, mlKemDecapsValidate.Pre,
        mlKemDecapsValidate.Post, copySlice.Pre, copySlice.Post, mlKemDecapsCore.Pre,
        mlKemDecapsCore.Post, mlKemDecapsInternal.Post, mlKemDecapsInternalSpec, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case
    post.then =>
    have hf : mlKemDecapsValidSpec dk.toList = false := by
      simpa [h_mlKemDecapsValidate.1] using h_then
    rw [hf]
    exact ⟨rfl, rfl⟩
  mp_case post.else =>
    first
    | decide
    | omega
    | ( try clear h_mlKemDecapsValidate
        try clear h_mlKemDecapsCore
        try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))
    | ( rcases h_mlKemDecapsValidate with ⟨hv, hrest⟩
        rcases hrest with ⟨hek, hrest2⟩
        rcases hrest2 with ⟨hh, hz⟩
        have ht : mlKemDecapsValidSpec dk.toList = true := by simpa [hv] using h_else
        rw [ht]
        refine ⟨rfl, ?_⟩
        simp only [ite_true, Option.some.injEq, *, h_mlKemDecapsCore, h_copySlice, hek, hh, hz,
          dkPkeBytes, ekBytes, dkHOff, dkZOff, seedBytes, List.drop_zero])
  all_goals
    first
    | trivial
    | decide
    | omega
    | ( try
          simp only [*, Vector.length_toList, List.length_take, List.length_drop,
            List.length_append]
        first
        | decide
        | omega
        | (constructor <;> omega))

end Millipede.Lib.Crypto.MlKem

mp unit
