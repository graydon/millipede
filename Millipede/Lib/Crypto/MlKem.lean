module
public import Millipede.Meta
public import Millipede.Lib.Crypto.MlKemNtt
public import Millipede.Lib.Crypto.MlKemSpec
public import Millipede.Lib.Crypto.Sha3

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
mp def inline toByteMask (w : Labeled ℓ UInt64)
    ensures result = (w &&& 0xFF) : Labeled ℓ UInt8 :=
  (w &&& 0xFF).toUInt8

mp prove toByteMask by
  intro w
  mp_vcgen
  all_goals
    first
    | (simp only [toByteMask.Post]; rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (and_ff_lt w)]; rfl)
    | (exfalso; have := and_ff_lt w; contradiction)

set_option mp.autoProve false in
-- Copy bytes between same-length slices (`≤ 2048` bytes).
mp def copySlice (dst : &mut [Labeled ℓ UInt8]) (src : &[Labeled ℓ UInt8])
    requires src.len = dst.len ∧ dst.len ≤ 2048
    ensures dst'.toList = src.toList : Unit := do
  for i in 0...<min dst.len 2048 invariant pref _ =>
      dst'.toList.take pref.length = src.toList.take pref.length do
    dst[i] := src[i]

mp prove copySlice by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [copySlice.Pre, Slice.len, decide_eq_true_eq] at *
    omega
  mp_case loop_entry.i => try simp [List.take_zero]
  mp_case loop_step.i.then =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [copySlice.Pre, Slice.len, decide_eq_true_eq, length_range_usize] at *
    exact list_take_ge_eq _ _ pref.length _ (by simp only [Vector.length_toList]; omega) (by omega) hinv
  mp_case loop_step.i.else =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try simp only [copySlice.Pre, Slice.len, decide_eq_true_eq, Nat.zero_add,
      List.length_append, List.length_singleton] at *
    exact slice_copy_step _ _ _ (by omega) (by omega) _ rfl hinv
  mp_case loop_exit =>
    try simp only [copySlice.Pre, copySlice.Post, Slice.len, length_range_usize] at *
    exact slice_copy_exit _ _ (by omega) (by omega) hinv

set_option mp.autoProve false in
-- Promote public slice bytes into a secret slice (`≤ 2048` bytes).
mp def widenSlice (dst : &mut [Secret UInt8]) (src : &[UInt8])
    requires src.len = dst.len ∧ dst.len ≤ 2048
    ensures dst'.toList = src.toList : Unit := do
  for i in 0...<min dst.len 2048 invariant pref _ =>
      dst'.toList.take pref.length = src.toList.take pref.length do
    let s : Secret UInt8 := src[i]
    dst[i] := s

mp prove widenSlice by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [widenSlice.Pre, Slice.len, decide_eq_true_eq] at *
    omega
  mp_case loop_entry.i => try simp [List.take_zero]
  mp_case loop_step.i.then =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [widenSlice.Pre, Slice.len, decide_eq_true_eq, length_range_usize] at *
    exact list_take_ge_eq _ _ pref.length _ (by simp only [Vector.length_toList]; omega) (by omega) hinv
  mp_case loop_step.i.else =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try simp only [widenSlice.Pre, Slice.len, decide_eq_true_eq, Nat.zero_add,
      List.length_append, List.length_singleton] at *
    exact slice_copy_step _ _ _ (by omega) (by omega) _ rfl hinv
  mp_case loop_exit =>
    try simp only [widenSlice.Pre, widenSlice.Post, Slice.len, length_range_usize] at *
    exact slice_copy_exit _ _ (by omega) (by omega) hinv

set_option mp.autoProve false in
-- Declassify secret bytes into a public output slice (ciphertext or public key per FIPS 203).
mp def declassifySlice (dst : &mut [UInt8]) (src : &[Secret UInt8])
    requires src.len = dst.len ∧ dst.len ≤ 2048
    ensures dst'.toList = src.toList : Unit := do
  for i in 0...<min dst.len 2048 invariant pref _ =>
      dst'.toList.take pref.length = src.toList.take pref.length do
    dst[i] := declassify (src[i])

mp prove declassifySlice by
  mp_vcgen
  try mp_case obligation =>
    exfalso
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [declassifySlice.Pre, Slice.len, decide_eq_true_eq] at *
    omega
  mp_case loop_entry.i => try simp [List.take_zero]
  mp_case loop_step.i.then =>
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [declassifySlice.Pre, Slice.len, decide_eq_true_eq, length_range_usize] at *
    exact list_take_ge_eq _ _ pref.length _ (by simp only [Vector.length_toList]; omega) (by omega) hinv
  mp_case loop_step.i.else =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try simp only [declassifySlice.Pre, Slice.len, decide_eq_true_eq, Nat.zero_add,
      List.length_append, List.length_singleton] at *
    exact slice_copy_step _ _ _ (by omega) (by omega) _ rfl hinv
  mp_case loop_exit =>
    try simp only [declassifySlice.Pre, declassifySlice.Post, Slice.len, length_range_usize] at *
    exact slice_copy_exit _ _ (by omega) (by omega) hinv

/-! ## FIPS 202 wrappers via `Millipede.Lib.Crypto.Sha3` -/

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1153-byte buffer (strictly larger than `32 + 1120` so slicing never hits full length).
private mp def zeroLab1153 (_u : Unit) ensures True : Arr (Labeled ℓ UInt8) 1153 := do
  let a : Arr (Labeled ℓ UInt8) 1153 := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroLab1153 by mp_vcgen; all_goals first | trivial | simp [zeroLab1153.Post]

-- Two-part SHA3-512 hash (`G` in FIPS 203).
set_option maxRecDepth 65536 in
set_option mp.autoProve false in
mp def sha3_512Two (in1 in2 : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) 64)
    requires in1.len = 32 ∧ in2.len ≤ 64
    ensures out'.toList = Sha3.sha3_512Spec (in1.toList ++ in2.toList) : Unit := do
  let mut buf : Arr (Labeled ℓ UInt8) 128 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      buf'.toList.take pref.length = in1.toList.take pref.length do
    buf[i] := in1[i]
  for j in 0...<min in2.len 64 invariant pref _ =>
      buf'.toList.take (32 + min pref.length in2.len) = in1.toList ++ in2.toList.take (min pref.length in2.len) do
    buf[32 + j] := in2[j]
  Sha3.sha3_512 (&buf[0...<32 + in2.len]) (&mut out)

set_option maxRecDepth 65536 in
mp prove sha3_512Two by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try clear hinv
    try have := Range.split_usize hsplit
    try simp only [sha3_512Two.Pre, Slice.len, decide_eq_true_eq, Nat.zero_add,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    try simp only [Vector.length_toList] at *
    omega
  mp_case loop_entry.i => try simp [List.take_zero]
  mp_case loop_step.i =>
    rcases Range.split_usize hsplit with ⟨rfl, _⟩
    try simp only [sha3_512Two.Pre, Slice.len, Nat.zero_add, List.length_append, List.length_singleton] at *
    exact slice_copy_step _ _ _ (by omega) (by omega) _ rfl hinv
  mp_case loop_entry.j =>
    try simp only [sha3_512Two.Pre, Slice.len, List.length_nil, Nat.zero_min, Nat.add_zero,
      List.take_zero, List.append_nil, length_range_usize] at *
    rw [hinv, List.take_of_length_le (by omega)]
  mp_case loop_step.j.then =>
    have := Range.split_usize hsplit
    try simp only [sha3_512Two.Pre, Slice.len, decide_eq_true_eq, length_range_usize] at *
    try rw [Nat.min_eq_right (by omega)] at *
    assumption
  mp_case loop_step.j.else =>
    rcases Range.split_usize hsplit with ⟨rfl, _⟩
    try simp only [sha3_512Two.Pre, Slice.len, decide_eq_true_eq, Nat.zero_add,
      List.length_append, List.length_singleton] at *
    try rw [Nat.min_eq_left (by omega)] at *
    exact concat_two_step buf' 32 in1.toList in2.toList (by omega) pref.length (by omega) (by omega) _ rfl ‹_›
  mp_case pre =>
    try simp only [sha3_512Two.Pre, Sha3.sha3_512.Pre, Slice.len,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    rw [if_neg (by omega)] at *
    have hlen := congrArg List.length ‹x.toList = _›
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hlen
    omega
  mp_case loop_exit.j =>
    try simp only [sha3_512Two.Pre, sha3_512Two.Post, Sha3.sha3_512.Post,
      Slice.len, Scalar.toNat_usize, Scalar.bound_usize, length_range_usize, sizeMax] at *
    first
    | omega
    | (rw [if_neg (by omega)] at ‹if _ then _ else _›
       simp only [Nat.sub_zero, List.drop_zero] at ‹x.toList = _›
       rw [Nat.min_eq_right (by omega), List.take_of_length_le (l := in2.toList) (by omega)] at hinv
       rw [h_sha3_512, ‹x.toList = _›, hinv])

-- Two-part SHAKE256 output up to 136 bytes (`J` and `PRF_2` in FIPS 203).
set_option maxRecDepth 65536 in
set_option mp.autoProve false in
mp def shake256Two (in1 in2 : &[Labeled ℓ UInt8]) (out : &mut [Labeled ℓ UInt8])
    requires in1.len = 32 ∧ in2.len ≤ 1120 ∧ out.len ≤ 136
    ensures out'.toList = Sha3.shake256Spec (in1.toList ++ in2.toList) out.len : Unit := do
  let mut buf := zeroLab1153 ()
  for i in 0...<32 invariant pref _ =>
      buf'.toList.take pref.length = in1.toList.take pref.length do
    buf[i] := in1[i]
  for j in 0...<min in2.len 1120 invariant pref _ =>
      buf'.toList.take (32 + min pref.length in2.len) = in1.toList ++ in2.toList.take (min pref.length in2.len) do
    buf[32 + j] := in2[j]
  Sha3.shake256 (&buf[0...<32 + in2.len]) out

set_option maxRecDepth 65536 in
mp prove shake256Two by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try clear hinv
    try have := Range.split_usize hsplit
    try simp only [shake256Two.Pre, Slice.len, decide_eq_true_eq, Nat.zero_add,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
    try simp only [Vector.length_toList] at *
    omega
  mp_case loop_entry.i => try simp [List.take_zero]
  mp_case loop_step.i =>
    rcases Range.split_usize hsplit with ⟨rfl, _⟩
    try simp only [shake256Two.Pre, Slice.len, Nat.zero_add, List.length_append, List.length_singleton] at *
    exact slice_copy_step _ _ _ (by omega) (by omega) _ rfl hinv
  mp_case loop_entry.j =>
    try simp only [shake256Two.Pre, Slice.len, List.length_nil, Nat.zero_min, Nat.add_zero,
      List.take_zero, List.append_nil, length_range_usize] at *
    rw [hinv, List.take_of_length_le (by omega)]
  mp_case loop_step.j.then =>
    have := Range.split_usize hsplit
    try simp only [shake256Two.Pre, Slice.len, decide_eq_true_eq, length_range_usize] at *
    try rw [Nat.min_eq_right (by omega)] at *
    assumption
  mp_case loop_step.j.else =>
    rcases Range.split_usize hsplit with ⟨rfl, _⟩
    try simp only [shake256Two.Pre, Slice.len, decide_eq_true_eq, Nat.zero_add,
      List.length_append, List.length_singleton] at *
    try rw [Nat.min_eq_left (by omega)] at *
    exact concat_two_step buf' 32 in1.toList in2.toList (by omega) pref.length (by omega) (by omega) _ rfl ‹_›
  mp_case pre =>
    first
    | trivial
    | (try simp only [shake256Two.Pre, Sha3.shake256.Pre, Slice.len,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Nat.sub_zero, and_true, true_and] at *
       repeat (first | rw [if_pos (by omega)] at * | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
       have hlen1 := congrArg List.length ‹_ = List.take _ _›
       have hlen2 := congrArg List.length ‹_ = Vector.toList _›
       simp only [List.length_take, List.length_drop, Vector.length_toList, Slice.toVector] at hlen1 hlen2
       omega)
  mp_case loop_exit.j =>
    try simp only [shake256Two.Pre, shake256Two.Post, Sha3.shake256.Post,
      Slice.len, Scalar.toNat_usize, Scalar.bound_usize, length_range_usize, sizeMax,
      Nat.sub_zero, and_true, true_and, if_true] at *
    repeat (first | rw [if_pos (by omega)] at * | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
    try simp only [Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero] at *
    first
    | omega
    | (have hlen := congrArg List.length ‹_ = Vector.toList _›
       simp only [Vector.length_toList, Slice.toVector] at hlen
       omega)
    | (simp only [Slice.len, List.drop_zero, Slice.toVector] at *
       rw [Nat.min_eq_right (by omega), List.take_of_length_le (l := in2.toList) (by omega)] at hinv
       simp_all)

/-! ## Compression, decompression, and serialization -/

set_option mp.autoProve false in
-- Constant-time FIPS 203 `Compress_d` via exact Barrett division for `d ∈ {1, 4, 10, 12}`.
public mp def inline compressD (d : UInt64) (x : Labeled ℓ UInt64)
    requires (d = 1 ∨ d = 4 ∨ d = 10 ∨ d = 12) ∧ x < q
    ensures result < 2 ^ d ∧ result = compressSpec d x : Labeled ℓ UInt64 :=
  ((((x <<< d) +% 1664) *% 5160670) >>> 34) &&& ((1 <<< d) -% 1)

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
public mp def inline decompressD (d : UInt64) (y : Labeled ℓ UInt64)
    requires 1 ≤ d ∧ d ≤ 12 ∧ y < 2 ^ d
    ensures result < q ∧ result = decompressSpec d y : Labeled ℓ UInt64 :=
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
    have hdm1 : (d - 1 : UInt64).toNat = d.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [show (1 : UInt64).toNat = 1 from rfl]; exact hd1)),
        show (1 : UInt64).toNat = 1 from rfl]
    omega

set_option mp.autoProve false in
-- Fill a polynomial with zeros (`PolyBound` and `zeroPolySpec` postcondition).
mp def zeroPoly (f : &mut Poly ℓ)
    ensures PolyBound f' ∧ polyCoeffs f' = zeroPolySpec : Unit := do
  for k in 0...<256 invariant pref _ =>
      ∀ m (hm : m < 256), m < pref.length → f'[m].toNat < q ∧ f'[m].toNat = 0 do
    f[k] := 0

mp prove zeroPoly by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 256) (by with_reducible assumption)
  all_goals try simp only [Scalar.bound_usize, sizeMax, id_eq] at *
  all_goals
    first
    | (simp only [zeroPoly.Post, PolyBound, length_range_usize] at *
       refine ⟨fun m hm => (hinv m hm (by omega)).1, polyCoeffs_eq_of_forall _ _ fun m hm => ?_⟩
       simp only [zeroPolySpec, Vector.getElem_replicate]
       exact (hinv m hm (by omega)).2)
    | (intro m _hm hlt; simp only [List.length_nil] at hlt; omega)
    | (simp only [List.length_nil] at *; omega)
    | (intro m hm hlt; simp only [Vector.getElem_set, List.length_append, List.length_singleton] at *
       split
       · simp
       · exact hinv m hm (by omega))
    | (exfalso; omega)

set_option mp.autoProve false in
-- Encode a polynomial in 12-bit form (`ByteEncode_12`).
public mp def byteEncode12 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8])
    requires out.len == 384
    ensures out'.toList = byteEncode12Spec (polyCoeffs f) : Unit := do
  for i in 0...<128 invariant pref _ =>
      out'.toList.length = 384 ∧
      ∀ k (_hk : k < 3 * pref.length), out'.toList[k]? = (byteEncode12Spec (polyCoeffs f))[k]? do
    let t0 := f[2 * i]
    let t1 := f[2 * i + 1]
    out[3 * i] := toByteMask t0
    out[3 * i + 1] := toByteMask (((t0 >>> 8) &&& 0x0F) ||| ((t1 &&& 0x0F) <<< 4))
    out[3 * i + 2] := toByteMask (t1 >>> 4)

mp prove byteEncode12 by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    try simp only [byteEncode12.Pre, Slice.len, beq_iff_eq, Scalar.toNat, Scalar.bound_usize,
      sizeMax, UInt64.reduceToNat, id_eq] at *
    try omega
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 128) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    rcases hinv with ⟨hlen, hinv⟩
    simp only [Vector.toList_set, List.length_set, List.length_append, List.length_singleton, Nat.zero_add] at *
    refine ⟨hlen, fun k hk => ?_⟩
    simp only [toByteMask.Post] at h_toByteMask h_toByteMask_2 h_toByteMask_3
    simp only [List.getElem?_set]
    split
    · subst_vars; rw [if_pos (by try simp only [List.length_set, hlen]; omega), byteEncode12Spec_getElem? _ _ (by omega)]
      simp only [polyCoeffs, Vector.getElem_map,
        show (3 * pref.length + 2) / 3 = pref.length by omega,
        show (3 * pref.length + 2) % 3 = 2 by omega]
      congr 1; apply UInt8.toNat_inj.mp
      rw [h_toByteMask_3, ← byteEncode12_byte2 _, UInt8.toNat_ofNat',
          Nat.mod_eq_of_lt (by rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide))]
    · split
      · subst_vars; rw [if_pos (by try simp only [List.length_set, hlen]; omega), byteEncode12Spec_getElem? _ _ (by omega)]
        simp only [polyCoeffs, Vector.getElem_map,
          show (3 * pref.length + 1) / 3 = pref.length by omega,
          show (3 * pref.length + 1) % 3 = 1 by omega]
        congr 1; apply UInt8.toNat_inj.mp
        rw [h_toByteMask_2, ← byteEncode12_byte1 _ _, UInt8.toNat_ofNat',
            Nat.mod_eq_of_lt (by rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide))]
      · split
        · subst_vars; rw [if_pos (by try simp only [hlen]; omega), byteEncode12Spec_getElem? _ _ (by omega)]
          simp only [polyCoeffs, Vector.getElem_map,
            show (3 * pref.length) / 3 = pref.length by omega,
            show (3 * pref.length) % 3 = 0 by omega]
          congr 1; apply UInt8.toNat_inj.mp
          rw [h_toByteMask, ← byteEncode12_byte0 _, UInt8.toNat_ofNat',
              Nat.mod_eq_of_lt (by rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide))]
        · exact hinv k (by omega)
  all_goals try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
  all_goals try simp only [byteEncode12.Pre, byteEncode12.Post, toByteMask.Pre, Slice.len, beq_iff_eq,
    Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, length_range_usize, UInt64.reduceToNat] at *
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | (refine ⟨by simp only [Vector.length_toList]; exact ‹_›, fun k hk => by simp only [List.length_nil] at hk; omega⟩)
    | (exact list_eq_of_forall_getElem? _ _ 384 hinv.1 (byteEncode12Spec_len _) hinv.2)
    | assumption

set_option mp.autoProve false in
-- Decode a 12-bit polynomial (`ByteDecode_12`), reducing modulo `q` cleanly via `condSubQ`.
public mp def byteDecode12 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ)
    requires inp.len == 384
    ensures PolyBound f' ∧ polyCoeffs f' = byteDecode12Spec inp.toList : Unit := do
  zeroPoly (&mut f)
  for i in 0...<128 invariant pref _ =>
      PolyBound f' ∧ ∀ k (hk : k < 256), k < 2 * pref.length → f'[k].toNat = (byteDecode12Spec inp.toList)[k] do
    let b0 := inp[3 * i].toUInt64
    let b1 := inp[3 * i + 1].toUInt64
    let b2 := inp[3 * i + 2].toUInt64
    let t0 := b0 ||| ((b1 &&& 0x0F) <<< 8)
    let t1 := (b1 >>> 4) ||| (b2 <<< 4)
    f[2 * i] := condSubQ t0
    f[2 * i + 1] := condSubQ t1

mp prove byteDecode12 by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    try simp only [byteDecode12.Pre, Slice.len, beq_iff_eq, Scalar.toNat,
      Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat] at *
    omega
  mp_case loop_entry.i =>
    exact ⟨h_zeroPoly.1, fun k hk hlt => by simp at hlt⟩
  mp_case loop_exit.i =>
    simp only [byteDecode12.Post, length_range_usize] at *
    exact ⟨hinv.1, polyCoeffs_eq_of_forall _ _ fun k hk => hinv.2 k hk (by omega)⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 128) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try simp only [byteDecode12.Pre, Slice.len, beq_iff_eq, Scalar.toNat,
      Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat,
      List.length_append, List.length_singleton, Nat.zero_add] at *
    simp only [condSubQ.Post] at h_condSubQ h_condSubQ_2
    refine ⟨?_, ?_⟩
    · unfold PolyBound; intro k hk; simp only [Vector.getElem_set]
      split
      · exact h_condSubQ_2.1
      · split
        · exact h_condSubQ.1
        · exact hinv.1 k hk
    · intro k hk hlt
      simp only [Vector.getElem_set] at *
      have h0 : inp.toList[3 * pref.length]? = some (inp.toVector[3 * pref.length]'(by omega)) := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      have h1 : inp.toList[3 * pref.length + 1]? = some (inp.toVector[3 * pref.length + 1]'(by omega)) := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      have h2 : inp.toList[3 * pref.length + 2]? = some (inp.toVector[3 * pref.length + 2]'(by omega)) := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      split
      · rename_i heq; subst heq
        rw [h_condSubQ_2.2, u64_t1_eq, byteDecode12Spec_get _ _ hk]
        simp only [byteDecode12RawAt, show (2 * pref.length + 1) / 2 = pref.length by omega,
          show ((2 * pref.length + 1) % 2 == 0) = false by simp [Nat.add_mod], Bool.false_eq_true, ite_false,
          h1, h2, Option.getD_some]
      · split
        · rename_i heq; subst heq
          rw [h_condSubQ.2, u64_t0_eq, byteDecode12Spec_get _ _ hk]
          simp only [byteDecode12RawAt, show (2 * pref.length) / 2 = pref.length by omega,
            show ((2 * pref.length % 2) == 0) = true by rw [Nat.mul_mod_right]; rfl, ite_true,
            h0, h1, Option.getD_some]
        · exact hinv.2 k hk (by omega)
  all_goals
    try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    try simp only [byteDecode12.Pre, zeroPoly.Pre, condSubQ.Pre, Slice.len, beq_iff_eq,
      Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.reduceToNat, Nat.zero_add] at *
    try (first
    | trivial
    | omega
    | (rw [u64_t0_eq]; have := UInt8.toNat_lt inp.toVector[3 * i]; omega)
    | (rw [u64_t1_eq]; have := UInt8.toNat_lt inp.toVector[3 * i + 1]; have := UInt8.toNat_lt inp.toVector[3 * i + 2]; omega))

set_option mp.autoProve false in
-- Validate the FIPS 203 public encapsulation key modulus check (`ek` coefficients `< q`).
public mp def checkEkModulus (ek : &Arr UInt8 1184)
    ensures result = checkEkModulusSpec ek.toList : Bool := do
  for polyIdx in 0...<3 invariant pref _ =>
      (∀ b, result = some b → b = false ∧ checkEkModulusSpec ek.toList = false) ∧
      (result = none → ∀ i (_hi : i < pref.length), ∀ j (_hj : j < 256),
        byteDecode12RawAt ((ek.toList.drop (384 * i)).take 384) j < 3329) do
    let base := 384 * polyIdx
    for i in 0...<128 invariant pref2 _ =>
        (∀ b, result = some b → b = false ∧ checkEkModulusSpec ek.toList = false) ∧
        (result = none → ∀ j (_hj : j < 2 * pref2.length),
          byteDecode12RawAt ((ek.toList.drop (384 * polyIdx)).take 384) j < 3329) do
      let b0 := ek[base + 3 * i].toUInt64
      let b1 := ek[base + 3 * i + 1].toUInt64
      let b2 := ek[base + 3 * i + 2].toUInt64
      let t0 := b0 ||| ((b1 &&& 0x0F) <<< 8)
      let t1 := (b1 >>> 4) ||| (b2 <<< 4)
      if qU64 ≤ t0 || qU64 ≤ t1 then
        return false
  return true

mp prove checkEkModulus by
  mp_vcgen
  mp_case obligation =>
    exfalso
    try have := Range.split_usize (n := 3) (by with_reducible assumption)
    try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, UInt64.reduceToNat, id_eq] at *
    try omega
  mp_case loop_entry.polyIdx =>
    exact ⟨fun _ => rfl, (fun b h => by cases h), (fun _ i hi => by simp at hi)⟩
  mp_case loop_entry.i =>
    exact ⟨fun _ => rfl, (fun b h => by cases h), (fun _ j hj => by simp at hj)⟩
  mp_case loop_step.i.then.then =>
    have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
    have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, UInt64.reduceToNat, id_eq,
      UInt64.le_iff_toNat_le, decide_eq_true_eq] at *
    refine ⟨fun h => False.elim (h trivial), fun b hb => ?_, (fun h => by cases h)⟩
    cases hb
    refine ⟨rfl, ?_⟩
    rw [checkEkModulusSpec, Bool.eq_false_iff]
    simp only [ne_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro h
    have hlt := h polyIdx (by omega) (2 * i) (by omega)
    have hdec := byteDecode12RawAt_ek ek polyIdx i (by omega) (by omega)
    have ht0 := u64_t0_eq ek[384 * polyIdx + 3 * i] ek[384 * polyIdx + 3 * i + 1]
    rw [hdec.1, ← ht0] at hlt; omega
  mp_case loop_step.i.else.then =>
    have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
    have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, UInt64.reduceToNat, id_eq,
      UInt64.le_iff_toNat_le, decide_eq_true_eq] at *
    refine ⟨fun h => False.elim (h trivial), fun b hb => ?_, (fun h => by cases h)⟩
    cases hb
    refine ⟨rfl, ?_⟩
    rw [checkEkModulusSpec, Bool.eq_false_iff]
    simp only [ne_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro h
    have hlt := h polyIdx (by omega) (2 * i + 1) (by omega)
    have hdec := byteDecode12RawAt_ek ek polyIdx i (by omega) (by omega)
    have ht1 := u64_t1_eq ek[384 * polyIdx + 3 * i + 1] ek[384 * polyIdx + 3 * i + 2]
    rw [hdec.2, ← ht1] at hlt; omega
  mp_case loop_step.i.else.else =>
    have := Range.split_usize (n := 3) ‹_ = _ ++ _ :: _›
    have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, UInt64.reduceToNat, id_eq,
      UInt64.le_iff_toNat_le, decide_eq_true_eq,
      List.length_append, List.length_singleton] at *
    refine ⟨fun _ => by first | exact rfl | trivial, (fun b h => by cases h), fun _ j hj => ?_⟩
    have hdec := byteDecode12RawAt_ek ek polyIdx i (by omega) (by omega)
    have ht0 := u64_t0_eq ek[384 * polyIdx + 3 * i] ek[384 * polyIdx + 3 * i + 1]
    have ht1 := u64_t1_eq ek[384 * polyIdx + 3 * i + 1] ek[384 * polyIdx + 3 * i + 2]
    rcases (by omega : j < 2 * pref2.length ∨ j = 2 * pref2.length ∨ j = 2 * pref2.length + 1) with hjlt | rfl | rfl
    · exact hinv.2.2 (hinv.1 (by simp)) j hjlt
    · rw [show 2 * pref2.length = 2 * i by omega, hdec.1, ← ht0]; try omega
    · rw [show 2 * pref2.length + 1 = 2 * i + 1 by omega, hdec.2, ← ht1]; try omega
  mp_case loop_step.i.then =>
    exfalso; exact ‹¬true = true› rfl
  mp_case loop_exit.i =>
    try have := Range.split_usize (n := 3) (by with_reducible assumption)
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, length_range_usize,
      List.length_append, List.length_singleton] at *
    first
    | (obtain ⟨rfl, hfalse⟩ := hinv.2.1 _ ‹_›
       exact ⟨(fun _ => by contradiction),
         (fun b hb => by cases hb; exact ⟨rfl, hfalse⟩), (fun h => by cases h)⟩)
    | (have houter := ‹(¬_ = [] → _ = none) ∧ (∀ b, _ = some b → _) ∧ (_ = none → ∀ i, i < pref.length → _)›.2.2
         (‹(¬_ = [] → _ = none) ∧ (∀ b, _ = some b → _) ∧ (_ = none → ∀ i, i < pref.length → _)›.1 (by simp))
       refine ⟨fun _ => by first | exact rfl | trivial, (fun b h => by cases h), fun _ k hk => ?_⟩
       rcases (by omega : k < pref.length ∨ k = pref.length) with hklt | rfl
       · exact houter k hklt
       · rw [← show polyIdx = pref.length by omega]; exact hinv.2.2 ‹result = none›)
  mp_case loop_exit.polyIdx =>
    try simp only [checkEkModulus.Post, checkEkModulusSpec, length_range_usize] at *
    first
    | (obtain ⟨rfl, hfalse⟩ := hinv.2.1 _ ‹result = some _›; exact hfalse.symm)
    | (symm; simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
       exact hinv.2.2 (by first | exact rfl | trivial))
  all_goals
    try have := Range.split_usize (n := 3) (by with_reducible assumption)
    try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, UInt64.reduceToNat, id_eq] at *
    try omega

set_option mp.autoProve false in
-- Compress `f` (`d = 10`) and encode into 320 bytes (`ByteEncode_10 ∘ Compress_10`).
public mp def encodeCompress10 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8])
    requires PolyBound f ∧ out.len == 320
    ensures out'.toList = encodeCompress10Spec (polyCoeffs f) : Unit := do
  for i in 0...<64 invariant pref _ =>
      out'.toList.length = 320 ∧
      ∀ k (_hk : k < 5 * pref.length), out'.toList[k]? = (encodeCompress10Spec (polyCoeffs f))[k]? do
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
  mp_case obligation =>
    try have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
    try simp only [encodeCompress10.Pre, Slice.len, beq_iff_eq,
      Scalar.bound, Scalar.toNat, sizeMax, id_eq] at *
    first | trivial | (exfalso; omega) | omega
  mp_case loop_entry.i =>
    simp only [encodeCompress10.Pre, Slice.len, beq_iff_eq] at h_pre
    exact ⟨by simp only [Vector.length_toList]; exact h_pre.2, fun k hk => by simp only [List.length_nil] at hk; omega⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 64) ‹_ = _ ++ _ :: _› with ⟨rfl, hlen_i⟩
    simp only [encodeCompress10.Pre, Slice.len, beq_iff_eq] at h_pre
    simp only [compressD.Post, UInt64.reduceToNat] at h_compressD h_compressD_2 h_compressD_3 h_compressD_4
    simp only [toByteMask.Post] at h_toByteMask h_toByteMask_2 h_toByteMask_3 h_toByteMask_4 h_toByteMask_5
    try simp only [List.length_append, List.length_singleton, Nat.zero_add] at *
    exact encodeCompress10_step_spec f out' pref.length (by omega) h_pre.2 _ _ _ _ _ _ _ _ _
      h_compressD.2 h_compressD_2.2 h_compressD_3.2 h_compressD_4.2
      h_toByteMask h_toByteMask_2 h_toByteMask_3 h_toByteMask_4 h_toByteMask_5 hinv.2
  mp_case loop_exit.i =>
    simp only [encodeCompress10.Post, length_range_usize] at *
    exact list_eq_of_forall_getElem? _ _ 320 hinv.1 (encodeCompress10Spec_len _) hinv.2
  mp_case pre.Millipede.Lib.Crypto.MlKem.compressD =>
    have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
    simp only [encodeCompress10.Pre, compressD.Pre, Scalar.toNat, Scalar.bound, sizeMax, id_eq] at *
    exact ⟨by decide, h_pre.1 _ (by omega)⟩
  mp_case pre.Millipede.Lib.Crypto.MlKem.toByteMask =>
    trivial
  all_goals try have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
  all_goals try simp only [encodeCompress10.Pre, Slice.len, beq_iff_eq,
    Scalar.bound, Scalar.toNat, sizeMax, id_eq] at *
  all_goals first | trivial | (exfalso; omega) | omega

set_option mp.autoProve false in
-- Decode 320 bytes and decompress (`Decompress_10 ∘ ByteDecode_10`).
public mp def decodeDecompress10 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ)
    requires inp.len == 320
    ensures PolyBound f' ∧ polyCoeffs f' = decodeDecompress10Spec inp.toList : Unit := do
  zeroPoly (&mut f)
  for i in 0...<64 invariant pref _ =>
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
  mp_case obligation =>
    try have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
    try simp only [decodeDecompress10.Pre, Slice.len, beq_iff_eq,
      Scalar.bound, Scalar.toNat, sizeMax, id_eq, UInt64.reduceToNat] at *
    first | trivial | exact False.elim (by omega) | omega
  mp_case pre.Millipede.Lib.Crypto.MlKem.decompressD =>
    exact ⟨by decide, by decide, and_0x3ff_lt _⟩
  mp_case loop_entry.i =>
    exact ⟨h_zeroPoly.1, fun k hk => by exfalso; rw [List.length_nil, Nat.mul_zero] at hk; exact Nat.not_lt_zero k hk⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 64) ‹_ = _ ++ _ :: _› with ⟨rfl, hlen_i⟩
    simp only [decodeDecompress10.Pre, Slice.len, beq_iff_eq] at h_pre
    simp only [decompressD.Post, UInt64.reduceToNat] at h_decompressD h_decompressD_2 h_decompressD_3 h_decompressD_4
    try simp only [List.length_append, List.length_singleton, Nat.zero_add] at *
    exact decodeDecompress10_step_spec inp.toVector f' pref.length (by omega) h_pre _ _ _ _
      hinv.1 hinv.2 h_decompressD.1 h_decompressD_2.1 h_decompressD_3.1 h_decompressD_4.1
      h_decompressD.2 h_decompressD_2.2 h_decompressD_3.2 h_decompressD_4.2
  mp_case loop_exit.i =>
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    refine ⟨hpb_f, Vector.ext fun k hk => ?_⟩
    have hk_len := hinv_k k (by rw [length_range_usize]; omega)
    rw [getElem!_pos f' k hk, getElem!_pos (decodeDecompress10Spec inp.toList) k hk] at hk_len
    rw [getElem_polyCoeffs _ k hk]
    exact hk_len
  all_goals try have := Range.split_usize (n := 64) ‹_ = _ ++ _ :: _›
  all_goals try simp only [decodeDecompress10.Pre, Slice.len, beq_iff_eq] at *
  all_goals first | trivial | exact False.elim (by omega) | omega | exact h_zeroPoly.1 | assumption

set_option mp.autoProve false in
-- Compress `f` (`d = 4`) and encode into 128 bytes (`ByteEncode_4 ∘ Compress_4`).
public mp def encodeCompress4 (f : &Poly ℓ) (out : &mut [Labeled ℓ UInt8])
    requires PolyBound f ∧ out.len == 128
    ensures out'.toList = encodeCompress4Spec (polyCoeffs f) : Unit := do
  for i in 0...<128 invariant pref _ =>
      out'.toList.length = 128 ∧
      ∀ k (_hk : k < pref.length), out'.toList[k]? = (encodeCompress4Spec (polyCoeffs f))[k]? do
    let c0 := compressD 4 (f[2 * i])
    let c1 := compressD 4 (f[2 * i + 1])
    out[i] := toByteMask (c0 ||| (c1 <<< 4))

mp prove encodeCompress4 by
  mp_vcgen
  mp_case obligation =>
    all_goals try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    all_goals try simp only [encodeCompress4.Pre, Slice.len, beq_iff_eq,
      Scalar.bound, Scalar.toNat, sizeMax, id_eq] at *
    all_goals
      first
      | trivial
      | (simp only [compressD.Pre]; exact ⟨by decide, h_pre.1 _ (by omega)⟩)
      | (exfalso; omega)
      | omega
  mp_case loop_entry.i =>
    simp only [encodeCompress4.Pre, Slice.len, beq_iff_eq] at h_pre
    exact ⟨by simp only [Vector.length_toList]; exact h_pre.2, fun k hk => by simp only [List.length_nil] at hk; omega⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 128) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    rcases hinv with ⟨hlen', hinv⟩
    simp only [Vector.toList_set, List.length_set, List.length_append, List.length_singleton, Nat.zero_add] at *
    refine ⟨hlen', fun k hk => ?_⟩
    simp only [compressD.Post, UInt64.reduceToNat] at h_compressD h_compressD_2
    simp only [toByteMask.Post] at h_toByteMask
    have hc0_lt : compressSpec 4 f[2 * pref.length].toNat < 16 := compressSpec_lt 4 _
    have hc1_lt : compressSpec 4 f[2 * pref.length + 1].toNat < 16 := compressSpec_lt 4 _
    have hc0_toNat : (UInt64.ofNat (compressSpec 4 f[2 * pref.length].toNat)).toNat = compressSpec 4 f[2 * pref.length].toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hc0_lt (by decide))]
    have hc1_toNat : (UInt64.ofNat (compressSpec 4 f[2 * pref.length + 1].toNat)).toNat = compressSpec 4 f[2 * pref.length + 1].toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hc1_lt (by decide))]
    have hc0_eq := UInt64.toNat_inj.mp (h_compressD.2.trans hc0_toNat.symm)
    have hc1_eq := UInt64.toNat_inj.mp (h_compressD_2.2.trans hc1_toNat.symm)
    have hmod8 : ∀ x : Nat, x &&& 255 = (UInt8.ofNat x).toNat := fun x => by
      rw [UInt8.toNat_ofNat', show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [List.getElem?_set]
    split
    · subst_vars; rw [if_pos (by try simp [hlen']; try omega), encodeCompress4Spec, List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
      simp only [getElem_polyCoeffs]
      congr 1; apply UInt8.toNat_inj.mp; rw [h_toByteMask, hmod8]; exact congrArg UInt8.toNat (encodeCompress4_byte _ _ hc0_lt hc1_lt).symm
    · exact hinv k (by omega)
  mp_case loop_exit.i =>
    simp only [encodeCompress4.Post, length_range_usize] at *
    exact list_eq_of_forall_getElem? _ _ 128 hinv.1 (by simp only [encodeCompress4Spec, List.length_ofFn]) hinv.2
  all_goals try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
  all_goals try simp only [encodeCompress4.Pre, Slice.len, beq_iff_eq,
    Scalar.bound, Scalar.toNat, sizeMax, id_eq] at *
  all_goals
    first
    | trivial
    | (simp only [compressD.Pre]; exact ⟨by decide, h_pre.1 _ (by omega)⟩)
    | (exfalso; omega)
    | omega

set_option mp.autoProve false in
-- Decode 128 bytes and decompress (`Decompress_4 ∘ ByteDecode_4`).
public mp def decodeDecompress4 (inp : &[Labeled ℓ UInt8]) (f : &mut Poly ℓ)
    requires inp.len == 128
    ensures PolyBound f' ∧ polyCoeffs f' = decodeDecompress4Spec inp.toList : Unit := do
  zeroPoly (&mut f)
  for i in 0...<128 invariant pref _ =>
      PolyBound f' ∧
      (∀ k < 2 * pref.length, f'[k]!.toNat = (decodeDecompress4Spec inp.toList)[k]!) do
    let b := inp[i].toUInt64
    let y0 := b &&& 0x0F
    let y1 := b >>> 4
    f[2 * i] := decompressD 4 y0
    f[2 * i + 1] := decompressD 4 y1

mp prove decodeDecompress4 by
  mp_vcgen
  mp_case obligation =>
    all_goals try have := Range.split_usize (n := 128) ‹_ = _ ++ _ :: _›
    all_goals try simp only [decodeDecompress4.Pre, Slice.len, beq_iff_eq,
      Scalar.bound, Scalar.toNat, sizeMax, id_eq, UInt64.reduceToNat] at *
    all_goals first | trivial | exact False.elim (by omega) | omega | exact h_zeroPoly.1 | assumption
  mp_case decompressD =>
    first
    | exact ⟨by decide, by decide, u8_and_0x0f_lt _⟩
    | exact ⟨by decide, by decide, u8_shr4_lt _⟩
  mp_case loop_entry.i =>
    exact ⟨h_zeroPoly.1, fun k hk => by exfalso; rw [List.length_nil, Nat.mul_zero] at hk; exact Nat.not_lt_zero k hk⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 128) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try simp only [decodeDecompress4.Pre, Slice.len, beq_iff_eq, Scalar.toNat, Scalar.bound_usize,
      sizeMax, id_eq, UInt64.reduceToNat, List.length_append, List.length_singleton, Nat.zero_add] at *
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    try simp only [decompressD.Post, UInt64.reduceToNat] at h_decompressD h_decompressD_2
    refine ⟨?_, ?_⟩
    · unfold PolyBound q at *; intro k hk; simp only [Vector.getElem_set]
      split
      · exact h_decompressD_2.1
      · split
        · exact h_decompressD.1
        · exact hpb_f k hk
    · intro k hk
      have hk256 : k < 256 := by omega
      rw [getElem!_pos _ k hk256]
      simp only [Vector.getElem_set]
      by_cases hk_old : k < 2 * pref.length
      · rw [if_neg (by omega), if_neg (by omega)]
        have h := hinv_k k hk_old; rw [getElem!_pos f' k hk256] at h; exact h
      · have hq : k / 2 = pref.length := by omega
        have hslice : inp.toVector[pref.length]'(by unfold Slice.toList at *; omega) = inp.toList[pref.length] := by
          exact (Vector.getElem_toList _).symm
        have hr : k = 2 * pref.length ∨ k = 2 * pref.length + 1 := by omega
        rcases hr with rfl | rfl
        · rw [if_neg (by omega), if_pos rfl, h_decompressD.2, hslice, u8_and_0x0f_eq]
          rw [getElem!_pos (decodeDecompress4Spec inp.toList) (2 * pref.length) hk256]
          simp only [decodeDecompress4Spec, Vector.getElem_ofFn, hq, List.getElem?_eq_getElem (by omega : pref.length < inp.toList.length), Option.getD_some]
          rw [if_pos (by rw [Nat.mul_mod_right]; try rfl)]
        · rw [if_pos rfl, h_decompressD_2.2, hslice, u8_shr4_eq]
          rw [getElem!_pos (decodeDecompress4Spec inp.toList) (2 * pref.length + 1) hk256]
          simp only [decodeDecompress4Spec, Vector.getElem_ofFn, hq, List.getElem?_eq_getElem (by omega : pref.length < inp.toList.length), Option.getD_some]
          rw [if_neg (by rw [Nat.add_mod, Nat.mul_mod_right]; decide)]
  mp_case loop_exit.i =>
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    refine ⟨hpb_f, Vector.ext fun k hk => ?_⟩
    have hk_len := hinv_k k (by rw [length_range_usize]; omega)
    rw [getElem!_pos f' k hk, getElem!_pos (decodeDecompress4Spec inp.toList) k hk] at hk_len
    rw [getElem_polyCoeffs _ k hk]
    exact hk_len
  all_goals first | trivial | exact h_zeroPoly.1 | assumption

set_option mp.autoProve false in
-- Compress `f` (`d = 1`) and encode into 32 message bytes (`ByteEncode_1 ∘ Compress_1`).
public mp def encodeCompress1 (f : &Poly ℓ) (out : &mut Arr (Labeled ℓ UInt8) 32)
    requires PolyBound f
    ensures out'.toList = encodeCompress1Spec (polyCoeffs f) : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ k (_hk : k < pref.length), out'.toList[k]? = (encodeCompress1Spec (polyCoeffs f))[k]? do
    let mut acc : Labeled ℓ UInt8 := 0
    for j in 0...<8 invariant jpref acc' =>
        acc'.toNat = (List.range jpref.length).foldl
          (fun s k => s + compressSpec 1 f[8 * i + k]!.toNat * 2 ^ k) 0 ∧
        acc'.toNat < 2 ^ jpref.length do
      let bit := compressD 1 (f[8 * i + j])
      acc := acc ||| toByteMask (bit <<< j.toUInt64)
    out[i] := acc

mp prove encodeCompress1 by
  mp_vcgen
  mp_case obligation.loop_step.j =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 32) ‹_›
    obtain ⟨_, _⟩ := Range.split_usize (n := 8) ‹_›
    try simp only [Scalar.toNat,
      Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
    omega
  mp_case obligation =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 32) ‹_›
    omega
  mp_case loop_entry.i =>
    simp at *
  mp_case loop_entry.j =>
    exact ⟨by simp, by decide⟩
  mp_case loop_step.j =>
    obtain ⟨_hi_eq, _hi_lt⟩ := Range.split_usize (n := 32) ‹_›
    rcases Range.split_usize (n := 8) ‹_› with ⟨rfl, hj_lt⟩
    obtain ⟨hacc_eq, hacc_lt⟩ := hinv
    simp only [compressD.Post, show UInt64.toNat 1 = 1 from rfl] at h_compressD
    have hbit_lt : compressSpec 1 f[8 * i + jpref.length].toNat < 2 := compressSpec_lt 1 _
    have hr_eq : ∀ (r' : UInt8) (b : UInt64),
        toByteMask.Post (b <<< UInt64.ofNat jpref.length) r' →
        b.toNat = compressSpec 1 f[8 * i + jpref.length].toNat →
        r' = UInt8.ofNat ((UInt64.ofNat (compressSpec 1 f[8 * i + jpref.length].toNat) <<< UInt64.ofNat jpref.length).toNat % 256) := by
      intro r' b hm hn
      have hb : b = UInt64.ofNat (compressSpec 1 f[8 * i + jpref.length].toNat) :=
        UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hn)
      subst hb
      simp only [toByteMask.Post] at hm
      apply UInt8.toNat_inj.mp
      rw [hm, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hstep := encodeCompress1_step acc' (compressSpec 1 f[8 * i + jpref.length].toNat) jpref.length hacc_lt hbit_lt (by omega)
    rw [hr_eq _ _ h_toByteMask h_compressD.2]
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep.1, hacc_eq, getElem!_pos f (8 * i + jpref.length) (by omega : 8 * i + jpref.length < 256)]
    · simpa [List.length_append, List.length_cons, List.length_nil] using hstep.2
  mp_case loop_exit.j =>
    obtain ⟨rfl, hi_lt⟩ := Range.split_usize (n := 32) ‹_›
    obtain ⟨hacc_eq, _⟩ := hinv
    rw [length_range_usize] at hacc_eq
    simp only [Vector.toList_set, List.length_append, List.length_cons, List.length_nil, List.getElem?_set,
      Vector.length_toList]
    intro k hk
    by_cases heq : pref.length = k
    · rw [if_pos heq, if_pos (by omega)]; subst heq; rw [encodeCompress1Spec,
        List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
      congr 1; apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      have hfold : (List.finRange 8).foldl (fun acc (j : Fin 8) =>
          acc ||| compressSpec 1 (polyCoeffs f)[8 * pref.length + j.val] <<< j.val) 0 =
          List.foldl (fun s k => s + compressSpec 1 f[8 * pref.length + k]!.toNat * 2 ^ k) 0 (List.range 8) := by
        rw [← list_finRange8_or_eq (fun m => compressSpec 1 f[8 * pref.length + m]!.toNat) (fun m _ => compressSpec_lt 1 _)]
        congr 2; funext acc j
        try simp only [getElem_polyCoeffs, getElem!_pos f (8 * pref.length + j.val) (by omega)]
      rw [hfold, ← hacc_eq, Nat.mod_eq_of_lt acc'.toNat_lt]
    · rw [if_neg heq]
      exact hinv k (by omega)
  mp_case loop_exit.i =>
    simp only [encodeCompress1.Post, length_range_usize] at *
    exact list_eq_of_forall_getElem? _ _ 32 (by simp) (by rw [encodeCompress1Spec, List.length_ofFn]) hinv
  mp_case pre.Millipede.Lib.Crypto.MlKem.compressD =>
    obtain ⟨rfl, _hi_lt⟩ := Range.split_usize (n := 32) ‹_›
    obtain ⟨rfl, _hj_lt⟩ := Range.split_usize (n := 8) ‹_›
    simp only [compressD.Pre, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq] at *
    exact ⟨by decide, h_pre _ (by omega)⟩
  all_goals try simp only [encodeCompress1.Pre, Scalar.toNat,
    Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega

set_option mp.autoProve false in
-- Decode 32 message bytes and decompress (`Decompress_1 ∘ ByteDecode_1`).
public mp def decodeDecompress1 (inp : &Arr (Labeled ℓ UInt8) 32) (f : &mut Poly ℓ)
    ensures PolyBound f' ∧ polyCoeffs f' = decodeDecompress1Spec inp.toList : Unit := do
  zeroPoly (&mut f)
  for i in 0...<32 invariant pref _ =>
      PolyBound f' ∧
      (∀ k < 8 * pref.length, f'[k]!.toNat = (decodeDecompress1Spec inp.toList)[k]!) do
    let b := inp[i].toUInt64
    for j in 0...<8 invariant jpref _ =>
        PolyBound f' ∧
        (∀ k < 8 * i, f'[k]!.toNat = (decodeDecompress1Spec inp.toList)[k]!) ∧
        (∀ k, 8 * i ≤ k → k < 8 * i + jpref.length →
          f'[k]!.toNat = (decodeDecompress1Spec inp.toList)[k]!) do
      let bit := (b >>> j.toUInt64) &&& 1
      f[8 * i + j] := decompressD 1 bit

mp prove decodeDecompress1 by
  mp_vcgen
  mp_case obligation.loop_step.j =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 32) ‹_›
    obtain ⟨_, _⟩ := Range.split_usize (n := 8) ‹_›
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.toNat_ofNat'] at *
    try omega
  mp_case obligation =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 32) ‹_›
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.toNat_ofNat'] at *
    try omega
  mp_case loop_entry.i =>
    exact ⟨h_zeroPoly.1, fun k hk => False.elim (by simp only [List.length_nil, Nat.mul_zero] at hk; exact Nat.not_lt_zero _ hk)⟩
  mp_case loop_entry.j =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 32) ‹_›
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    refine ⟨hpb_f, ?_, ?_⟩
    · intro k _hk; exact hinv_k k (by omega)
    · intro k hk1 hk2; simp at hk2; try omega
  mp_case loop_step.j =>
    obtain ⟨hi_eq, _hi_lt⟩ := Range.split_usize (n := 32) ‹_›
    rcases Range.split_usize (n := 8) ‹_› with ⟨rfl, _hj_lt⟩
    obtain ⟨hpb_f, hinv_prev, hinv_cur⟩ := hinv
    simp only [decompressD.Post] at h_decompressD
    refine ⟨?_, ?_, ?_⟩
    · unfold PolyBound q at *; intro k hk; simp only [Vector.getElem_set]
      split
      · try exact h_decompressD.1
      · try exact hpb_f k hk
    · intro k hk
      have hk256 : k < 256 := by omega
      rw [getElem!_pos (f'.set (8 * i + jpref.length) r) k hk256, Vector.getElem_set, if_neg (by omega)]
      try simpa only [getElem!_pos f' k hk256] using hinv_prev k hk
    · intro k hk1 hk2
      simp only [List.length_append, List.length_cons, List.length_nil] at hk2
      have hk256 : k < 256 := by omega
      rw [getElem!_pos (f'.set (8 * i + jpref.length) r) k hk256, Vector.getElem_set]
      by_cases hk_eq : k = 8 * i + jpref.length
      · subst hk_eq; rw [if_pos rfl, h_decompressD.2]
        have hbit : ((inp[i].toUInt64 >>> UInt64.ofNat jpref.length) &&& 1).toNat =
            (inp[i].toNat / 2 ^ jpref.length) % 2 := u64_shr_and1_eq inp[i] jpref.length (by omega)
        rw [hbit]
        rw [getElem!_pos (decodeDecompress1Spec inp.toList) (8 * i + jpref.length) hk256, decodeDecompress1Spec, Vector.getElem_ofFn]
        try simp only [show (8 * i + jpref.length) / 8 = i by omega,
          show (8 * i + jpref.length) % 8 = jpref.length by omega,
          List.getElem?_eq_getElem (by simp only [Vector.length_toList]; omega : i < inp.toList.length),
          Option.getD_some, show UInt64.toNat 1 = 1 from rfl, Vector.getElem_toList,
          Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      · rw [if_neg (Ne.symm hk_eq)]
        try simpa only [getElem!_pos f' k hk256] using hinv_cur k hk1 (by omega)
  mp_case loop_exit.j =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 32) ‹_›
    obtain ⟨hpb_f, hinv_prev, hinv_cur⟩ := hinv
    refine ⟨hpb_f, ?_⟩
    intro k hk
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    by_cases hk_prev : k < 8 * pref.length
    · try exact hinv_prev k hk_prev
    · try exact hinv_cur k (by omega) (by rw [length_range_usize]; omega)
  mp_case loop_exit.i =>
    obtain ⟨hpb_f, hinv_k⟩ := hinv
    refine ⟨hpb_f, Vector.ext fun k hk => ?_⟩
    rw [getElem_polyCoeffs _ k hk, ← getElem!_pos f' k hk,
      ← getElem!_pos (decodeDecompress1Spec inp.toList) k hk]
    try exact hinv_k k (by rw [length_range_usize]; omega)
  mp_case pre.Millipede.Lib.Crypto.MlKem.decompressD =>
    simp only [decompressD.Pre]
    try exact ⟨by decide, by decide, and_1_lt _⟩
  all_goals try simp only [Scalar.toNat,
    Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | exact h_zeroPoly.1
    | assumption

/-! ## Sampling algorithms (`SampleNTT` and `SamplePolyCBD_2`) -/

set_option mp.autoProve false in
-- Conditionally append one rejection-sampled candidate coefficient, returning the updated index.
private mp def sampleNTTPush (a : &mut Poly Secrecy.public) (p : usize) (cand : UInt64)
    requires p ≤ 256 ∧ PolyBound a
    ensures result ≤ 256 ∧ PolyBound a' ∧
      (polyCoeffs a', result) = sampleNTTPushSpec (polyCoeffs a) p cand : usize := do
  let mut idx := p
  if cand < qU64 then
    if idx < 256 then
      a[idx] := cand
      idx := idx + 1
  return idx

mp prove sampleNTTPush by
  mp_vcgen
  all_goals
    try simp only [sampleNTTPush.Pre, sampleNTTPush.Post, UInt64.lt_iff_toNat_lt,
      decide_eq_true_eq, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.reduceToNat] at *
  mp_case post.then.then =>
    rcases h_pre with ⟨_hp, hpb, _⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro m hm; simp only [Vector.getElem_set]
      split
      · unfold q; omega
      · exact hpb m hm
    · simp only [sampleNTTPushSpec, show cand.toNat < 3329 from h_then, ↓reduceIte,
        show p < 256 from h_then_2, ↓reduceDIte, Prod.mk.injEq, and_true]
      exact Vector.ext fun m hm => by
        simp only [getElem_polyCoeffs _ m hm, Vector.getElem_set]
        split <;> rfl
  mp_case post.then.else =>
    rcases h_pre with ⟨hp, hpb, _⟩
    refine ⟨by omega, hpb, ?_⟩
    simp only [sampleNTTPushSpec, show cand.toNat < 3329 from h_then, ↓reduceIte,
      dif_neg h_else]
  mp_case post.else =>
    rcases h_pre with ⟨hp, hpb, _⟩
    refine ⟨by omega, hpb, ?_⟩
    simp only [sampleNTTPushSpec, if_neg h_else]
  all_goals omega

set_option mp.autoProve false in
-- Rejection-sample up to 112 candidate coefficients from a single 168-byte SHAKE128 block.
mp def sampleNTTBlock (blk : &Arr UInt8 168) (a : &mut Poly Secrecy.public) (p : usize)
    requires p ≤ 256 ∧ PolyBound a
    ensures result ≤ 256 ∧ PolyBound a' ∧
      (polyCoeffs a', result) = sampleNTTBlockSpec blk.toList (polyCoeffs a) p : usize := do
  let mut idx := p
  for k in 0...<56 invariant pref _ => idx' ≤ 256 ∧ PolyBound a' ∧
      (polyCoeffs a', idx') = (List.range pref.length).foldl (fun (st : Vector Nat 256 × Nat) m =>
        let b0 := (blk.toList[3 * m]?.getD 0).toNat
        let b1 := (blk.toList[3 * m + 1]?.getD 0).toNat
        let b2 := (blk.toList[3 * m + 2]?.getD 0).toNat
        let d1 := b0 ||| ((b1 &&& 0x0F) <<< 8)
        let d2 := (b1 >>> 4) ||| (b2 <<< 4)
        let st1 := sampleNTTPushSpec st.1 st.2 d1
        sampleNTTPushSpec st1.1 st1.2 d2) (polyCoeffs a, p) do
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
  mp_case loop_entry.k =>
    rcases h_pre with ⟨hp, hpb, _⟩; exact ⟨hp, hpb, rfl⟩
  mp_case loop_step.k =>
    first
    | (rcases Range.split_usize (n := 56) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
       rcases hinv with ⟨_hi, _hpb, hst⟩
       rcases h_sampleNTTPush with ⟨_hs1, _hpb1, hst1⟩
       rcases h_sampleNTTPush_2 with ⟨hs2, hpb2, hst2⟩
       refine ⟨hs2, hpb2, ?_⟩
       simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
         List.foldl_cons, List.foldl_nil]
       have h1f := congrArg Prod.fst hst1
       have h1s := congrArg Prod.snd hst1
       have hf := congrArg Prod.fst hst
       have hs := congrArg Prod.snd hst
       dsimp only at h1f h1s hf hs
       rw [hst2, h1f, h1s, hf, hs, u64_sampleNTT_d1, u64_sampleNTT_d2]
       rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; omega : 3 * pref.length < blk.toList.length),
           List.getElem?_eq_getElem (by rw [Vector.length_toList]; omega : 3 * pref.length + 1 < blk.toList.length),
           List.getElem?_eq_getElem (by rw [Vector.length_toList]; omega : 3 * pref.length + 2 < blk.toList.length)]
       try simp only [Option.getD_some, Vector.getElem_toList])
    | (try have := Range.split_usize (n := 56) ‹_ = _ ++ _ :: _›
       try simp only [sampleNTTBlock.Pre,
         Scalar.toNat, Scalar.bound, sizeMax, id_eq, UInt64.reduceToNat] at *
       first
       | (exfalso; omega)
       | omega
       | (rcases hinv with ⟨hi, hpb, _⟩; exact ⟨hi, hpb, by omega⟩)
       | (rcases h_sampleNTTPush with ⟨hs, hpb, _⟩; exact ⟨hs, hpb, by omega⟩)
       | assumption)
  mp_case loop_exit.k =>
    simpa only [sampleNTTBlock.Post, sampleNTTBlockSpec, length_range_usize] using hinv
  all_goals try have := Range.split_usize (n := 56) ‹_ = _ ++ _ :: _›
  all_goals try simp only [sampleNTTBlock.Pre,
    Scalar.toNat, Scalar.bound, sizeMax, id_eq, UInt64.reduceToNat] at *
  all_goals
    first
    | (exfalso; omega)
    | omega
    | (rcases h_pre with ⟨hp, _hpb, _⟩; exact ⟨hp, _hpb, rfl⟩)
    | (rcases hinv with ⟨hi, hpb, _⟩; exact ⟨hi, hpb, by omega⟩)
    | (rcases h_sampleNTTPush with ⟨hs, hpb, _⟩; exact ⟨hs, hpb, by omega⟩)
    | assumption

set_option mp.autoProve false in
-- Absorb `rho || j || i` with SHAKE128 padding into a 25-lane Keccak state and permute.
private mp def sampleNTTInit (rho : &Arr UInt8 32) (j i : UInt8) (st : &mut Arr UInt64 25)
    ensures st'.toList = Sha3.absorbSpec 168 0x1f (rho.toList ++ [UInt8.ofNat j, UInt8.ofNat i]) : Unit := do
  for k in 0...<25 invariant pref _ =>
      ∀ m (_hm : m < pref.length), st'[m]! = 0 do
    st[k] := 0
  for w in 0...<4 invariant pref _ =>
      (∀ m (_hm : m < 25), st'[m]! = if m < pref.length then le64OfRho rho m else 0) do
    let mut lane : UInt64 := 0
    for b in 0...<8 invariant bpref lane' =>
        lane' = (List.range bpref.length).foldl (fun acc t =>
          acc ||| ((rho.toList.getD (8 * w + t) 0).toUInt64 <<< UInt64.ofNat (8 * t))) 0 do
      lane := lane ||| (rho[8 * w + b].toUInt64 <<< (8 * b).toUInt64)
    st[w] := lane
  st[4] := j.toUInt64 ||| (i.toUInt64 <<< 8) ||| ((0x1F : UInt64) <<< 16)
  st[20] := (0x80 : UInt64) <<< 56
  Sha3.keccakF1600 (&mut st)

mp prove sampleNTTInit by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize (n := 25) (by with_reducible assumption)
    try have := Range.split_usize (n := 4) (by with_reducible assumption)
    try have := Range.split_usize (n := 8) (by with_reducible assumption)
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
    first | trivial | decide | omega | (exfalso; omega)
  mp_case loop_entry.k =>
    exfalso; simp only [List.length_nil] at *; omega
  mp_case loop_step.k =>
    rcases Range.split_usize (n := 25) ‹_› with ⟨rfl, _⟩
    intro m hm
    simp only [List.length_append, List.length_singleton] at hm
    rw [getElem!_pos _ m (by omega), Vector.getElem_set]
    split
    · rfl
    · have h := hinv m (by omega); rwa [getElem!_pos _ m (by omega)] at h
  mp_case loop_entry.w =>
    simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
    exact hinv _ (by rw [length_range_usize]; omega)
  mp_case loop_entry.b => rfl
  mp_case loop_step.b =>
    rcases Range.split_usize (n := 4) ‹_› with ⟨rfl, _⟩
    rcases Range.split_usize (n := 8) ‹_› with ⟨rfl, _⟩
    simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, hinv]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, Vector.getElem_toList]
  mp_case loop_exit.b =>
    rcases Range.split_usize (n := 4) ‹_› with ⟨rfl, _⟩
    intro m hm
    simp only [List.length_append, List.length_singleton]
    rw [getElem!_pos _ m (by omega), Vector.getElem_set]
    split
    · subst_vars; rw [ite_eq_left (by omega), length_range_usize]; rfl
    · have houter : ∀ m, m < 25 → st'[m]! = if m < pref.length then le64OfRho rho m else 0 := ‹_›
      have h := houter m hm
      rw [getElem!_pos _ m (by omega)] at h
      rw [h]
      by_cases hlt : m < pref.length
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  mp_case loop_exit.w =>
    simp only [sampleNTTInit.Post, Sha3.keccakF1600.Post, length_range_usize] at *
    rw [h_keccakF1600, UInt8.ofNat_toNat, UInt8.ofNat_toNat, absorbSpec_sampleNTT]
    congr 1
    refine list_eq_of_forall_getElem? _ _ 25 (by simp) (by simp [sampleNTTInitLanes]) fun m hm => ?_
    rw [List.getElem?_eq_getElem (by simp; omega), Vector.getElem_toList,
      sampleNTTInitLanes, List.getElem?_map, List.getElem?_range hm, Option.map_some]
    congr 1
    simp only [Vector.getElem_set]
    by_cases h20 : m = 20
    · subst h20; simp; rfl
    · rw [ite_eq_right (Ne.symm h20)]
      by_cases h4 : m = 4
      · subst h4; simp; rfl
      · rw [ite_eq_right (Ne.symm h4)]
        have h := hinv m hm
        rw [getElem!_pos _ m hm] at h
        rw [h, ite_eq_right h4, ite_eq_right h20]
  all_goals try simp only [Sha3.keccakF1600.Pre] at *
  all_goals first | trivial | decide | omega | (exfalso; omega)

set_option mp.autoProve false in
-- Extract one 168-byte SHAKE128 output block from the first 21 lanes of Keccak state `st`.
private mp def keccakExtract168 (st : &Arr UInt64 25) (blk : &mut Arr UInt8 168)
    ensures blk'.toList = Sha3.stateBytes st.toList 168 : Unit := do
  for w in 0...<21 invariant pref _ =>
      ∀ k (_hk : k < 8 * pref.length), blk'.toList[k]? = (Sha3.stateBytes st.toList 168)[k]? do
    let lane := st[w]
    for b in 0...<8 invariant bpref _ =>
        (∀ k (_hk : k < 8 * w), blk'.toList[k]? = (Sha3.stateBytes st.toList 168)[k]?) ∧
        (∀ k, 8 * w ≤ k → k < 8 * w + bpref.length →
          blk'.toList[k]? = (Sha3.stateBytes st.toList 168)[k]?) do
      blk[8 * w + b] := toByteMask (lane >>> (8 * b).toUInt64)

mp prove keccakExtract168 by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize (n := 21) (by with_reducible assumption)
    try have := Range.split_usize (n := 8) (by with_reducible assumption)
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq, UInt64.toNat_ofNat'] at *
    first | trivial | decide | omega | (exfalso; omega)
  mp_case loop_entry.w =>
    exfalso; simp only [List.length_nil] at *; omega
  mp_case loop_entry.b =>
    rcases Range.split_usize (n := 21) ‹_› with ⟨rfl, _⟩
    exact ⟨hinv, fun k hk1 hk2 => by simp only [List.length_nil] at hk2; omega⟩
  mp_case loop_step.b =>
    rcases Range.split_usize (n := 21) ‹_› with ⟨rfl, _⟩
    rcases Range.split_usize (n := 8) ‹_› with ⟨rfl, _⟩
    simp only [toByteMask.Post] at h_toByteMask
    simp only [List.length_append, List.length_singleton]
    refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
    · rw [Vector.toList_set, List.getElem?_set_ne (by omega)]
      exact hinv.1 k hk
    · rw [Vector.toList_set]
      by_cases heq : k = 8 * pref.length + bpref.length
      · subst heq
        rw [List.getElem?_set_self (by simp; omega),
          Sha3.stateBytes, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
        congr 1
        exact stateByte_eq_mask st pref.length bpref.length (by omega) (by omega) _ h_toByteMask
      · rw [List.getElem?_set_ne (Ne.symm heq)]
        exact hinv.2 k hk1 (by omega)
  mp_case loop_exit.b =>
    rcases Range.split_usize (n := 21) ‹_› with ⟨rfl, _⟩
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < 8 * pref.length
    · exact hinv.1 k hlt
    · exact hinv.2 k (by omega) (by rw [length_range_usize]; omega)
  mp_case loop_exit.w =>
    simp only [keccakExtract168.Post, length_range_usize] at *
    exact list_eq_of_forall_getElem? _ _ 168 (by simp) (by simp [Sha3.stateBytes]) hinv
  all_goals try simp only [toByteMask.Pre] at *
  all_goals first | trivial | decide | omega | (exfalso; omega)

set_option maxRecDepth 8192 in
set_option mp.autoProve false in
-- FIPS 203 Algorithm 7 (`SampleNTT`): rejection sample 256 NTT coefficients from public `SHAKE128(rho || j || i)`.
public mp def sampleNTT (rho : &Arr UInt8 32) (j i : UInt8) (a : &mut Poly Secrecy.public)
    ensures PolyBound a' ∧ polyCoeffs a' = sampleNTTSpec rho.toList (UInt8.ofNat j) (UInt8.ofNat i) : Unit := do
  zeroPoly (&mut a)
  let mut st : Arr UInt64 25 := .replicate _ 0
  sampleNTTInit (&rho) j i (&mut st)
  let mut blk : Arr UInt8 168 := .replicate _ 0
  let mut idx : usize := 0
  for b in 0...<16 invariant pref _ => idx' ≤ 256 ∧ PolyBound a' ∧
      (idx' < 256 → st'.toList = Nat.repeat Sha3.keccakF1600Spec pref.length
        (Sha3.absorbSpec 168 0x1f (rho.toList ++ [j, i]))) ∧
      (polyCoeffs a', idx') = (List.range pref.length).foldl (fun (acc : Vector Nat 256 × Nat) m =>
        if acc.2 < 256 then
          let bslice := ((Sha3.shake128Spec (rho.toList ++ [j, i]) 2688).drop (168 * m)).take 168
          sampleNTTBlockSpec bslice acc.1 acc.2
        else acc) (zeroPolySpec, 0) do
    if idx < 256 then
      keccakExtract168 (&st) (&mut blk)
      idx := sampleNTTBlock (&blk) (&mut a) idx
      Sha3.keccakF1600 (&mut st)

mp prove sampleNTT by
  mp_vcgen
  mp_case loop_entry.b =>
    refine ⟨by omega, h_zeroPoly.1, fun _ => ?_, ?_⟩
    · simp only [List.length_nil, Nat.repeat]
      simpa only [sampleNTTInit.Post, UInt8.ofNat_toNat] using h_sampleNTTInit
    · simp only [List.length_nil, List.range_zero, List.foldl_nil]
      exact Prod.ext h_zeroPoly.2 rfl
  mp_case loop_step.b.else =>
    rcases Range.split_usize (n := 16) ‹_› with ⟨rfl, _⟩
    rcases hinv with ⟨hi, hpb, _hst, hfold⟩
    have hge : ¬ idx' < 256 := by simpa only [decide_eq_true_eq] using h_else
    refine ⟨hi, hpb, fun hlt => absurd hlt hge, ?_⟩
    simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rw [← hfold]; dsimp only; rw [ite_eq_right hge]
  mp_case pre.Millipede.Lib.Crypto.MlKem.sampleNTTBlock.then =>
    simp only [sampleNTTBlock.Pre]
    exact ⟨hinv.1, hinv.2.1, by omega⟩
  mp_case loop_step.b.then =>
    rcases Range.split_usize (n := 16) ‹_› with ⟨rfl, hlen_b⟩
    rcases hinv with ⟨_hi, _hpb, hst, hfold⟩
    simp only [sampleNTTBlock.Post, keccakExtract168.Post, Sha3.keccakF1600.Post] at *
    have hlt : idx' < 256 := by simpa only [decide_eq_true_eq] using h_then
    refine ⟨h_sampleNTTBlock.1, h_sampleNTTBlock.2.1, fun _ => ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, Nat.repeat]
      rw [h_keccakF1600, hst hlt]
    · simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      have hf := congrArg Prod.fst hfold
      have hs := congrArg Prod.snd hfold
      dsimp only at hf hs
      rw [h_sampleNTTBlock.2.2, h_keccakExtract168, hst hlt,
        ← shake128Spec_block_eq _ pref.length (by omega), ← hf, ← hs, ite_eq_left hlt]
  mp_case loop_exit.b =>
    simp only [sampleNTT.Post, sampleNTTSpec, length_range_usize] at *
    rw [UInt8.ofNat_toNat, UInt8.ofNat_toNat]
    exact ⟨hinv.2.1, congrArg Prod.fst hinv.2.2.2⟩
  all_goals try have := Range.split_usize (n := 16) (by with_reducible assumption)
  all_goals try simp only [zeroPoly.Pre, sampleNTTInit.Pre, keccakExtract168.Pre,
    Sha3.keccakF1600.Pre] at *
  all_goals first | trivial | decide | omega | (exfalso; omega)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 8 (`SamplePolyCBD_2`): constant-time centered binomial sampling from `PRF_2(sigma, n)`.
public mp def samplePolyCBD2 (sigma : &Arr (Labeled ℓ UInt8) 32) (n : UInt8) (f : &mut Poly ℓ)
    ensures PolyBound f' ∧ polyCoeffs f' = samplePolyCBD2Spec sigma.toList (UInt8.ofNat n) : Unit := do
  zeroPoly (&mut f)
  let nArr : Arr UInt8 1 := #v[n]
  let mut nLab : Arr (Labeled ℓ UInt8) 1 := .replicate _ 0
  let n0 : Labeled ℓ UInt8 := nArr[0]
  nLab[0] := n0
  let mut buf : Arr (Labeled ℓ UInt8) 128 := .replicate _ 0
  shake256Two (&sigma[0...<32]) (&nLab[0...<1]) (&mut buf[0...<128])
  for i in 0...<64 invariant pref _ => PolyBound f' ∧
      (∀ k (hk : k < 256), k < 4 * pref.length →
        f'[k].toNat = (samplePolyCBD2Spec sigma.toList n)[k]!) do
    let w := buf[2 * i].toUInt64 ||| (buf[2 * i + 1].toUInt64 <<< 8)
    for j in 0...<4 invariant jpref _ => PolyBound f' ∧
        (∀ k (hk : k < 256), k < 4 * i →
          f'[k].toNat = (samplePolyCBD2Spec sigma.toList n)[k]!) ∧
        (∀ k (hk : k < 256), 4 * i ≤ k → k < 4 * i + jpref.length →
          f'[k].toNat = (samplePolyCBD2Spec sigma.toList n)[k]!) do
      let d := (w >>> (4 *% j.toUInt64)) &&& 0x0F
      let x := (d &&& 1) +% ((d >>> 1) &&& 1)
      let y := ((d >>> 2) &&& 1) +% ((d >>> 3) &&& 1)
      f[4 * i + j] := condSubQ ((x +% qU64) -% y)

mp prove samplePolyCBD2 by
  mp_vcgen
  mp_case obligation.loop_step.j =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 64) ‹_›
    obtain ⟨_, _⟩ := Range.split_usize (n := 4) ‹_›
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat] at *
    omega
  mp_case obligation.loop_step.i =>
    obtain ⟨_, _⟩ := Range.split_usize (n := 64) ‹_›
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.reduceToNat] at *
    omega
  mp_case obligation =>
    try simp only [Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq,
      UInt64.reduceToNat] at *
    omega
  mp_case loop_entry.i =>
    exact ⟨h_zeroPoly.1, fun _ _ hk => False.elim (by simp only [List.length_nil] at hk; omega)⟩
  mp_case loop_entry.j =>
    obtain ⟨rfl, _⟩ := Range.split_usize (n := 64) ‹_›
    exact ⟨hinv.1, hinv.2, fun _ _ hk1 hk2 => False.elim (by simp only [List.length_nil] at hk2; omega)⟩
  mp_case loop_step.j =>
    rcases Range.split_usize (n := 64) ‹_› with ⟨rfl, hj64⟩
    rcases Range.split_usize (n := 4) ‹_› with ⟨rfl, hj4⟩
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
      List.length_append, List.length_singleton, true_and, if_true] at *
    have hs := h_shake256Two
    simp only [shake256Two.Post] at hs
    have hsig : _ = sigma.toList := ‹_›
    have hn : _ = ((_ : Vector UInt8 1).set 0 _ _).toList := ‹_›
    have hbuf : a.toList = (Slice.ofVector _).toList := ‹_›
    have hspec_buf : a.toList = Sha3.shake256Spec (sigma.toList ++ [n]) 128 := by
      have hx_len : x.toList.length = 128 := by
        have hx := ‹x.toList = (Vector.mk _ _).toList›
        rw [hx, Vector.length_toList]
      rw [hbuf, Slice.toList_ofVector, hs, ← hsig, hn, Slice.len, hx_len]
      try simp only [Vector.toList_set, Vector.toList_mk, List.set_cons_zero, Vector.getElem_mk]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold PolyBound q at *; intro k hk; simp only [Vector.getElem_set]
      simp only [condSubQ.Post] at h_condSubQ
      split
      · exact h_condSubQ.1
      · exact hinv.1 k hk
    · intro k hk hlt
      simp only [Vector.getElem_set]
      rw [if_neg (by omega)]
      exact hinv.2.1 k hk hlt
    · intro k hk hk1 hk2
      simp only [Vector.getElem_set]
      split
      · next heq =>
        have hk_eq : k = 4 * pref.length + jpref.length := by omega
        subst hk_eq
        simp only [condSubQ.Post] at h_condSubQ
        rw [h_condSubQ.2]
        have hidx_div : (4 * pref.length + jpref.length) / 4 = pref.length := by omega
        have hidx_mod : (4 * pref.length + jpref.length) % 4 = jpref.length := by omega
        have hb0 : (Sha3.shake256Spec (sigma.toList ++ [n]) 128)[2 * pref.length]?.getD 0 =
            a[2 * pref.length] := by
          rw [← hspec_buf, List.getElem?_eq_getElem (by rw [Vector.length_toList]; omega),
            Option.getD_some, Vector.getElem_toList]
        have hb1 : (Sha3.shake256Spec (sigma.toList ++ [n]) 128)[2 * pref.length + 1]?.getD 0 =
            a[2 * pref.length + 1] := by
          rw [← hspec_buf, List.getElem?_eq_getElem (by rw [Vector.length_toList]; omega),
            Option.getD_some, Vector.getElem_toList]
        rw [getElem!_pos _ (4 * pref.length + jpref.length) (by omega)]
        simp only [samplePolyCBD2Spec, Vector.getElem_ofFn, hidx_div, hidx_mod, hb0, hb1]
        exact cbd2_coeff_eq a[2 * pref.length] a[2 * pref.length + 1] jpref.length (by omega)
      · exact hinv.2.2 k hk hk1 (by omega)
  mp_case loop_exit.j =>
    rcases Range.split_usize (n := 64) ‹_› with ⟨rfl, hj64⟩
    try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
      List.length_append, List.length_singleton, length_range_usize] at *
    refine ⟨hinv.1, fun k hk hlt => ?_⟩
    by_cases h4 : k < 4 * pref.length
    · exact hinv.2.1 k hk h4
    · exact hinv.2.2 k hk (by omega) (by omega)
  mp_case loop_exit.i =>
    refine ⟨hinv.1, Vector.ext fun k hk => ?_⟩
    rw [UInt8.ofNat_toNat, getElem_polyCoeffs _ k hk, ← getElem!_pos (samplePolyCBD2Spec sigma.toList n) k (by omega)]
    exact hinv.2 k hk (by rw [length_range_usize]; omega)
  mp_case pre.Millipede.Lib.Crypto.MlKem.shake256Two =>
    first
    | decide
    | (try simp only [shake256Two.Pre, Slice.len, true_and, ↓reduceIte] at *
       have hlen32 : ∀ (s : Slice UInt8), s.toList = sigma.toList → s.toList.length = 32 :=
         fun s h => by rw [h, Vector.length_toList]
       have hlen1 : ∀ (s : Slice UInt8) (v : Vector UInt8 1) (i : Nat) (hi : i < 1) (val : UInt8),
           s.toList = (v.set i val hi).toList → s.toList.length = 1 :=
         fun s v i hi val h => by rw [h, Vector.length_toList]
       have hlen128 : ∀ (s : Slice UInt8) (a : Array UInt8) (ha : a.size = 128),
           s.toList = (Vector.mk a ha).toList → s.toList.length = 128 :=
         fun s a ha h => by rw [h, Vector.length_toList]
       refine ⟨by apply hlen32 _ (by assumption), ?_, ?_⟩
       · apply Nat.le_trans _ (by decide : 1 ≤ 1120)
         apply Nat.le_of_eq
         apply hlen1 _ _ _ _ _ (by assumption)
       · apply Nat.le_trans _ (by decide : 128 ≤ 136)
         apply Nat.le_of_eq
         apply hlen128 _ _ _ (by assumption))
  mp_case post =>
    first
    | decide
    | (try simp only [Slice.toList_ofVector, Vector.length_toList]
       have hlen128 : ∀ (s : Slice UInt8) (a : Array UInt8) (ha : a.size = 128),
           s.toList = (Vector.mk a ha).toList → s.toList.length = 128 :=
         fun s a ha h => by rw [h, Vector.length_toList]
       refine ⟨by decide, ?_⟩
       apply hlen128 _ _ _ (by assumption))
  mp_case pre.Millipede.Lib.Crypto.MlKem.condSubQ =>
    try simp only [condSubQ.Pre]
    exact cbd2_diff_lt _
  all_goals try simp only [zeroPoly.Pre] at *
  all_goals try omega
  all_goals try (exfalso; omega)
  all_goals
    try simp only [Slice.len, Slice.toList_ofVector, Vector.length_toList, *]
    decide

/-! ## K-PKE and ML-KEM-768 -/

set_option maxRecDepth 16384 in
set_option mp.autoProve false in
-- Allocate a fresh zero-initialized polynomial satisfying `PolyBound`.
mp def newZeroPoly (_u : Unit)
    ensures PolyBound result : Poly ℓ := do
  let mut f : Poly ℓ := .replicate _ 0
  zeroPoly (&mut f)
  return f

set_option maxRecDepth 16384 in
mp prove newZeroPoly by
  mp_vcgen
  all_goals try simp only [newZeroPoly.Post, zeroPoly.Pre] at *
  all_goals first | trivial | exact h_zeroPoly.1

set_option maxRecDepth 32768 in
set_option mp.autoProve false in
-- Allocate a zeroed 320-byte secret buffer.
mp def zeroSec320 (_u : Unit) ensures True : Arr (Secret UInt8) 320 := do
  let a : Arr (Secret UInt8) 320 := .replicate _ 0
  return a

set_option maxRecDepth 32768 in
mp prove zeroSec320 by mp_vcgen; all_goals first | trivial | simp [zeroSec320.Post]

set_option maxRecDepth 32768 in
set_option mp.autoProve false in
-- Allocate a zeroed 384-byte secret buffer.
mp def zeroSec384 (_u : Unit) ensures True : Arr (Secret UInt8) 384 := do
  let a : Arr (Secret UInt8) 384 := .replicate _ 0
  return a

set_option maxRecDepth 32768 in
mp prove zeroSec384 by mp_vcgen; all_goals first | trivial | simp [zeroSec384.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1088-byte secret ciphertext buffer.
mp def zeroSec1088 (_u : Unit) ensures True : Arr (Secret UInt8) 1088 := do
  let a : Arr (Secret UInt8) 1088 := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroSec1088 by mp_vcgen; all_goals first | trivial | simp [zeroSec1088.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1152-byte secret PKE decapsulation-key buffer.
mp def zeroSec1152 (_u : Unit) ensures True : Arr (Secret UInt8) 1152 := do
  let a : Arr (Secret UInt8) 1152 := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroSec1152 by mp_vcgen; all_goals first | trivial | simp [zeroSec1152.Post]

set_option maxRecDepth 65536 in
set_option mp.autoProve false in
-- Allocate a zeroed 1184-byte public encapsulation-key buffer.
private mp def zeroPub1184 (_u : Unit) ensures True : Arr UInt8 1184 := do
  let a : Arr UInt8 1184 := .replicate _ 0
  return a

set_option maxRecDepth 65536 in
mp prove zeroPub1184 by mp_vcgen; all_goals first | trivial | simp [zeroPub1184.Post]

set_option mp.autoProve false in
-- Constant-time equality check over two 32-byte arrays (`1` iff equal, `0` otherwise).
mp def ctEq32 (a b : &Arr (Secret UInt8) 32)
    ensures result = if a.toList = b.toList then 1 else 0 : Secret UInt8 := do
  let mut diff : Secret UInt8 := 0
  for i in 0...<32 invariant pref _ => (diff' = 0 ↔ ∀ k < pref.length, a[k]! = b[k]!) do
    diff := diff ||| (a[i] ^^^ b[i])
  let dw : Secret UInt64 := diff.toUInt64
  let nz : Secret UInt64 := ((dw ||| (0 -% dw)) >>> 63) &&& 1
  return (1 -% nz).toUInt8

mp prove ctEq32 by
  mp_vcgen
  mp_case obligation =>
    all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
    all_goals try simp only [ctEq32.Pre] at *
    all_goals
      first
      | trivial
      | (exfalso; omega)
      | omega
      | exact False.elim (not_one_sub_and_1_lt_256 ‹_›)
  mp_case loop_entry.i =>
    constructor
    · intro _ k hk; exfalso; try simp only [List.length_nil] at hk; omega
    · intro _; rfl
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 32) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try simp only [List.length_append, List.length_singleton, u8_or_eq_zero, u8_xor_eq_zero] at *
    constructor
    · rintro ⟨hd, heq⟩ k hk
      by_cases hk_lt : k < pref.length
      · exact hinv.mp hd k hk_lt
      · have : k = pref.length := by omega
        subst this
        rw [getElem!_pos _ pref.length (by omega), getElem!_pos _ pref.length (by omega)]
        exact heq
    · intro h
      refine ⟨hinv.mpr (fun k hk => h k (by omega)), ?_⟩
      have hp := h pref.length (by omega)
      rw [getElem!_pos _ pref.length (by omega), getElem!_pos _ pref.length (by omega)] at hp
      exact hp
  mp_case loop_exit.i =>
    try simp only [ctEq32.Post]
    rw [u64_nz_u8]
    have h_all : diff' = 0 ↔ a.toList = b.toList := by
      rw [hinv]; constructor
      · intro h
        exact list_eq_of_forall_getElem? a.toList b.toList 32 Vector.length_toList Vector.length_toList fun k hk => by
          have h32 : k < 32 := by rw [length_range_usize] at h; omega
          rw [Vector.getElem?_toList, Vector.getElem?_toList, Vector.getElem?_eq_getElem h32, Vector.getElem?_eq_getElem h32]
          congr 1
          have hk' := h k (by rw [length_range_usize]; omega)
          rw [getElem!_pos _ k h32, getElem!_pos _ k h32] at hk'
          exact hk'
      · intro h k hk
        rw [length_range_usize] at hk
        rw [getElem!_pos _ k hk, getElem!_pos _ k hk]
        have h' := congrArg (fun l => l[k]?) h
        rw [Vector.getElem?_toList, Vector.getElem?_toList, Vector.getElem?_eq_getElem hk, Vector.getElem?_eq_getElem hk] at h'
        injection h'
    by_cases h1 : diff' = 0
    · rw [if_pos h1, if_pos (h_all.mp h1)]; decide
    · rw [if_neg h1, if_neg (fun heq => h1 (h_all.mpr heq))]; decide
  all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
  all_goals try simp only [ctEq32.Pre] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | exact False.elim (not_one_sub_and_1_lt_256 ‹_›)

set_option mp.autoProve false in
-- Constant-time byte-slice inequality check (`1` iff any byte differs, `0` iff equal).
mp def ctNeqSlice (a : &[Secret UInt8]) (b : &[UInt8])
    requires a.len = b.len ∧ a.len ≤ 2048
    ensures result = if a.toList = b.toList then 0 else 1 : Secret UInt8 := do
  let mut diff : Secret UInt8 := 0
  for i in 0...<min a.len 2048 invariant pref _ => (diff' = 0 ↔ ∀ k < pref.length, a.toList[k]? = b.toList[k]?) do
    let bi : Secret UInt8 := b[i]
    diff := diff ||| (a[i] ^^^ bi)
  let dw : Secret UInt64 := diff.toUInt64
  let nz : Secret UInt64 := ((dw ||| (0 -% dw)) >>> 63) &&& 1
  return nz.toUInt8

mp prove ctNeqSlice by
  mp_vcgen
  mp_case obligation =>
    all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
    all_goals try simp only [ctNeqSlice.Pre, Slice.len, decide_eq_true_eq] at *
    all_goals
      first
      | trivial
      | (exfalso; omega)
      | omega
      | exact False.elim (not_and_1_lt_256 ‹_›)
  mp_case loop_entry.i =>
    constructor
    · intro _ k hk; exfalso; try simp only [List.length_nil] at hk; omega
    · intro _; rfl
  mp_case loop_step.i.then =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    simp only [ctNeqSlice.Pre, Slice.len, decide_eq_true_eq] at *
    rcases h_pre with ⟨_hlen_ab, _⟩
    constructor
    · intro hd k _hk
      by_cases hk_lt : k < pref.length
      · exact hinv.mp hd k hk_lt
      · rw [List.getElem?_eq_none (by omega : a.toList.length ≤ k),
            List.getElem?_eq_none (by omega : b.toList.length ≤ k)]
    · intro h
      exact hinv.mpr fun k hk => h k (by rw [length_range_usize]; omega)
  mp_case loop_step.i.else =>
    rcases Range.split_usize ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    try simp only [List.length_append, List.length_singleton, u8_or_eq_zero, u8_xor_eq_zero] at *
    constructor
    · rintro ⟨hd, heq⟩ k hk
      by_cases hk_lt : k < pref.length
      · exact hinv.mp hd k hk_lt
      · have : k = pref.length := by omega
        subst this
        rw [List.getElem?_eq_getElem (by omega : pref.length < a.toList.length),
            List.getElem?_eq_getElem (by omega : pref.length < b.toList.length)]
        congr 1; simp only [Nat.zero_add] at heq; unfold Slice.toVector at heq; exact heq
    · intro h
      refine ⟨hinv.mpr (fun k hk => h k (by omega)), ?_⟩
      have hk := h pref.length (by omega)
      rw [List.getElem?_eq_getElem (by omega : pref.length < a.toList.length),
          List.getElem?_eq_getElem (by omega : pref.length < b.toList.length)] at hk
      simp only [Nat.zero_add]
      rw [← Vector.getElem_toList (xs := a.toVector) (h := by assumption),
          ← Vector.getElem_toList (xs := b.toVector) (h := by assumption)]
      exact Option.some.inj hk
  mp_case loop_exit.i =>
    try simp only [ctNeqSlice.Pre, ctNeqSlice.Post, Slice.len] at *
    rw [u64_nz_u8]
    have h_all : diff' = 0 ↔ a.toList = b.toList := by
      rw [hinv]; constructor
      · intro h
        exact list_eq_of_forall_getElem? a.toList b.toList a.toList.length rfl (by omega) fun k hk =>
          h k (by rw [length_range_usize]; omega)
      · intro h k _hk
        rw [h]
    by_cases h1 : diff' = 0
    · rw [ite_eq_left h1, ite_eq_left (h_all.mp h1)]; decide
    · rw [ite_eq_right h1, ite_eq_right (fun heq => h1 (h_all.mpr heq))]; decide
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [ctNeqSlice.Pre, Slice.len, decide_eq_true_eq] at *
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | exact False.elim (not_and_1_lt_256 ‹_›)



set_option mp.autoProve false in
-- Compute row `row` of `(A * vec)` (`trans = false`) or `(A^T * vec)` (`trans = true`) in NTT domain.
mp def matRowNTT (rho : &Arr UInt8 32) (trans : Bool) (row : UInt8)
    (vec : &Arr (Poly Secrecy.secret) 3) (acc : &mut Poly Secrecy.secret)
    requires ∀ c (hc : c < 3), PolyBound vec[c]
    ensures PolyBound acc' ∧
      polyCoeffs acc' = matRowNTTSpec rho.toList trans (UInt8.ofNat row)
        (Vector.ofFn fun i => polyCoeffs vec[i]) : Unit := do
  zeroPoly (&mut acc)
  let mut aPub := newZeroPoly ()
  let mut aSec := newZeroPoly ()
  let mut prod := newZeroPoly ()
  for c in 0...<3 invariant pref _ => PolyBound acc' ∧
      polyCoeffs acc' = (List.range pref.length).foldl
        (fun ac j =>
          let a := if trans then sampleNTTSpec rho.toList row (UInt8.ofNat j)
            else sampleNTTSpec rho.toList (UInt8.ofNat j) row
          polyAddSpec ac (mulNttsSpec a (polyCoeffs vec[j]!)))
        zeroPolySpec do
    let rIdx : UInt8 := if trans then row else c.toUInt8
    let cIdx : UInt8 := if trans then c.toUInt8 else row
    sampleNTT (&rho) rIdx cIdx (&mut aPub)
    for i in 0...<256 invariant ipref _ =>
        ∀ m (hm : m < 256), m < ipref.length → aSec'[m].toNat < q ∧ aSec'[m].toNat = aPub[m].toNat do
      let v : Secret UInt64 := aPub[i]
      aSec[i] := v
    let vc := vec[c]
    mulNtts (&aSec) (&vc) (&mut prod)
    let accCur := acc
    polyAdd (&accCur) (&prod) (&mut acc)

set_option mp.proofHeartbeats 800000 in
mp prove matRowNTT by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize (n := 3) (by with_reducible assumption)
    try have := Range.split_usize (n := 256) (by with_reducible assumption)
    first | trivial | omega
  mp_case loop_entry.c =>
    exact ⟨h_zeroPoly.1, h_zeroPoly.2⟩
  mp_case loop_entry.i =>
    try intro _m _hm hlt
    try simp only [List.length_nil] at *
    try omega
  mp_case loop_step.i =>
    have hsp := Range.split_usize (n := 256)
      (by with_reducible assumption : ({ lo := 0, hi := 256 } : Range usize).toList = _ ++ _ :: _)
    have hi_eq := hsp.1
    first
    | (intro m hm hlt
       try simp only [List.length_append, List.length_singleton] at *
       all_goals (
         simp only [Vector.getElem_set]
         all_goals (split <;> first
         | (have : m = i := by omega
            subst this
            exact ⟨h_sampleNTT.1 _ (by omega), rfl⟩)
         | exact hinv _ (by omega) (by omega))))
    | trivial
    | omega
  mp_case loop_exit.i =>
    all_goals (
    have hsp := Range.split_usize (n := 3)
      (by with_reducible assumption : ({ lo := 0, hi := 3 } : Range usize).toList = _ ++ _ :: _)
    have hc_eq := hsp.1
    subst hc_eq
    try simp only [List.length_append, List.length_singleton] at *
    have hinv_outer : PolyBound acc' ∧
        polyCoeffs acc' = (List.range pref.length).foldl
          (fun ac j =>
            polyAddSpec ac (mulNttsSpec
              (if trans = true then sampleNTTSpec rho.toList row (UInt8.ofNat j)
               else sampleNTTSpec rho.toList (UInt8.ofNat j) row)
              (polyCoeffs vec[j]!)))
          zeroPolySpec := by assumption
    have hacc := hinv_outer.2
    have ⟨_hpb_m, hmul⟩ := h_mulNtts
    have ⟨hpb_p, hadd⟩ := h_polyAdd
    have ⟨_, hs_eq⟩ := h_sampleNTT
    refine ⟨hpb_p, ?_⟩
    rewrite [polyCoeffs_polyAdd (ℓ := Secrecy.secret) hadd, hacc, hmul]
    have hrow : UInt8.ofNat row.toNat = row := UInt8.ofNat_toNat
    have hpref : UInt8.ofNat (UInt8.ofNat pref.length).toNat = UInt8.ofNat pref.length := UInt8.ofNat_toNat
    have haSec_eq : polyCoeffs aSec' =
        if trans = true then sampleNTTSpec rho.toList row (UInt8.ofNat pref.length)
        else sampleNTTSpec rho.toList (UInt8.ofNat pref.length) row := by
      refine Eq.trans ?_ (hs_eq.trans ?_)
      · exact Vector.ext fun m hm => by
          rewrite [getElem_polyCoeffs _ m hm, getElem_polyCoeffs _ m hm]
          exact (hinv m hm (by rewrite [length_range_usize]; omega)).2
      · cases trans
        · first
          | exact False.elim (Bool.false_ne_true (by assumption))
          | (rewrite [if_neg Bool.false_ne_true, hrow, hpref]; rfl)
        · first
          | (exfalso; apply (by assumption : ¬true = true); rfl)
          | (rewrite [if_pos rfl, hrow, hpref]; rfl)
    rewrite [haSec_eq]
    rewrite [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      getElem!_pos vec pref.length (by omega)]
    all_goals rfl)
  mp_case loop_exit.c =>
    all_goals (
    have ⟨hpb, hacc⟩ := hinv
    refine ⟨hpb, ?_⟩
    rewrite [hacc, length_range_usize, matRowNTTSpec_unfold]
    have hrange : List.range 3 = [0, 1, 2] := by decide
    rewrite [hrange, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    have hv0 : (Vector.ofFn fun (i : Fin 3) => polyCoeffs vec[i])[0]! = polyCoeffs vec[0]! := by
      simp [getElem!_pos]
    have hv1 : (Vector.ofFn fun (i : Fin 3) => polyCoeffs vec[i])[1]! = polyCoeffs vec[1]! := by
      simp [getElem!_pos]
    have hv2 : (Vector.ofFn fun (i : Fin 3) => polyCoeffs vec[i])[2]! = polyCoeffs vec[2]! := by
      simp [getElem!_pos]
    have hrow : UInt8.ofNat row.toNat = row := UInt8.ofNat_toNat
    rewrite [hv0, hv1, hv2, hrow]
    rfl)
  mp_case pre.Millipede.Lib.Crypto.MlKem.zeroPoly =>
    simp only [zeroPoly.Pre]; try trivial
  mp_case pre.Millipede.Lib.Crypto.MlKem.newZeroPoly =>
    trivial
  mp_case pre.Millipede.Lib.Crypto.MlKem.sampleNTT =>
    simp only [sampleNTT.Pre]; try trivial
  mp_case pre.Millipede.Lib.Crypto.MlKem.mulNtts =>
    have := Range.split_usize (n := 3) (by with_reducible assumption)
    try simp only [matRowNTT.Pre] at h_pre
    try simp only [mulNtts.Pre]
    try exact ⟨fun m hm => (hinv m hm (by simp only [length_range_usize]; omega)).1, h_pre _ (by omega)⟩
  mp_case pre.Millipede.Lib.Crypto.MlKem.polyAdd =>
    try simp only [polyAdd.Pre]
    try exact ⟨(by assumption : PolyBound acc' ∧ _).1, h_mulNtts.1⟩

set_option mp.autoProve false in
-- Matrix-vector NTT multiplication `out := A * vec` (`trans = false`) or `A^T * vec` (`trans = true`).
mp def matVecMulNTT (rho : &Arr UInt8 32) (trans : Bool)
    (vec : &Arr (Poly Secrecy.secret) 3) (out : &mut Arr (Poly Secrecy.secret) 3)
    requires ∀ r (hr : r < 3), PolyBound vec[r]
    ensures (∀ r (hr : r < 3), PolyBound out'[r]) ∧
      (Vector.ofFn fun r => polyCoeffs out'[r]) =
        matVecMulNTTSpec rho.toList trans (Vector.ofFn fun i => polyCoeffs vec[i]) : Unit := do
  let mut acc := newZeroPoly ()
  zeroPoly (&mut acc)
  for r in 0...<3 invariant pref _ => ∀ k (hk : k < 3), k < pref.length →
      PolyBound out'[k] ∧
      polyCoeffs out'[k] = matRowNTTSpec rho.toList trans (UInt8.ofNat k)
        (Vector.ofFn fun i => polyCoeffs vec[i]) do
    matRowNTT (&rho) trans (r.toUInt8) (&vec) (&mut acc)
    out[r] := acc

mp prove matVecMulNTT by
  mp_vcgen
  all_goals try (have hsp := Range.split_usize (n := 3) (by with_reducible assumption); have := hsp.1; have := hsp.2)
  all_goals try simp only [matVecMulNTT.Pre] at h_pre
  mp_case obligation.loop_step.r =>
    exfalso
    omega
  mp_case loop_entry.r =>
    (try simp only [List.length_nil] at *)
    exfalso
    omega
  mp_case loop_step.r =>
    try intro k hk hlt
    (try simp only [Vector.getElem_set])
    split
    case isTrue h_eq =>
      try simp only [if_pos h_eq, if_pos h_eq.symm]
      try simp only [matRowNTT.Post] at h_matRowNTT
      refine ⟨h_matRowNTT.1, ?_⟩
      have h2 := h_matRowNTT.2
      have h_nat : (UInt8.ofNat r).toNat = r := by
        simp [Nat.mod_eq_of_lt (by omega : r < 256)]
      rewrite [h_nat] at h2
      rewrite [← h_eq]
      with_reducible exact h2
    case isFalse h_ne =>
      try simp only [if_neg h_ne, if_neg (Ne.symm h_ne)]
      (try simp only [List.length_append, List.length_singleton] at *)
      exact hinv _ (by omega) (by omega)
  mp_case loop_exit.r =>
    refine ⟨fun k hk => (hinv k hk (by simp only [length_range_usize]; omega)).1,
      Vector.ext fun k hk => ?_⟩
    simp only [Vector.getElem_ofFn, matVecMulNTTSpec]
    exact (hinv k hk (by simp only [length_range_usize]; omega)).2
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | ((try simp only [matRowNTT.Pre]); exact h_pre)

set_option mp.autoProve false in
-- Sample a 3-polynomial noise vector via `SamplePolyCBD_2` and forward-NTT each polynomial.
mp def sampleVecCBD2 (sigma : &Arr (Secret UInt8) 32) (off : UInt8)
    (v : &mut Arr (Poly Secrecy.secret) 3)
    requires off ≤ 3
    ensures (∀ r (hr : r < 3), PolyBound v'[r]) ∧
      (Vector.ofFn fun r => polyCoeffs v'[r]) = sampleVecCBD2Spec sigma.toList off : Unit := do
  let mut tmp := newZeroPoly ()
  for i in 0...<3 invariant pref _ => ∀ r (hr : r < 3), r < pref.length →
      PolyBound v'[r] ∧
      polyCoeffs v'[r] = nttSpec (samplePolyCBD2Spec sigma.toList (UInt8.ofNat (off.toNat + r))) do
    samplePolyCBD2 (&sigma) ((off.toUsize + i).toUInt8) (&mut tmp)
    ntt (&mut tmp)
    v[i] := tmp

mp prove sampleVecCBD2 by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize (n := 3) (by assumption : ({ lo := 0, hi := 3 } : Range usize).toList = _ ++ _ :: _)
    try simp only [sampleVecCBD2.Pre, Scalar.toNat, Scalar.bound_usize, sizeMax, id_eq] at *
    have : off.toNat ≤ (3 : UInt8).toNat := h_pre
    omega
  mp_case pre.Millipede.Lib.Crypto.MlKem.samplePolyCBD2 =>
    trivial
  mp_case pre.Millipede.Lib.Crypto.MlKem.ntt =>
    exact h_samplePolyCBD2.1
  mp_case loop_entry.i =>
    exfalso; simp only [List.length_nil] at *; omega
  mp_case loop_step.i =>
    have := Range.split_usize (n := 3) ‹_›
    simp only [Vector.getElem_set]
    intro r hr hlt
    split
    · subst_vars
      refine ⟨h_ntt.1, ?_⟩
      rw [h_ntt.2, h_samplePolyCBD2.2, UInt8.ofNat_toNat]
    · simp only [List.length_append, List.length_singleton] at hlt
      exact hinv r hr (by omega)
  mp_case loop_exit.i =>
    refine ⟨fun r hr => (hinv r hr (by simp only [length_range_usize]; omega)).1,
      Vector.ext fun r hr => ?_⟩
    simp only [Vector.getElem_ofFn, sampleVecCBD2Spec]
    exact (hinv r hr (by simp only [length_range_usize]; omega)).2
  all_goals trivial

set_option mp.autoProve false in
-- Compute `out := ∑ r < 3, mulNtts a[r] b[r]` in NTT domain.
mp def innerProdNTT (a b : &Arr (Poly Secrecy.secret) 3) (out : &mut Poly Secrecy.secret)
    requires (∀ r (hr : r < 3), PolyBound a[r]) ∧ (∀ r (hr : r < 3), PolyBound b[r])
    ensures PolyBound out' ∧
      polyCoeffs out' = innerProdNTTSpec (Vector.ofFn fun i => polyCoeffs a[i])
        (Vector.ofFn fun i => polyCoeffs b[i]) : Unit := do
  zeroPoly (&mut out)
  let mut prod := newZeroPoly ()
  for i in 0...<3 invariant pref _ => PolyBound out' ∧
      polyCoeffs out' = (List.range pref.length).foldl
        (fun acc j => polyAddSpec acc (mulNttsSpec (polyCoeffs a[j]!) (polyCoeffs b[j]!)))
        zeroPolySpec do
    let ai := a[i]
    let bi := b[i]
    mulNtts (&ai) (&bi) (&mut prod)
    let accCur := out
    polyAdd (&accCur) (&prod) (&mut out)

mp prove innerProdNTT by
  mp_vcgen
  mp_case obligation =>
    all_goals try (have hsp := Range.split_usize (n := 3) (by with_reducible assumption); have := hsp.1; have := hsp.2)
    all_goals try simp only [innerProdNTT.Pre] at h_pre
    all_goals try simp only [innerProdNTT.Pre, zeroPoly.Pre,
      newZeroPoly.Post, mulNtts.Pre, polyAdd.Pre]
    all_goals
      first
      | trivial
      | (exfalso; omega)
      | omega
      | exact Secrecy.secret
      | (exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩)
      | (exact ⟨hinv.1, h_mulNtts.1⟩)
      | assumption
  mp_case loop_entry.i =>
    exact ⟨h_zeroPoly.1, h_zeroPoly.2⟩
  mp_case loop_step.i =>
    rcases Range.split_usize (n := 3) ‹_ = _ ++ _ :: _› with ⟨rfl, _⟩
    rcases hinv with ⟨_hpb, hacc⟩
    rcases h_mulNtts with ⟨_hpb_m, hmul⟩
    rcases h_polyAdd with ⟨hpb_p, hadd⟩
    refine ⟨hpb_p, ?_⟩
    rw [polyCoeffs_polyAdd hadd, hacc, hmul]
    simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, getElem!_pos a pref.length (by omega),
      getElem!_pos b pref.length (by omega)]
  mp_case loop_exit.i =>
    rcases hinv with ⟨hpb, hacc⟩
    refine ⟨hpb, ?_⟩
    rw [hacc, length_range_usize, innerProdNTTSpec_unfold]
    have hrange : List.range 3 = [0, 1, 2] := by decide
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil, Vector.getElem_ofFn,
      getElem!_pos a 0 (by decide), getElem!_pos a 1 (by decide), getElem!_pos a 2 (by decide),
      getElem!_pos b 0 (by decide), getElem!_pos b 1 (by decide), getElem!_pos b 2 (by decide)]
  all_goals try (have hsp := Range.split_usize (n := 3) (by with_reducible assumption); have := hsp.1; have := hsp.2)
  all_goals try simp only [innerProdNTT.Pre] at h_pre
  all_goals try simp only [zeroPoly.Pre, mulNtts.Pre, polyAdd.Pre]
  all_goals
    first
    | trivial
    | (exfalso; omega)
    | omega
    | exact Secrecy.secret
    | (exact ⟨h_pre.1 _ (by omega), h_pre.2 _ (by omega)⟩)
    | (exact ⟨hinv.1, h_mulNtts.1⟩)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 13 (`K-PKE.KeyGen`).
public mp def kpkeKeyGen (d : &Arr (Secret UInt8) 32)
    (ekPke : &mut Arr UInt8 1184) (dkPke : &mut Arr (Secret UInt8) 1152)
    ensures (ekPke'.toList, dkPke'.toList) = kPkeKeyGenSpec d.toList : Unit := do
  let kThree : Secret UInt8 := 3
  let kArr : Arr (Secret UInt8) 1 := #v[kThree]
  let mut gOut : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&d[0...<32]) (&kArr[0...<1]) (&mut gOut)
  let mut rho : Arr UInt8 32 := .replicate _ 0
  let mut sigma : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      rho'.toList.take pref.length = gOut.toList.take pref.length ∧
      sigma'.toList.take pref.length = (gOut.toList.drop 32).take pref.length do
    -- `rho` is explicitly published in `ekPke` per FIPS 203.
    rho[i] := declassify (gOut[i])
    sigma[i] := gOut[32 + i]
  let zeroP := newZeroPoly ()
  let mut s : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut e : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut t : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut tmp := newZeroPoly ()
  sampleVecCBD2 (&sigma) 0 (&mut s)
  sampleVecCBD2 (&sigma) 3 (&mut e)
  matVecMulNTT (&rho) false (&s) (&mut t)
  for i in 0...<3 invariant pref _ =>
      (∀ r (hr : r < 3), PolyBound t'[r]) ∧
      ∀ r (hr : r < 3), polyCoeffs t'[r] =
        if r < pref.length then polyAddSpec (polyCoeffs t[r]) (polyCoeffs e[r]) else polyCoeffs t[r] do
    let ti := t[i]
    let ei := e[i]
    polyAdd (&ti) (&ei) (&mut tmp)
    t[i] := tmp
  let mut tEnc := zeroSec384 ()
  for i in 0...<3 invariant pref _ =>
      dkPke'.toList.take (384 * pref.length) =
        ((List.range pref.length).map fun j => byteEncode12Spec (polyCoeffs s[j]!)).flatten ∧
      ekPke'.toList.take (384 * pref.length) =
        ((List.range pref.length).map fun j => byteEncode12Spec (polyCoeffs t[j]!)).flatten do
    let si := s[i]
    let ti := t[i]
    byteEncode12 (&si) (&mut dkPke[384 * i...<384 * (i + 1)])
    byteEncode12 (&ti) (&mut tEnc[0...<384])
    declassifySlice (&mut ekPke[384 * i...<384 * (i + 1)]) (&tEnc[0...<384])
  for i in 0...<32 invariant pref _ =>
      ekPke'.toList.take 1152 = ekPke.toList.take 1152 ∧
      (ekPke'.toList.drop 1152).take pref.length = rho.toList.take pref.length do
    ekPke[1152 + i] := rho[i]

set_option mp.proofHeartbeats 1200000 in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
mp prove kpkeKeyGen by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
  all_goals try (have hsp := Range.split_usize (n := 3) (by with_reducible assumption); have := hsp.1; have := hsp.2)
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [sha3_512Two.Pre, sha3_512Two.Post, matVecMulNTT.Pre, matVecMulNTT.Post,
    sampleVecCBD2.Post, polyAdd.Post, declassifySlice.Pre, declassifySlice.Post,
    byteEncode12.Pre, byteEncode12.Post, newZeroPoly.Post,
    Slice.len, Slice.toList_ofVector, Vector.length_toList, beq_iff_eq,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax, List.length_nil] at *
  mp_case loop_entry.i =>
    first
    | (exfalso; omega)
    | omega
    | trivial
    | exact ⟨rfl, rfl⟩
    | (refine ⟨h_matVecMulNTT.1, fun r hr => ?_⟩ <;> rw [if_neg (by omega)])
    | (simp only [List.take_zero] <;> exact ⟨rfl, rfl⟩)
  mp_case loop_step.i =>
    first
    | (exfalso; omega)
    | omega
    | ((try clear hinv); (try simp only [Vector.length_toList, *]) <;> omega)
    | (have hlen := congrArg List.length (by assumption : _ = ekTmp'.toList)
       rw [hlen, Vector.length_toList]; omega)
    | (have hlen := congrArg List.length
         (by assumption : _ = List.take (320 * (i + 1) - 320 * i) (List.drop (320 * i) ct'.toList))
       rw [hlen, List.length_take, List.length_drop, Vector.length_toList, Nat.min_def]
       (try split) <;> omega)
    | (have hsp_i := Range.split_usize (n := 32)
         (by with_reducible assumption : ({ lo := 0, hi := 32 } : Range usize).toList = _ ++ _ :: _)
       have hi_eq : i = pref.length := hsp_i.1
       subst hi_eq
       simp only [List.length_append, List.length_singleton]
       refine ⟨slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _ (by simp [Vector.getElem_toList]) hinv.1,
         slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _ ?_ hinv.2⟩ <;>
       simp [List.getElem_drop, Vector.getElem_toList])
    | (have hsp_i := Range.split_usize (n := 32)
         (by with_reducible assumption : ({ lo := 0, hi := 32 } : Range usize).toList = _ ++ _ :: _)
       have hi_eq : i = pref.length := hsp_i.1
       subst hi_eq
       simp only [List.length_append, List.length_singleton]
       refine ⟨?_, ?_⟩
       · rw [list_take_set_ge _ _ 1152 (by omega) _ (by omega), hinv.1]
       · rw [list_drop_take_set_succ _ 1152 pref.length (by omega), hinv.2,
           List.take_succ_eq_append_getElem (by simp [Vector.length_toList]; omega), Vector.getElem_toList])
    | (have hsp_i := Range.split_usize (n := 3)
         (by with_reducible assumption : ({ lo := 0, hi := 3 } : Range usize).toList = _ ++ _ :: _)
       have hi_eq : i = pref.length := hsp_i.1
       refine ⟨fun r hr => ?_, fun r hr => ?_⟩
       · simp only [Vector.getElem_set]
         split
         · exact h_polyAdd.1
         · exact hinv.1 r hr
       · simp only [Vector.getElem_set, List.length_append, List.length_singleton]
         split
         case isTrue h_eq =>
           have h_ti := hinv.2 i (by omega)
           have h_neg : ¬ (i < pref.length) := by omega
           rw [if_neg h_neg] at h_ti
           have h_pos : r < pref.length + 1 := by omega
           rw [if_pos h_pos]
           have h_ri : r = i := by omega
           subst h_ri
           rw [polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd.2]
           try (congr 1 <;> first | exact h_ti | rfl)
         case isFalse h_ne =>
           have h_tr := hinv.2 r hr
           by_cases hr' : r < pref.length
           · have h_pos : r < pref.length + 1 := by omega
             rw [if_pos hr'] at h_tr
             rw [if_pos h_pos]
             try exact h_tr
           · have h_neg : ¬ (r < pref.length + 1) := by omega
             rw [if_neg hr'] at h_tr
             rw [if_neg h_neg]
             try exact h_tr)
    | (refine ⟨?_, ?_⟩ <;> first
        | exact hinv.1 _ (by omega)
        | exact (‹∀ r (hr : r < 3), PolyBound _› _ (by omega))
        | omega
        | ((try clear hinv); simp only [*, List.length_take, List.length_drop, Vector.length_toList] <;> omega))
    | ((try clear hinv); omega)
    | (have hsp_i := Range.split_usize (n := 3)
         (by with_reducible assumption : ({ lo := 0, hi := 3 } : Range usize).toList = _ ++ _ :: _)
       have hi_eq : i = pref.length := hsp_i.1
       have _hlen_i : pref.length + suff.length + 1 = 3 := hsp_i.2
       subst hi_eq
       simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one,
         List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
       refine ⟨?_, ?_⟩
       · refine slice_write_chunk_step _ _ (384 * pref.length) 384 _ _ (byteEncode12Spec_len _)
           (by omega) hinv.1
           (flatten_map_len _ 384 _ fun _ => byteEncode12Spec_len _) ?_
         refine Eq.trans (‹_ = List.take (384 * pref.length) dkPke'.toList ++ _ ++ _›) ?_
         congr 1
         · congr 1
           rw [getElem!_pos _ pref.length (by omega)]
           exact h_byteEncode12
         · congr 2
           (try simp only [List.length_take, List.length_drop, Vector.length_toList]) <;> omega
       · refine slice_write_chunk_step _ _ (384 * pref.length) 384 _ _ (byteEncode12Spec_len _)
           (by omega) hinv.2
           (flatten_map_len _ 384 _ fun _ => byteEncode12Spec_len _) ?_
         refine Eq.trans (‹_ = List.take (384 * pref.length) ekPke'.toList ++ _ ++ _›) ?_
         congr 1
         · congr 1
           rw [getElem!_pos _ pref.length (by omega)]
           apply Eq.trans h_declassifySlice
           apply Eq.trans (by assumption)
           apply Eq.trans (by assumption)
           exact h_byteEncode12_2
         · congr 2
           (try simp only [List.length_take, List.length_drop, Vector.length_toList, byteEncode12Spec_len]) <;> omega)
  mp_case loop_exit.i =>
    simp only [kpkeKeyGen.Post, kPkeKeyGenSpec, length_range_usize] at *
    have hinv_rs : List.take 32 rho'.toList = _ ∧ List.take 32 sigma'.toList = _ := ‹_›
    have h_rho : rho'.toList = (Sha3.sha3_512Spec (d.toList ++ [3])).take 32 := by
      have hrho_take : rho'.toList = rho'.toList.take 32 :=
        (List.take_of_length_le (by simp [Vector.length_toList])).symm
      have hx1 : _ = d.toList := ‹_›
      have hx2 : _ = (Vector.mk { toList := [3] } rfl : Vector UInt8 1).toList := ‹_›
      rw [hrho_take, hinv_rs.1, h_sha3_512Two, hx1, hx2]
      rfl
    have h_sigma : sigma'.toList = ((Sha3.sha3_512Spec (d.toList ++ [3])).drop 32).take 32 := by
      have hsigma_take : sigma'.toList = sigma'.toList.take 32 :=
        (List.take_of_length_le (by simp [Vector.length_toList])).symm
      have hx1 : _ = d.toList := ‹_›
      have hx2 : _ = (Vector.mk { toList := [3] } rfl : Vector UInt8 1).toList := ‹_›
      rw [hsigma_take, hinv_rs.2, h_sha3_512Two, hx1, hx2]
      rfl
    have hinv_enc : List.take (384 * 3) dkPke'.toList = _ ∧ _ := ‹_›
    have hinv_t : (∀ r (hr : r < 3), PolyBound t'[r]) ∧ ∀ r (hr : r < 3), polyCoeffs t'[r] = _ := ‹_›
    have hdk_fin : dkPke'.toList =
        ((List.finRange 3).map fun (i : Fin 3) =>
          byteEncode12Spec (sampleVecCBD2Spec ((Sha3.sha3_512Spec (d.toList ++ [3])).drop 32 |>.take 32) 0)[i.val]).flatten := by
      have hdk_take : dkPke'.toList = dkPke'.toList.take 1152 :=
        (List.take_of_length_le (by simp [Vector.length_toList])).symm
      rw [hdk_take, show List.take 1152 dkPke'.toList = List.take (384 * 3) dkPke'.toList from rfl,
        hinv_enc.1, show List.range 3 = [0, 1, 2] from by decide,
        show List.finRange 3 = [0, 1, 2] from by decide]
      have hs0 := h_sampleVecCBD2.2
      change _ = sampleVecCBD2Spec sigma'.toList 0 at hs0
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
      rw [getElem!_pos _ 0 (by decide), getElem!_pos _ 1 (by decide), getElem!_pos _ 2 (by decide)]
      rw [← h_sigma, ← hs0]
      try simp only [Vector.getElem_ofFn]
      rfl
    have hek_fin : ekPke'.toList =
        ((List.finRange 3).map fun (i : Fin 3) =>
          byteEncode12Spec (Vector.ofFn (n := 3) fun (i : Fin 3) =>
            polyAddSpec (matVecMulNTTSpec ((Sha3.sha3_512Spec (d.toList ++ [3])).take 32) false
              (sampleVecCBD2Spec ((Sha3.sha3_512Spec (d.toList ++ [3])).drop 32 |>.take 32) 0))[i.val]
              (sampleVecCBD2Spec ((Sha3.sha3_512Spec (d.toList ++ [3])).drop 32 |>.take 32) 3)[i.val])[i.val]).flatten ++
          (Sha3.sha3_512Spec (d.toList ++ [3])).take 32 := by
      have hdrop : ekPke'.toList.drop 1152 = (ekPke'.toList.drop 1152).take 32 :=
        (List.take_of_length_le (by simp [Vector.length_toList])).symm
      have hrho32 : rho'.toList.take 32 = rho'.toList :=
        List.take_of_length_le (by simp [Vector.length_toList])
      rw [← List.take_append_drop 1152 ekPke'.toList, hinv.1, hdrop, hinv.2, hrho32, h_rho,
        show (1152 : Nat) = 384 * 3 from rfl, hinv_enc.2,
        show List.range 3 = [0, 1, 2] from by decide,
        show List.finRange 3 = [0, 1, 2] from by decide]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
      rw [getElem!_pos _ 0 (by decide), getElem!_pos _ 1 (by decide), getElem!_pos _ 2 (by decide)]
      have hs0 := h_sampleVecCBD2.2
      change _ = sampleVecCBD2Spec sigma'.toList 0 at hs0
      have he0 := h_sampleVecCBD2_2.2
      change _ = sampleVecCBD2Spec sigma'.toList 3 at he0
      have hm0 := h_matVecMulNTT.2
      rw [hinv_t.2 0 (by decide), hinv_t.2 1 (by decide), hinv_t.2 2 (by decide),
        if_pos (by decide), if_pos (by decide), if_pos (by decide),
        ← h_rho, ← h_sigma, ← hs0, ← he0, ← hm0]
      try simp only [Vector.getElem_ofFn]
      rfl
    exact Prod.ext hek_fin hdk_fin
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | (simp only [sampleVecCBD2.Pre] <;> decide)
    | (intro r hr
       rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> exact h_newZeroPoly)
    | (intro r hr; exact (‹∀ r (hr : r < 3), PolyBound _› r hr))
    | (simp only [polyAdd.Pre] <;> exact ⟨hinv.1 _ (by omega), h_sampleVecCBD2_2.1 _ (by omega)⟩)
    | ((try clear hinv); (try simp only [Vector.length_toList, List.length_take, List.length_drop,
         byteEncode12Spec_len, Nat.min_def, *]) <;> (try repeat split) <;>
         first | trivial | decide | omega)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 14 (`K-PKE.Encrypt`): encrypts secret `m` under public `ekPke` with randomness `r`.
public mp def kpkeEncrypt (ekPke : &Arr UInt8 1184) (m r : &Arr (Secret UInt8) 32)
    (ct : &mut Arr (Secret UInt8) 1088)
    ensures ct'.toList = kPkeEncryptSpec ekPke.toList m.toList r.toList : Unit := do
  let zeroP := newZeroPoly ()
  let mut t : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  let mut tmp := newZeroPoly ()
  let mut ekTmp := zeroSec384 ()
  for i in 0...<3 invariant pref _ =>
      (∀ j (hj : j < 3), PolyBound t'[j]) ∧
      ∀ j (hj : j < 3), j < pref.length → polyCoeffs t'[j] = byteDecode12Spec ((ekPke.toList.drop (384 * j)).take 384) do
    widenSlice (&mut ekTmp[0...<384]) (&ekPke[384 * i...<384 * (i + 1)])
    byteDecode12 (&ekTmp[0...<384]) (&mut tmp)
    t[i] := tmp
  let mut rho : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      rho'.toList.take pref.length = (ekPke.toList.drop 1152).take pref.length do
    rho[i] := ekPke[1152 + i]
  let mut y : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  sampleVecCBD2 (&r) 0 (&mut y)
  let mut u : Arr (Poly Secrecy.secret) 3 := #v[zeroP, zeroP, zeroP]
  matVecMulNTT (&rho) true (&y) (&mut u)
  let mut uSum := newZeroPoly ()
  for i in 0...<3 invariant pref _ =>
      ct'.toList.take (320 * pref.length) =
        ((List.range pref.length).map fun j =>
          encodeCompress10Spec (polyAddSpec (invNttSpec (polyCoeffs u[j]!))
            (samplePolyCBD2Spec r.toList (UInt8.ofNat (3 + j))))).flatten do
    let mut ui := u[i]
    invNtt (&mut ui)
    samplePolyCBD2 (&r) ((3 + i).toUInt8) (&mut tmp)
    polyAdd (&ui) (&tmp) (&mut uSum)
    encodeCompress10 (&uSum) (&mut ct[320 * i...<320 * (i + 1)])
  let mut accV := newZeroPoly ()
  innerProdNTT (&t) (&y) (&mut accV)
  invNtt (&mut accV)
  let mut e2 := newZeroPoly ()
  let mut mu := newZeroPoly ()
  samplePolyCBD2 (&r) 6 (&mut e2)
  decodeDecompress1 (&m) (&mut mu)
  let mut vSum := newZeroPoly ()
  let accFin := accV
  polyAdd (&accFin) (&e2) (&mut tmp)
  polyAdd (&tmp) (&mu) (&mut vSum)
  encodeCompress4 (&vSum) (&mut ct[960...<1088])

set_option mp.proofHeartbeats 1200000 in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
mp prove kpkeEncrypt by
  mp_vcgen
  all_goals try (have hsp := Range.split_usize (n := 3) (by with_reducible assumption); have := hsp.1; have := hsp.2)
  all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [widenSlice.Pre, widenSlice.Post, byteDecode12.Pre, byteDecode12.Post,
    matVecMulNTT.Pre, matVecMulNTT.Post, sampleVecCBD2.Pre, sampleVecCBD2.Post,
    samplePolyCBD2.Pre, samplePolyCBD2.Post, decodeDecompress1.Pre, decodeDecompress1.Post,
    encodeCompress10.Pre, encodeCompress10.Post, encodeCompress4.Pre, encodeCompress4.Post,
    newZeroPoly.Post, invNtt.Pre, invNtt.Post,
    polyAdd.Pre, polyAdd.Post, innerProdNTT.Pre, innerProdNTT.Post, Slice.len,
    Slice.toList_ofVector, Vector.length_toList, beq_iff_eq, Scalar.toNat_usize, Scalar.bound_usize,
    sizeMax, List.length_nil] at *
  mp_case loop_entry.i =>
    first
    | (exfalso; omega)
    | omega
    | (refine ⟨fun j hj => ?_, fun j hj hlt => by omega⟩; rw [getElem_rep3]; exact h_newZeroPoly)
    | exact rfl
    | (simp only [Nat.mul_zero, List.take_zero, List.range_zero, List.map_nil, List.flatten_nil]; rfl)
  mp_case loop_step.i =>
    first
    | (exfalso; omega)
    | omega
    | ((try clear hinv); (try simp only [Vector.length_toList, *]) <;> omega)
    | (have hlen := congrArg List.length (by assumption : _ = ekTmp'.toList)
       rw [hlen, Vector.length_toList]; omega)
    | (have hlen := congrArg List.length
         (by assumption : _ = List.take (320 * (i + 1) - 320 * i) (List.drop (320 * i) ct'.toList))
       rw [hlen, List.length_take, List.length_drop, Vector.length_toList, Nat.min_def]
       (try split) <;> omega)
    | (have hsp_i := Range.split_usize (n := 3)
         (by with_reducible assumption : ({ lo := 0, hi := 3 } : Range usize).toList = _ ++ _ :: _)
       have hi_eq : i = pref.length := hsp_i.1
       subst hi_eq
       refine ⟨fun j hj => ?_, fun j hj hlt => ?_⟩
       · simp only [Vector.getElem_set]; split
         · exact h_byteDecode12.1
         · exact hinv.1 j hj
       · simp only [Vector.getElem_set, List.length_append, List.length_singleton] at *
         split
         case isTrue h_eq =>
           have h_ji : j = pref.length := by omega
           subst h_ji
           rw [h_byteDecode12.2]
           congr 1
           have h_ekslice : _ = List.take (384 * (pref.length + 1) - 384 * pref.length)
               (List.drop (384 * pref.length) ekPke.toList) := ‹_›
           apply Eq.trans (by assumption)
           apply Eq.trans (by assumption)
           apply Eq.trans h_widenSlice
           rw [h_ekslice, show 384 * (pref.length + 1) - 384 * pref.length = 384 by omega]
         · exact hinv.2 j hj (by omega))
    | (cases (Range.split_usize (n := 32)
         (by with_reducible assumption : ({ lo := 0, hi := 32 } : Range usize).toList = _ ++ _ :: _)).1
       (try simp only [List.length_append, List.length_singleton])
       exact slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _
         (by simp [List.getElem_drop, Vector.getElem_toList]) hinv)
    | (have hsp_i := Range.split_usize (n := 3)
         (by with_reducible assumption : ({ lo := 0, hi := 3 } : Range usize).toList = _ ++ _ :: _)
       have hi_eq : i = pref.length := hsp_i.1
       subst hi_eq
       (try simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one,
         List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton])
       refine slice_write_chunk_step _ _ (320 * pref.length) 320 (encodeCompress10Spec _) _
         (encodeCompress10Spec_len _) (by omega) hinv
         (flatten_map_len _ 320 _ fun _ => encodeCompress10Spec_len _) ?_
       rw [if_neg (by decide)]
       refine Eq.trans (‹_ = List.take (320 * pref.length) ct'.toList ++ _ ++ _›) ?_
       refine congrArg2 (· ++ ·) (congrArg2 (· ++ ·) rfl ?_) (congrArg (fun k => List.drop k ct'.toList) (by omega))
       rw [h_encodeCompress10, polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd.2, h_invNtt.2, h_samplePolyCBD2.2]
       refine congrArg encodeCompress10Spec (congrArg2 polyAddSpec ?_ ?_)
       · refine congrArg invNttSpec (congrArg polyCoeffs ?_)
         rw [getElem!_pos _ pref.length (by omega)]
       · rw [UInt8.ofNat_toNat])
  mp_case loop_exit.i =>
    first
    | decide
    | omega
    | (refine ⟨by decide, ?_⟩
       have hlen := congrArg List.length
         (by assumption : _ = List.take (1088 - 960) (List.drop 960 _))
       rw [hlen, List.length_take, List.length_drop, Vector.length_toList, Nat.min_def]
       (try split) <;> omega)
    | (try simp only [length_range_usize] at *
       have hinv_t : (∀ j (hj : j < 3), PolyBound t'[j]) ∧
           ∀ j (hj : j < 3), j < 3 → polyCoeffs t'[j] = byteDecode12Spec ((ekPke.toList.drop (384 * j)).take 384) := ‹_›
       have hinv_rho : List.take 32 rho'.toList = List.take 32 (List.drop 1152 ekPke.toList) := ‹_›
       have h_rho : rho'.toList = (ekPke.toList.drop 1152).take 32 := by
         rw [← hinv_rho]
         exact (List.take_of_length_le (by simp [Vector.length_toList])).symm
       have ht_eq : (Vector.ofFn fun i => polyCoeffs t'[i]) =
           Vector.ofFn fun (i : Fin 3) => byteDecode12Spec ((ekPke.toList.drop (384 * i.val)).take 384) :=
         Vector.ext fun j hj => by simpa [Vector.getElem_ofFn] using hinv_t.2 j hj (by omega)
       try simp only [kpkeEncrypt.Post, kPkeEncryptSpec]
       have h_fin_ct : _ = List.take 960 ct'.toList ++ _ ++ List.drop (960 + (1088 - 960)) ct'.toList := ‹_›
       rw [h_fin_ct]
       rw [List.drop_of_length_le (by simp [Vector.length_toList]), List.append_nil]
       refine congrArg2 (· ++ ·) ?_ ?_
       · rw [show (960 : Nat) = 320 * 3 from rfl, hinv,
           show List.range 3 = [0, 1, 2] from by decide,
           show List.finRange 3 = [0, 1, 2] from by decide]
         simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
         rw [getElem!_pos _ 0 (by decide), getElem!_pos _ 1 (by decide), getElem!_pos _ 2 (by decide)]
         have hs0 := h_sampleVecCBD2.2
         change _ = sampleVecCBD2Spec _ 0 at hs0
         rw [← h_rho, ← hs0, ← h_matVecMulNTT.2]
         try simp only [Vector.getElem_ofFn,
           show UInt8.ofNat (3 + 0) = 3 from rfl,
           show UInt8.ofNat (3 + 1) = 4 from rfl,
           show UInt8.ofNat (3 + 2) = 5 from rfl]
         refine congrArg2 (· ++ ·) ?_ (congrArg2 (· ++ ·) ?_ (congrArg2 (· ++ ·) ?_ rfl)) <;>
           refine congrArg encodeCompress10Spec (congrArg2 polyAddSpec ?_ rfl) <;>
           exact congrArg invNttSpec (congrArg polyCoeffs (by rfl))
       · rw [h_encodeCompress4, polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd_2.2,
           polyCoeffs_polyAdd (ℓ := Secrecy.secret) h_polyAdd.2,
           h_invNtt.2, h_innerProdNTT.2, h_samplePolyCBD2.2, h_decodeDecompress1.2, ht_eq, h_sampleVecCBD2.2]
         simp only [show UInt8.toNat 0 = 0 from rfl, show UInt8.ofNat (UInt8.toNat 6) = 6 from rfl])
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | assumption
    | (exact ‹∀ r (hr : r < 3), PolyBound _› _ (by omega))
    | (exact h_invNtt.1)
    | (exact ⟨h_invNtt.1, h_samplePolyCBD2.1⟩)
    | (exact ⟨h_polyAdd.1, h_decodeDecompress1.1⟩)
    | (exact ⟨‹PolyBound _›, by assumption⟩)
    | (exact ⟨hinv_1.1, ‹∀ r (hr : r < 3), PolyBound _›⟩)
    | (refine ⟨h_polyAdd.1, ?_⟩
       simp only [Vector.length_toList, List.length_take, List.length_drop, *]; omega)
    | (refine ⟨h_polyAdd_2.1, ?_⟩
       simp only [Vector.length_toList, List.length_take, List.length_drop, *]; omega)
    | ((try clear hinv); (try simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.min_def, *]) <;>
         (try split) <;> first | trivial | decide | omega)

set_option maxRecDepth 16384 in
set_option mp.autoProve false in
-- Allocate a zeroed 128-byte secret buffer.
mp def zeroSec128 (_u : Unit) ensures True : Arr (Secret UInt8) 128 := do
  let a : Arr (Secret UInt8) 128 := .replicate _ 0
  return a

set_option maxRecDepth 16384 in
mp prove zeroSec128 by mp_vcgen; all_goals first | trivial | simp [zeroSec128.Post]

set_option mp.autoProve false in
-- FIPS 203 Algorithm 15 (`K-PKE.Decrypt`): constant-time decryption.
public mp def kpkeDecrypt (dkPke : &Arr (Secret UInt8) 1152) (ct : &Arr UInt8 1088)
    (mOut : &mut Arr (Secret UInt8) 32)
    ensures mOut'.toList = kPkeDecryptSpec dkPke.toList ct.toList : Unit := do
  let mut ctSecU := zeroSec320 ()
  let mut ctSecV := zeroSec128 ()
  let mut acc := newZeroPoly ()
  zeroPoly (&mut acc)
  let mut u := newZeroPoly ()
  let mut s := newZeroPoly ()
  let mut prod := newZeroPoly ()
  for i in 0...<3 invariant pref _ =>
      PolyBound acc' ∧
      polyCoeffs acc' = (List.range pref.length).foldl (fun a j =>
        polyAddSpec a (mulNttsSpec
          (byteDecode12Spec ((dkPke.toList.drop (384 * j)).take 384))
          (nttSpec (decodeDecompress10Spec ((ct.toList.drop (320 * j)).take 320))))) zeroPolySpec do
    widenSlice (&mut ctSecU[0...<320]) (&ct[320 * i...<320 * (i + 1)])
    decodeDecompress10 (&ctSecU[0...<320]) (&mut u)
    ntt (&mut u)
    byteDecode12 (&dkPke[384 * i...<384 * (i + 1)]) (&mut s)
    mulNtts (&s) (&u) (&mut prod)
    let accCur := acc
    polyAdd (&accCur) (&prod) (&mut acc)
  invNtt (&mut acc)
  widenSlice (&mut ctSecV[0...<128]) (&ct[960...<1088])
  let mut v := newZeroPoly ()
  decodeDecompress4 (&ctSecV[0...<128]) (&mut v)
  let mut w := newZeroPoly ()
  let accFin := acc
  polySub (&v) (&accFin) (&mut w)
  encodeCompress1 (&w) (&mut mOut)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
mp prove kpkeDecrypt by
  mp_vcgen
  all_goals try rfl
  all_goals try (have hsp := Range.split_usize (n := 3) (by with_reducible assumption); have := hsp.1; have := hsp.2)
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [widenSlice.Pre, widenSlice.Post, decodeDecompress10.Pre, decodeDecompress10.Post,
    byteDecode12.Pre, byteDecode12.Post, decodeDecompress4.Pre, decodeDecompress4.Post,
    zeroPoly.Pre, zeroPoly.Post, newZeroPoly.Post, ntt.Pre, ntt.Post, mulNtts.Pre, mulNtts.Post, polyAdd.Pre, polyAdd.Post,
    invNtt.Pre, invNtt.Post, polySub.Pre, polySub.Post, encodeCompress1.Pre, encodeCompress1.Post,
    Slice.len, Slice.toList_ofVector, Vector.length_toList, beq_iff_eq,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax, List.length_nil] at *
  mp_case pre.Millipede.Lib.Crypto.MlKem.widenSlice =>
    all_goals try simp only [Vector.length_toList, List.length_take, List.length_drop, *]
    all_goals first | trivial | decide | omega
  mp_case pre.Millipede.Lib.Crypto.MlKem.decodeDecompress10 =>
    all_goals try simp only [Vector.length_toList, List.length_take, List.length_drop, *]
    all_goals first | trivial | decide | omega
  mp_case pre.Millipede.Lib.Crypto.MlKem.byteDecode12 =>
    all_goals try simp only [Vector.length_toList, List.length_take, List.length_drop, *]
    all_goals first | trivial | decide | omega
  mp_case pre.Millipede.Lib.Crypto.MlKem.ntt =>
    exact h_decodeDecompress10.1
  mp_case pre.Millipede.Lib.Crypto.MlKem.mulNtts =>
    exact ⟨h_byteDecode12.1, h_ntt.1⟩
  mp_case pre.Millipede.Lib.Crypto.MlKem.polyAdd =>
    exact ⟨hinv.1, h_mulNtts.1⟩
  mp_case pre.Millipede.Lib.Crypto.MlKem.invNtt =>
    exact hinv.1
  mp_case pre.Millipede.Lib.Crypto.MlKem.decodeDecompress4 =>
    all_goals try simp only [Vector.length_toList, List.length_take, List.length_drop, *]
    all_goals first | trivial | decide | omega
  mp_case pre.Millipede.Lib.Crypto.MlKem.polySub =>
    exact ⟨h_decodeDecompress4.1, h_invNtt.1⟩
  mp_case pre.Millipede.Lib.Crypto.MlKem.encodeCompress1 =>
    exact h_polySub.1
  mp_case obligation =>
    try have := Range.split_usize (n := 3) (by with_reducible assumption)
    first | rfl | trivial | omega
  mp_case loop_entry.i =>
    exact ⟨h_zeroPoly.1, h_zeroPoly.2⟩
  mp_case loop_step.i =>
    first
    | rfl
    | trivial
    | omega
    | assumption
    | (try clear hinv; simp only [Vector.length_toList, *]; omega)
    | (have hsp_i := Range.split_usize (n := 3) (by with_reducible assumption)
       have hi_eq : i = pref.length := hsp_i.1
       subst hi_eq
       refine ⟨by apply And.left; assumption, ?_⟩
       try simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
         List.foldl_cons, List.foldl_nil]
       apply Eq.trans
       · apply polyCoeffs_polyAdd (ℓ := Secrecy.secret)
         apply And.right; assumption
       apply congrArg2 polyAddSpec hinv.2
       apply Eq.trans
       · apply And.right; assumption
       apply congrArg2 mulNttsSpec
       · apply Eq.trans
         · apply And.right; assumption
         have hdk_s : _ = List.take (384 * (pref.length + 1) - 384 * pref.length)
             (List.drop (384 * pref.length) dkPke.toList) := ‹_›
         rw [hdk_s, show 384 * (pref.length + 1) - 384 * pref.length = 384 by omega]
       · apply Eq.trans
         · apply And.right; assumption
         apply congrArg nttSpec
         apply Eq.trans
         · apply And.right; assumption
         apply congrArg decodeDecompress10Spec
         have hct_u : _ = List.take (320 * (pref.length + 1) - 320 * pref.length)
             (List.drop (320 * pref.length) ct.toList) := ‹_›
         apply Eq.trans (by assumption)
         apply Eq.trans (by assumption)
         apply Eq.trans h_widenSlice
         rw [hct_u, show 320 * (pref.length + 1) - 320 * pref.length = 320 by omega])
  mp_case loop_exit.i =>
    first
    | (apply And.intro <;> first
       | omega
       | (try clear hinv
          try clear h_invNtt
          simp only [Vector.length_toList, *] <;> omega))
    | omega
    | (try simp only [length_range_usize] at *
       apply Eq.trans
       · exact (by assumption)
       apply congrArg encodeCompress1Spec
       apply Eq.trans
       · apply polyCoeffs_polySub (ℓ := Secrecy.secret)
         apply And.right; assumption
       apply congrArg2 polySubSpec
       · apply Eq.trans
         · apply And.right; assumption
         apply congrArg decodeDecompress4Spec
         apply Eq.trans (by assumption)
         apply Eq.trans (by assumption)
         apply Eq.trans (by assumption)
         have hct_v : _ = List.take (1088 - 960) (List.drop 960 ct.toList) := ‹_›
         rw [hct_v, show (1088 : Nat) - 960 = 128 from rfl]
       · apply Eq.trans
         · apply And.right; assumption
         apply congrArg invNttSpec
         rw [hinv.2]
         dsimp only
         rw [← foldl_finRange3_eq_range3])
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | assumption
    | (exact hinv.1)
    | (exact h_decodeDecompress10.1)
    | (exact ⟨h_byteDecode12.1, h_ntt.1⟩)
    | (exact ⟨hinv.1, h_mulNtts.1⟩)
    | (exact ⟨h_decodeDecompress4.1, h_invNtt.1⟩)
    | (exact h_polySub.1)
    | ((try clear hinv); (try simp only [Vector.length_toList, *]) <;>
         first | trivial | decide | omega)
    | (have hsp_i := Range.split_usize (n := 3) (by with_reducible assumption)
       have hi_eq : i = pref.length := hsp_i.1
       subst hi_eq
       refine ⟨by apply And.left; assumption, ?_⟩
       try simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
         List.foldl_cons, List.foldl_nil]
       apply Eq.trans
       · apply polyCoeffs_polyAdd (ℓ := Secrecy.secret)
         apply And.right; assumption
       apply congrArg2 polyAddSpec hinv.2
       apply Eq.trans
       · apply And.right; assumption
       apply congrArg2 mulNttsSpec
       · apply Eq.trans
         · apply And.right; assumption
         have hdk_s : _ = List.take (384 * (pref.length + 1) - 384 * pref.length)
             (List.drop (384 * pref.length) dkPke.toList) := ‹_›
         rw [hdk_s, show 384 * (pref.length + 1) - 384 * pref.length = 384 by omega]
       · apply Eq.trans
         · apply And.right; assumption
         apply congrArg nttSpec
         apply Eq.trans
         · apply And.right; assumption
         apply congrArg decodeDecompress10Spec
         have hct_u : _ = List.take (320 * (pref.length + 1) - 320 * pref.length)
             (List.drop (320 * pref.length) ct.toList) := ‹_›
         apply Eq.trans (by assumption)
         apply Eq.trans (by assumption)
         apply Eq.trans h_widenSlice
         rw [hct_u, show 320 * (pref.length + 1) - 320 * pref.length = 320 by omega])

set_option mp.autoProve false in
-- FIPS 203 Algorithm 16 (`ML-KEM.KeyGen_internal`).
public mp def mlKemKeyGenInternal (d z : &Arr (Secret UInt8) 32)
    (ek : &mut Arr UInt8 1184) (dk : &mut Arr (Secret UInt8) 2400)
    ensures (ek'.toList, dk'.toList) = mlKemKeyGenInternalSpec d.toList z.toList : Unit := do
  let mut dkPke := zeroSec1152 ()
  kpkeKeyGen (&d) (&mut ek) (&mut dkPke)
  copySlice (&mut dk[0...<1152]) (&dkPke[0...<1152])
  let mut h : Arr UInt8 32 := .replicate _ 0
  Sha3.sha3_256 (&ek[0...<1184]) (&mut h)
  widenSlice (&mut dk[1152...<2336]) (&ek[0...<1184])
  for i in 0...<32 invariant pref _ =>
      dk'.toList.take 2336 = dkPke.toList ++ ek.toList ∧
      (dk'.toList.drop 2336).take pref.length = h.toList.take pref.length ∧
      (dk'.toList.drop 2368).take pref.length = z.toList.take pref.length do
    let hi : Secret UInt8 := h[i]
    dk[2336 + i] := hi
    dk[2368 + i] := z[i]

set_option maxRecDepth 16384 in
mp prove mlKemKeyGenInternal by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [kpkeKeyGen.Pre, kpkeKeyGen.Post, copySlice.Pre, copySlice.Post,
    Sha3.sha3_256.Pre, Sha3.sha3_256.Post, widenSlice.Pre, widenSlice.Post,
    Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax, List.length_nil] at *
  mp_case loop_entry.i =>
    refine ⟨?_, rfl, rfl⟩
    have hdk_pre : _ = List.take 1152 _ ++ _ ++ List.drop 2336 _ := ‹_›
    have hdk_0 : _ = List.take 0 _ ++ _ ++ List.drop 1152 _ := ‹_›
    rw [hdk_pre, hdk_0, List.take_zero, List.nil_append, h_copySlice, h_widenSlice]
    have h_tk : ∀ (u : Vector UInt8 1152) (v : List UInt8),
        List.take 1152 (u.toList ++ v) = u.toList := fun u v => by
      rw [List.take_append, List.take_of_length_le (by simp [Vector.length_toList])]
      simp [Vector.length_toList]
    have h_tk2 : ∀ (u : Vector UInt8 1152) (w : Vector UInt8 1184) (v : List UInt8),
        List.take 2336 (u.toList ++ w.toList ++ v) = u.toList ++ w.toList := fun u w v => by
      rw [List.take_append, List.take_of_length_le (by simp [Vector.length_toList])]
      simp [Vector.length_toList]
    have h_s1 : ∀ (xs : Slice UInt8) (v : Vector UInt8 1152),
        xs.toList = v.toList → List.take 1152 (xs.toList ++ List.drop 1152 dk.toList) = v.toList :=
      fun _ _ h => by rw [h, h_tk]
    have h_s2 : ∀ (xs : Slice UInt8) (w : Vector UInt8 1184) (u : Vector UInt8 1152) (l : List UInt8),
        xs.toList = w.toList → List.take 2336 (u.toList ++ xs.toList ++ l) = u.toList ++ w.toList :=
      fun _ _ _ _ h => by rw [h, h_tk2]
    rw [h_s1 _ _ (by assumption), h_s2 _ _ _ _ (by assumption)]
  mp_case loop_step.i =>
    first
    | decide
    | omega
    | (rcases Range.split_usize (n := 32) ‹_› with ⟨rfl, _⟩
       refine ⟨?_, ?_, ?_⟩
       · (try rw [list_take_set_ge _ _ 2336 (by omega) _ (by omega)])
         (try rw [list_take_set_ge _ _ 2336 (by omega) _ (by omega)])
         (try exact hinv.1)
       · simp only [List.length_append, List.length_singleton]
         have h1 : ∀ (a : Vector UInt8 2400) (v : UInt8) (hv : 2368 + pref.length < 2400),
             ((a.set (2368 + pref.length) v hv).toList.drop 2336).take (pref.length + 1) =
             (a.toList.drop 2336).take (pref.length + 1) := fun a v hv => by
           refine List.ext_getElem (by (try simp) <;> omega) fun k hk _ => ?_
           try simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, Vector.getElem_set]
           try rw [ite_eq_right (fun h => by (try simp at hk) <;> omega)]
         (try rw [h1]); (try rw [list_drop_take_set_succ _ 2336 pref.length (by omega)]); (try rw [hinv.2.1])
         (try rw [List.take_succ_eq_append_getElem (by (try simp) <;> omega)]); (try rw [Vector.getElem_toList])
       · simp only [List.length_append, List.length_singleton]
         have h2 : ∀ (a : Vector UInt8 2400) (v : UInt8) (hv : 2336 + pref.length < 2400),
             ((a.set (2336 + pref.length) v hv).toList.drop 2368).take pref.length =
             (a.toList.drop 2368).take pref.length := fun a v hv => by
           refine List.ext_getElem (by (try simp) <;> omega) fun k hk _ => ?_
           try simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, Vector.getElem_set]
           try rw [ite_eq_right (fun h => by (try simp at hk) <;> omega)]
         (try rw [list_drop_take_set_succ _ 2368 pref.length (by omega)]); (try rw [h2]); (try rw [hinv.2.2])
         (try rw [List.take_succ_eq_append_getElem (by (try simp) <;> omega)]); (try rw [Vector.getElem_toList]))
  mp_case loop_exit.i =>
    simp only [mlKemKeyGenInternal.Post, mlKemKeyGenInternalSpec, length_range_usize] at *
    have h_fin : ∀ (dk_out : Vector UInt8 2400) (dkpke : Vector UInt8 1152)
        (ek_out : Vector UInt8 1184) (hv hz : Vector UInt8 32),
        dk_out.toList.take 2336 = dkpke.toList ++ ek_out.toList →
        (dk_out.toList.drop 2336).take 32 = hv.toList.take 32 →
        (dk_out.toList.drop 2368).take 32 = hz.toList.take 32 →
        dk_out.toList = dkpke.toList ++ ek_out.toList ++ hv.toList ++ hz.toList := by
      intro dk_out dkpke ek_out hv hz h1 h2 h3
      rw [← List.take_append_drop 2336 dk_out.toList, h1]
      have h_drop2336 : dk_out.toList.drop 2336 = (dk_out.toList.drop 2336).take 32 ++ dk_out.toList.drop 2368 := by
        conv => lhs; rw [← List.take_append_drop 32 (dk_out.toList.drop 2336), List.drop_drop]
      have h_drop2368 : dk_out.toList.drop 2368 = (dk_out.toList.drop 2368).take 32 :=
        (List.take_of_length_le (by simp [Vector.length_toList])).symm
      (try rw [h_drop2336]); (try rw [h_drop2368]); (try rw [h2]); (try rw [h3])
      (try rw [List.take_of_length_le (by try simp [Vector.length_toList])])
      (try rw [List.take_of_length_le (by try simp [Vector.length_toList])])
      try simp [List.append_assoc]
    have h_sha : ∀ (x : Slice UInt8) (v : Vector UInt8 1184) (b : Vector UInt8 32),
        b.toList = Sha3.sha3_256Spec x.toList → x.toList = v.toList → b.toList = Sha3.sha3_256Spec v.toList :=
      fun _ _ _ hs hx => by rw [hs, hx]
    rw [← h_kpkeKeyGen]; dsimp only
    refine Prod.ext rfl ?_
    rw [h_fin _ _ _ _ _ hinv.1 hinv.2.1 hinv.2.2, h_sha _ _ _ h_sha3_256 ‹_›]
  all_goals
    first
    | trivial
    | decide
    | (exfalso; omega)
    | omega
    | ((try simp only [Vector.length_toList, List.length_take, List.length_drop,
         List.length_append, Nat.min_def, *]) <;> first | trivial | decide | omega | (exfalso; decide) | (exfalso; omega))

set_option mp.autoProve false in
-- FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal`), returning `false` if `ek` fails modulus validation.
public mp def mlKemEncapsInternal (ek : &Arr UInt8 1184) (m : &Arr (Secret UInt8) 32)
    (kOut : &mut Arr (Secret UInt8) 32) (ctOut : &mut Arr UInt8 1088)
    ensures (result = checkEkModulusSpec ek.toList) ∧
      (if result then mlKemEncapsInternalSpec ek.toList m.toList = some (kOut'.toList, ctOut'.toList)
       else mlKemEncapsInternalSpec ek.toList m.toList = none) : Bool := do
  if !checkEkModulus (&ek) then
    return false
  let mut h : Arr UInt8 32 := .replicate _ 0
  Sha3.sha3_256 (&ek[0...<1184]) (&mut h)
  let mut hSec : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      hSec'.toList.take pref.length = h.toList.take pref.length do
    let hi : Secret UInt8 := h[i]
    hSec[i] := hi
  let mut kr : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&m[0...<32]) (&hSec[0...<32]) (&mut kr)
  for i in 0...<32 invariant pref _ =>
      kOut'.toList.take pref.length = kr.toList.take pref.length do
    kOut[i] := kr[i]
  let mut r : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      r'.toList.take pref.length = (kr.toList.drop 32).take pref.length do
    r[i] := kr[32 + i]
  let mut ctSec := zeroSec1088 ()
  kpkeEncrypt (&ek) (&m) (&r) (&mut ctSec)
  declassifySlice (&mut ctOut[0...<1088]) (&ctSec[0...<1088])
  return true

set_option maxRecDepth 16384 in
mp prove mlKemEncapsInternal by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by omega)] at *)
  all_goals try simp only [checkEkModulus.Pre, checkEkModulus.Post, Sha3.sha3_256.Pre, Sha3.sha3_256.Post,
    sha3_512Two.Pre, sha3_512Two.Post, kpkeEncrypt.Pre, kpkeEncrypt.Post,
    declassifySlice.Pre, declassifySlice.Post, Slice.len, Slice.toList_ofVector,
    Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, List.length_nil] at *
  mp_case post.then =>
    simp only [mlKemEncapsInternal.Post, mlKemEncapsInternalSpec]
    have hchk : checkEkModulusSpec ek.toList = false := by
      simpa [h_checkEkModulus] using h_then
    rw [hchk]; exact ⟨rfl, rfl⟩
  mp_case loop_entry.i => exact rfl
  mp_case loop_step.i =>
    first
    | ((try clear hinv); (try simp only [*]);
       first | trivial | decide | (exfalso; decide) | (exfalso; omega) | omega)
    | (rcases Range.split_usize (n := 32) ‹_› with ⟨rfl, _⟩
       simp only [List.length_append, List.length_singleton]
       exact slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _ rfl hinv)
    | (rcases Range.split_usize (n := 32) ‹_› with ⟨rfl, _⟩
       simp only [List.length_append, List.length_singleton]
       exact slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _
         (by simp [List.getElem_drop, Vector.getElem_toList]) hinv)
  mp_case loop_exit.i =>
    first
    | ((try clear hinv); (try simp only [Vector.length_toList, *]);
       first | trivial | decide | (exfalso; decide) | (exfalso; omega) | omega)
    | (simp only [mlKemEncapsInternal.Post, mlKemEncapsInternalSpec, length_range_usize] at *
       have hchk : checkEkModulusSpec ek.toList = true := by
         have h1 : ∃ b : Bool, b = checkEkModulusSpec ek.toList ∧ ¬(!b) = true :=
           ⟨_, h_checkEkModulus, by assumption⟩
         rcases h1 with ⟨b, hb1, hb2⟩
         rw [← hb1]; simpa using hb2
       rw [hchk]; refine ⟨rfl, ?_⟩
       have h_fin :
           ∀ (xek xm xh xct : Slice UInt8) (hv hsec : Vector UInt8 32) (krv : Vector UInt8 64)
             (rv : Vector UInt8 32) (ctsec : Vector UInt8 1088) (n : Nat) (b : Vector UInt8 n) (ctv : Vector UInt8 1088),
           hv.toList = Sha3.sha3_256Spec xek.toList → xek.toList = ek.toList →
           List.take 32 hsec.toList = List.take 32 hv.toList →
           krv.toList = Sha3.sha3_512Spec (xm.toList ++ xh.toList) →
           xm.toList = m.toList → xh.toList = hsec.toList →
           List.take 32 kOut'.toList = List.take 32 krv.toList →
           List.take 32 rv.toList = List.take 32 (List.drop 32 krv.toList) →
           ctsec.toList = kPkeEncryptSpec ek.toList m.toList rv.toList →
           xct.toList = ctsec.toList → b.toList = xct.toList → ctv.toList = b.toList →
           (let kr := Sha3.sha3_512Spec (m.toList ++ Sha3.sha3_256Spec ek.toList)
            kOut'.toList = kr.take 32 ∧ ctv.toList = kPkeEncryptSpec ek.toList m.toList ((kr.drop 32).take 32)) := by
         intro xek xm xh xct hv hsec krv rv ctsec n b ctv
           h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
         have h32 : ∀ (v : Vector UInt8 32), List.take 32 v.toList = v.toList :=
           fun v => List.take_of_length_le (by simp [Vector.length_toList])
         have hh : hsec.toList = Sha3.sha3_256Spec ek.toList := by
           rw [← h32 hsec, h3, h32 hv, h1, h2]
         have hkr : krv.toList = Sha3.sha3_512Spec (m.toList ++ Sha3.sha3_256Spec ek.toList) := by
           rw [h4, h5, h6, hh]
         have hrv : rv.toList = (krv.toList.drop 32).take 32 := by rw [← h32 rv, h8]
         exact ⟨by rw [← h32 kOut', h7, hkr], by rw [h12, h11, h10, h9, hrv, hkr]⟩
       rcases h_fin _ _ _ _ _ _ _ _ _ _ _ _
         h_sha3_256 (by assumption) (by assumption) h_sha3_512Two (by assumption) (by assumption)
         (by assumption) hinv h_kpkeEncrypt (by assumption) h_declassifySlice (by assumption) with ⟨hk, hct⟩
       simp only [hk, hct, ite_true])
  all_goals
    first
    | trivial
    | decide
    | (exfalso; decide)
    | (exfalso; omega)
    | omega
    | ((try simp only [Vector.length_toList, *]) <;>
         first | trivial | decide | (exfalso; decide) | (exfalso; omega) | omega)

set_option mp.autoProve false in
-- Validate `dk` hash and embedded `ek` modulus, extracting `ekPub`, `hStored`, and `zSec`.
private mp def mlKemDecapsValidate (dk : &Arr (Secret UInt8) 2400)
    (ekPub : &mut Arr UInt8 1184) (hStored zSec : &mut Arr (Secret UInt8) 32)
    ensures (result = mlKemDecapsValidSpec dk.toList) ∧
      ekPub'.toList = (dk.toList.drop 1152).take 1184 ∧
      hStored'.toList = (dk.toList.drop 2336).take 32 ∧
      zSec'.toList = (dk.toList.drop 2368).take 32 : Bool := do
  -- `ek` embedded in `dk` is the public encapsulation key needed by `SampleNTT` and key validation.
  declassifySlice (&mut ekPub[0...<1184]) (&dk[1152...<2336])
  let mut hCalc : Arr UInt8 32 := .replicate _ 0
  Sha3.sha3_256 (&ekPub[0...<1184]) (&mut hCalc)
  let mut hCalcSec : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      hCalcSec'.toList.take pref.length = hCalc.toList.take pref.length ∧
      hStored'.toList.take pref.length = (dk.toList.drop 2336).take pref.length ∧
      zSec'.toList.take pref.length = (dk.toList.drop 2368).take pref.length do
    let hc : Secret UInt8 := hCalc[i]
    hCalcSec[i] := hc
    hStored[i] := dk[2336 + i]
    zSec[i] := dk[2368 + i]
  let eqFlag := ctEq32 (&hCalcSec) (&hStored)
  if declassify eqFlag == 0 || !checkEkModulus (&ekPub) then
    return false
  return true

mp prove mlKemDecapsValidate by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by decide)] at *)
  all_goals try simp only [declassifySlice.Pre, declassifySlice.Post, Sha3.sha3_256.Pre,
    Sha3.sha3_256.Post, ctEq32.Pre, ctEq32.Post, checkEkModulus.Pre, checkEkModulus.Post,
    Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax, List.length_nil] at *
  mp_case loop_entry.i => exact ⟨rfl, rfl, rfl⟩
  mp_case loop_step.i =>
    first
    | ((try clear hinv); (try simp only [*]) <;> first | trivial | decide | omega)
    | (rcases Range.split_usize (n := 32) ‹_› with ⟨rfl, _⟩
       simp only [List.length_append, List.length_singleton]
       refine ⟨slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _ rfl hinv.1,
         slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _
           (by simp [List.getElem_drop, Vector.getElem_toList]) hinv.2.1,
         slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _
           (by simp [List.getElem_drop, Vector.getElem_toList]) hinv.2.2⟩)
  mp_case loop_exit.i =>
    first
    | ((try clear hinv); (try simp only [Vector.length_toList, *]) <;> first | trivial | decide | omega)
    | (simp only [mlKemDecapsValidate.Post, mlKemDecapsValidSpec, length_range_usize] at *
       have h_ek : ∀ (a : Vector UInt8 1184) (n : Nat) (b : Vector UInt8 n) (xs : Slice UInt8),
           a.toList = b.toList → b.toList = xs.toList →
           xs.toList = List.take (2336 - 1152) (List.drop 1152 dk.toList) →
           a.toList = (dk.toList.drop 1152).take 1184 :=
         fun _ _ _ _ h1 h2 h3 => by rw [h1, h2, h3]
       have h_ek_eq := h_ek _ _ _ _ (by assumption) h_declassifySlice (by assumption)
       have h_hc_eq : ∀ (b : Vector UInt8 32) (xs : Slice UInt8) (a : Vector UInt8 1184),
           b.toList = Sha3.sha3_256Spec xs.toList → xs.toList = a.toList →
           a.toList = (dk.toList.drop 1152).take 1184 →
           b.toList = Sha3.sha3_256Spec ((dk.toList.drop 1152).take 1184) :=
         fun _ _ _ h1 h2 h3 => by rw [h1, h2, h3]
       have hhc := h_hc_eq _ _ _ h_sha3_256 (by assumption) h_ek_eq
       have h32 : ∀ (v1 v2 : Vector UInt8 32),
           List.take 32 v1.toList = List.take 32 v2.toList → v1.toList = v2.toList :=
         fun v1 v2 heq => by
           rw [← (List.take_of_length_le (by simp [Vector.length_toList]) : List.take 32 v1.toList = v1.toList),
             heq, List.take_of_length_le (by simp [Vector.length_toList])]
       have h32d : ∀ (v1 : Vector UInt8 32) (n : Nat),
           List.take 32 v1.toList = List.take 32 (List.drop n dk.toList) →
           v1.toList = (dk.toList.drop n).take 32 :=
         fun v1 n heq => by
           rw [← (List.take_of_length_le (by simp [Vector.length_toList]) : List.take 32 v1.toList = v1.toList), heq]
       have hhcs : _ = Sha3.sha3_256Spec ((dk.toList.drop 1152).take 1184) :=
         (h32 _ _ hinv.1).trans hhc
       have hhst := h32d _ 2336 hinv.2.1
       have hzs := h32d _ 2368 hinv.2.2
       refine ⟨?_, h_ek_eq, hhst, hzs⟩
       first
       | (have hr0 : r.toNat = 0 := by have h := beq_iff_eq.mp h_then; simp [h]
          rw [hr0] at h_ctEq32
          have hne : Sha3.sha3_256Spec ((dk.toList.drop 1152).take 1184) ≠ (dk.toList.drop 2336).take 32 := by
            intro heq; rw [← hhcs, ← hhst] at heq; simp [heq] at h_ctEq32
          simp [hne])
       | (have hbf : checkEkModulusSpec ((dk.toList.drop 1152).take 1184) = false := by
            rw [← h_ek_eq, ← h_checkEkModulus]; simpa using h_then
          simp [hbf])
       | (have heq_h : Sha3.sha3_256Spec ((dk.toList.drop 1152).take 1184) = (dk.toList.drop 2336).take 32 := by
            have hrn0 : ∃ r0 : UInt8, r0.toNat = (if hCalcSec'.toList = hStored'.toList then 1 else 0) ∧ ¬(r0 == 0) = true :=
              ⟨_, h_ctEq32, h_else⟩
            rcases hrn0 with ⟨r0, hr1, hr2⟩
            have hr_ne : r0.toNat ≠ 0 := by
              intro h0
              have h0' : r0 = 0 := by rw [← UInt8.ofNat_toNat (x := r0), h0]; rfl
              simp [h0'] at hr2
            by_cases he : hCalcSec'.toList = hStored'.toList
            · rw [← hhcs, ← hhst, he]
            · simp [he] at hr1; exact absurd hr1 hr_ne
          have hck_t : checkEkModulusSpec ((dk.toList.drop 1152).take 1184) = true := by
            rw [← h_ek_eq, ← h_checkEkModulus]; simpa using h_else_2
          simp [heq_h, hck_t]))
  all_goals
    first
    | trivial
    | decide
    | (exfalso; decide)
    | (exfalso; omega)
    | omega
    | ((try clear hinv); (try simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.min_def, *]) <;>
         first | trivial | decide | (exfalso; decide) | (exfalso; omega) | omega)

set_option mp.autoProve false in
-- Core Fujisaki-Okamoto re-encapsulation and branchless implicit rejection for `ML-KEM.Decaps_internal`.
private mp def mlKemDecapsCore (dkPke : &Arr (Secret UInt8) 1152) (ekPub : &Arr UInt8 1184)
    (hStored zSec : &Arr (Secret UInt8) 32) (ct : &Arr UInt8 1088)
    (kOut : &mut Arr (Secret UInt8) 32)
    ensures kOut'.toList =
      (let mPrime := kPkeDecryptSpec dkPke.toList ct.toList
       let kr := Sha3.sha3_512Spec (mPrime ++ hStored.toList)
       let ctPrime := kPkeEncryptSpec ekPub.toList mPrime ((kr.drop 32).take 32)
       let kBar := Sha3.shake256Spec (zSec.toList ++ ct.toList) 32
       if ctPrime == ct.toList then kr.take 32 else kBar) : Unit := do
  let mut mPrime : Arr (Secret UInt8) 32 := .replicate _ 0
  kpkeDecrypt (&dkPke) (&ct) (&mut mPrime)
  let mut kr : Arr (Secret UInt8) 64 := .replicate _ 0
  sha3_512Two (&mPrime[0...<32]) (&hStored[0...<32]) (&mut kr)
  let mut rPrime : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      rPrime'.toList.take pref.length = (kr.toList.drop 32).take pref.length do
    rPrime[i] := kr[32 + i]
  let mut ctSec := zeroSec1088 ()
  kpkeEncrypt (&ekPub) (&mPrime) (&rPrime) (&mut ctSec)
  let mut ctPub := zeroSec1088 ()
  widenSlice (&mut ctPub[0...<1088]) (&ct[0...<1088])
  let mut kBar : Arr (Secret UInt8) 32 := .replicate _ 0
  shake256Two (&zSec[0...<32]) (&ctPub[0...<1088]) (&mut kBar[0...<32])
  let kBarFin := kBar
  let neq := ctNeqSlice (&ctSec[0...<1088]) (&ct[0...<1088])
  let mask : Secret UInt8 := 0 -% neq
  for i in 0...<32 invariant pref _ =>
      kOut'.toList.take pref.length =
        (if ctSec.toList == ct.toList then kr.toList.take 32 else kBarFin.toList).take pref.length do
    let kp := kr[i]
    kOut[i] := kp ^^^ ((kp ^^^ kBarFin[i]) &&& mask)

set_option maxRecDepth 16384 in
mp prove mlKemDecapsCore by
  mp_vcgen
  all_goals try have := Range.split_usize (n := 32) (by with_reducible assumption)
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by decide)] at *)
  all_goals try simp only [kpkeDecrypt.Pre, kpkeDecrypt.Post, sha3_512Two.Pre, sha3_512Two.Post,
    kpkeEncrypt.Pre, kpkeEncrypt.Post, widenSlice.Pre, widenSlice.Post,
    shake256Two.Pre, shake256Two.Post, ctNeqSlice.Pre, ctNeqSlice.Post,
    zeroSec1088.Pre, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax, List.length_nil] at *
  mp_case loop_entry.i => exact rfl
  mp_case loop_step.i =>
    first
    | ((try clear hinv); (try simp only [Vector.length_toList, *]); first | trivial | decide | omega)
    | (rcases Range.split_usize (n := 32) ‹_› with ⟨rfl, _⟩
       simp only [List.length_append, List.length_singleton]
       exact slice_copy_step _ _ _ (by omega) (by simp [Vector.length_toList]; omega) _
         (by simp [List.getElem_drop, Vector.getElem_toList]) hinv)
    | (rcases Range.split_usize (n := 32) ‹_› with ⟨rfl, _⟩
       simp only [List.length_append, List.length_singleton]
       refine slice_copy_step _ _ _ (by omega) ?_ _ ?_ hinv
       · split <;> simp [Vector.length_toList] <;> omega
       · have h_sel : ∀ (f : UInt8) (xs1 xs2 : Slice UInt8) (a : Vector UInt8 1088) (kp kb : UInt8),
             f.toNat = (if xs1.toList = xs2.toList then 0 else 1) →
             xs1.toList = a.toList → xs2.toList = ct.toList →
             (kp ^^^ ((kp ^^^ kb) &&& (0 -% f))) =
               if (a.toList == ct.toList) = true then kp else kb := by
           intro f xs1 xs2 a kp kb hf h1 h2
           rw [h1, h2] at hf
           have h01 : f = 0 ∨ f = 1 := by
             by_cases hct : a.toList = ct.toList
             · left; rw [← UInt8.ofNat_toNat (x := f)]; simp [hf, hct]
             · right; rw [← UInt8.ofNat_toNat (x := f)]; simp [hf, hct]
           rw [xor_select_u8 kp kb f h01]
           by_cases hct : a.toList = ct.toList
           · have hf0 : f = 0 := by rw [← UInt8.ofNat_toNat (x := f)]; simp [hf, hct]
             simp [hct, hf0]
           · have hf1 : f = 1 := by rw [← UInt8.ofNat_toNat (x := f)]; simp [hf, hct]
             simp [hf1]
             intro heq; exact absurd (congrArg Vector.toList heq) hct
         rw [h_sel _ _ _ _ _ _ h_ctNeqSlice (by assumption) (by assumption)]
         split <;> simp [Vector.getElem_toList])
  mp_case loop_exit.i =>
    first
    | ((try clear hinv h_kpkeEncrypt h_kpkeDecrypt h_sha3_512Two h_widenSlice h_shake256Two);
       (try simp only [Vector.length_toList, *]); first | trivial | decide | omega)
    | (simp only [mlKemDecapsCore.Post, length_range_usize] at *
       have h_fin :
           ∀ (xm xh xz xct xct0 : Slice UInt8) (mpv : Vector UInt8 32) (krv : Vector UInt8 64)
             (rp : Vector UInt8 32) (cts a_ct : Vector UInt8 1088)
             (n1 n2 : Nat) (b_ct : Vector UInt8 n1) (bkb : Vector UInt8 n2) (kb : Vector UInt8 32),
           mpv.toList = kPkeDecryptSpec dkPke.toList ct.toList →
           xm.toList = mpv.toList → xh.toList = hStored.toList →
           krv.toList = Sha3.sha3_512Spec (xm.toList ++ xh.toList) →
           List.take 32 rp.toList = List.take 32 (List.drop 32 krv.toList) →
           cts.toList = kPkeEncryptSpec ekPub.toList mpv.toList rp.toList →
           xct0.toList = ct.toList → b_ct.toList = xct0.toList → a_ct.toList = b_ct.toList →
           xz.toList = zSec.toList → xct.toList = a_ct.toList →
           bkb.toList = Sha3.shake256Spec (xz.toList ++ xct.toList) n2 →
           kb.toList = bkb.toList →
           List.take 32 kOut'.toList =
             List.take 32 (if (cts.toList == ct.toList) = true then krv.toList.take 32 else kb.toList) →
           kOut'.toList =
             (let mPrime := kPkeDecryptSpec dkPke.toList ct.toList
              let kr := Sha3.sha3_512Spec (mPrime ++ hStored.toList)
              let ctPrime := kPkeEncryptSpec ekPub.toList mPrime ((kr.drop 32).take 32)
              let kBar := Sha3.shake256Spec (zSec.toList ++ ct.toList) 32
              if ctPrime == ct.toList then kr.take 32 else kBar) := by
         intro xm xh xz xct xct0 mpv krv rp cts a_ct n1 n2 b_ct bkb kb
           hmp hxm hxh hkr hrp hcts hxct0 hbct hact hxz hxct hbkb hkb hkout
         have h32 : ∀ (v : Vector UInt8 32), List.take 32 v.toList = v.toList :=
           fun v => List.take_of_length_le (by simp [Vector.length_toList])
         have hn2 : n2 = 32 := by
           have := congrArg List.length hkb
           simpa [Vector.length_toList] using this.symm
         have hkr' : krv.toList = Sha3.sha3_512Spec (kPkeDecryptSpec dkPke.toList ct.toList ++ hStored.toList) := by
           rw [hkr, hxm, hxh, hmp]
         have hrp' : rp.toList = (krv.toList.drop 32).take 32 := by rw [← h32 rp, hrp]
         have hcts' : cts.toList = kPkeEncryptSpec ekPub.toList (kPkeDecryptSpec dkPke.toList ct.toList) ((krv.toList.drop 32).take 32) := by
           rw [hcts, hmp, hrp']
         have hkb' : kb.toList = Sha3.shake256Spec (zSec.toList ++ ct.toList) 32 := by
           rw [hkb, hbkb, hxz, hxct, hact, hbct, hxct0, hn2]
         rw [← h32 kOut', hkout]
         have htake_rhs : List.take 32 (if (cts.toList == ct.toList) = true then krv.toList.take 32 else kb.toList) =
             if (cts.toList == ct.toList) = true then krv.toList.take 32 else kb.toList := by
           split <;> simp [List.take_of_length_le, Vector.length_toList]
         rw [htake_rhs, hcts', hkb', hkr']
       exact h_fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         h_kpkeDecrypt (by assumption) (by assumption) h_sha3_512Two (by assumption) h_kpkeEncrypt
         (by assumption) h_widenSlice (by assumption) (by assumption) (by assumption)
         h_shake256Two (by assumption) hinv)
  all_goals
    first
    | trivial
    | decide
    | (exfalso; decide)
    | (exfalso; omega)
    | omega
    | ((try clear hinv h_kpkeEncrypt h_kpkeDecrypt h_sha3_512Two h_widenSlice h_shake256Two);
       (try simp only [Vector.length_toList, *]) <;>
         first | trivial | decide | (exfalso; decide) | (exfalso; omega) | omega)

set_option mp.autoProve false in
-- FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal`) with `dk` hash validation and branchless implicit rejection.
public mp def mlKemDecapsInternal (dk : &Arr (Secret UInt8) 2400) (ct : &Arr UInt8 1088)
    (kOut : &mut Arr (Secret UInt8) 32)
    ensures (result = mlKemDecapsValidSpec dk.toList) ∧
      (if result then mlKemDecapsInternalSpec dk.toList ct.toList = some kOut'.toList
       else mlKemDecapsInternalSpec dk.toList ct.toList = none) : Bool := do
  let mut ekPub := zeroPub1184 ()
  let mut hStored : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut zSec : Arr (Secret UInt8) 32 := .replicate _ 0
  if !mlKemDecapsValidate (&dk) (&mut ekPub) (&mut hStored) (&mut zSec) then
    return false
  let mut dkPke := zeroSec1152 ()
  copySlice (&mut dkPke[0...<1152]) (&dk[0...<1152])
  mlKemDecapsCore (&dkPke) (&ekPub) (&hStored) (&zSec) (&ct) (&mut kOut)
  return true

mp prove mlKemDecapsInternal by
  mp_vcgen
  all_goals repeat (first | rw [if_pos (by decide)] at * | rw [if_neg (by decide)] at *)
  all_goals try simp only [zeroPub1184.Pre, zeroSec1152.Pre, mlKemDecapsValidate.Pre,
    mlKemDecapsValidate.Post, copySlice.Pre, copySlice.Post, mlKemDecapsCore.Pre,
    mlKemDecapsCore.Post, mlKemDecapsInternal.Post, mlKemDecapsInternalSpec,
    Slice.len, Slice.toList_ofVector, Vector.length_toList, sizeMax] at *
  mp_case post.then =>
    have hf : mlKemDecapsValidSpec dk.toList = false := by
      simpa [h_mlKemDecapsValidate.1] using h_then
    rw [hf]; exact ⟨rfl, rfl⟩
  mp_case post.else =>
    first
    | decide
    | ((try simp only [Vector.length_toList, *]) <;> first | trivial | decide | omega)
    | (have ht : mlKemDecapsValidSpec dk.toList = true := by
         simpa [h_mlKemDecapsValidate.1] using h_else
       rw [ht]; refine ⟨rfl, ?_⟩
       have hdk : ∀ (a : Vector UInt8 1152) (n : Nat) (b : Vector UInt8 n) (xs : Slice UInt8),
           a.toList = b.toList → b.toList = xs.toList →
           xs.toList = List.take (1152 - 0) (List.drop 0 dk.toList) →
           a.toList = dk.toList.take 1152 := fun _ _ _ _ h1 h2 h3 => by simp [h1, h2, h3]
       have hdk_eq := hdk _ _ _ _ (by assumption) h_copySlice (by assumption)
       simp only [ite_true]
       rw [h_mlKemDecapsCore, hdk_eq, h_mlKemDecapsValidate.2.1, h_mlKemDecapsValidate.2.2.1,
         h_mlKemDecapsValidate.2.2.2])
  all_goals
    first
    | trivial
    | decide
    | (exfalso; decide)
    | (exfalso; omega)
    | omega
    | ((try simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.min_def, *]) <;>
         first | trivial | decide | (exfalso; decide) | (exfalso; omega) | omega)

end Millipede.Lib.Crypto.MlKem

mp unit
