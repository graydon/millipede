module

public import Millipede.Examples.Poly1305
public import Millipede.Examples.AeadFacts

/-!
# The ChaCha20-Poly1305 AEAD

This module joins the ChaCha20 block function of `Millipede/Examples/CtA.lean` and the Poly1305 of
`Millipede/Examples/Poly1305.lean` into the AEAD construction of RFC 8439, section 2.8. `aeadSeal`
encrypts a secret plaintext into the front of a caller's buffer and appends the tag, and
`aeadOpen` checks a tag in constant time and decrypts into a caller's slice only when it holds,
so a failed check leaves the slice as it was.

Both encrypt a block of 64 bytes at a time: a block of the key stream is computed into 16 words,
and each word is combined with four bytes of the input, written at their index of the output. The
bytes after the last whole block are combined one at a time. `release` makes a byte of the
ciphertext public, and it is the only per-byte release of the construction.

The contracts state the functions of `Millipede/Examples/Rfc8439.lean`. `aeadSeal` writes
`Rfc8439.aeadSeal` of the bytes of the key and the nonce, the additional data and the plaintext.
`aeadOpen` gives `ok` with the plaintext of `Rfc8439.aeadOpen`, and gives `err` only for an input
too long, an output too short, a tag not of 16 bytes, or a tag that `Rfc8439.aeadOpen` rejects.
`Millipede/Examples/AeadProof.lean` proves that a sealed message opens to its plaintext.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Aead

open Millipede Millipede.Lib Millipede.Examples.Ct
open Millipede.Examples.Rfc8439 (serialize blockOf stateOf encryptWords keyStream XorAt)

/-- The longest message and the longest additional data, the payload of a TLS record. -/
public abbrev maxLen : Nat := 16384

/-- The bytes of a block of ChaCha20's key stream. -/
public abbrev chachaBlockLen : Nat := 64

/-- The most blocks of the key stream that `maxLen` bytes take. -/
public abbrev maxChachaBlocks : Nat := 256

/-- The bytes of a tag. -/
public abbrev tagLen : Nat := 16

-- The eight words of a key, each a secret little-endian field of four bytes.
set_option mp.autoProve false in
mp def keyWords (key : &Arr (Secret LE4) 8) (kw : &mut Arr (Secret UInt64) 8)
    ensures ∀ j (h : j < 8), kw'[j].toNat = decodeLE key[j].bytes.toList : Unit := do
  for i in 0...<8 invariant pref _ =>
      ∀ j (h : j < 8), j < pref.length → kw'[j].toNat = decodeLE key[j].bytes.toList do
    kw[i] := le32 key[i]

mp prove keyWords by
  mp_vcgen
  mp_case loop_entry => simp_all
  -- the word at `i` is new, and the words before it are as they were
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set]
        split
        · subst_vars; exact ‹le32.Post _ _›.1
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [keyWords.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals simp_all [le32.Pre]
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

-- The three words of a nonce, each a little-endian field of four bytes.
set_option mp.autoProve false in
mp def nonceWords (nonce : &Arr LE4 3) (nw : &mut Arr UInt64 3)
    ensures ∀ j (h : j < 3), nw'[j].toNat = decodeLE nonce[j].bytes.toList : Unit := do
  for i in 0...<3 invariant pref _ =>
      ∀ j (h : j < 3), j < pref.length → nw'[j].toNat = decodeLE nonce[j].bytes.toList do
    nw[i] := LE4.get nonce[i]

mp prove nonceWords by
  mp_vcgen
  mp_case loop_entry => simp_all
  -- the word at `i` is new, and the words before it are as they were
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set]
        split
        · subst_vars; exact ‹LE4.get.Post _ _›.1
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [nonceWords.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals simp_all [LE4.get.Pre]
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

-- The block of the key stream at the block counter `counter`.
set_option mp.autoProve false in
mp def keyBlock (kw : &Arr (Secret UInt64) 8) (counter : UInt64) (nw : &Arr UInt64 3)
    (ks : &mut Arr (Secret UInt64) 16)
    ensures Words (nats kw) → Words (nats nw) →
      nats ks' = blockOf (stateOf (nats kw) counter (nats nw)) : Unit := do
  let mut st : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  chachaState (&kw) counter (&nw) (&mut st)
  chachaBlock (&st) (&mut ks)

mp prove keyBlock by
  intro kw counter nw ks
  vcgen [keyBlock]
  all_goals simp_all [keyBlock.Post, chachaState.Post, chachaBlock.Post, chachaState.Pre,
    chachaBlock.Pre]
  -- the state of words is a list of words, so the block function's contract applies
  all_goals exact fun hk hn => by apply_assumption; exact Rfc8439.words_stateOf hk hn _

-- The byte `x` of a ciphertext, released, since encryption is what makes it public.
mp def inline release (x : Secret UInt8) ensures result = x : UInt8 := declassify x

-- The 64 bytes of `src` from `base`, each added to the byte of the key-stream block `ks` at its
-- offset in the block and released into the same index of `ct`, four bytes for each word of `ks`.
set_option mp.autoProve false in
mp def cipherBlock (ct : &mut [UInt8]) (src : &[Secret UInt8]) (ks : &Arr (Secret UInt64) 16)
    (base : usize) requires base + 64 ≤ src.len ∧ src.len = ct.len
    ensures XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (serialize (nats ks)) base (base + 64) : Unit := do
  -- the words before `j` are added
  for j in 0...<16 invariant pref _ => XorAt (ct.toList.map UInt8.toNat)
      (ct'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat) (serialize (nats ks)) base
      (base + 4 * pref.length) do
    let k := ks[j]
    let i := base + 4 * j
    ct[i] := release (src[i] ^^^ (k &&& 255).toUInt8)
    ct[i + 1] := release (src[i + 1] ^^^ ((k >>> 8) &&& 255).toUInt8)
    ct[i + 2] := release (src[i + 2] ^^^ ((k >>> 16) &&& 255).toUInt8)
    ct[i + 3] := release (src[i + 3] ^^^ ((k >>> 24) &&& 255).toUInt8)

mp prove cipherBlock by
  mp_vcgen
  mp_case loop_entry =>
    simpa [Slice.toVector] using Rfc8439.xorAt_nil (ct.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (serialize (nats ks)) base
  -- the four bytes of word `j`
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [release.Post] at h_release h_release_2 h_release_3 h_release_4
    simp only [Vector.toList_set, List.map_set, Nat.zero_add, List.length_append,
      List.length_singleton]
    refine Rfc8439.xorAt_word hinv (by simp; omega) ?_ ?_ ?_ ?_
    all_goals first | rw [h_release] | rw [h_release_2] | rw [h_release_3] | rw [h_release_4]
    all_goals first | rw [Rfc8439.toNat_xor_shift _ _ _ (by decide)] | rw [Rfc8439.toNat_xor_low]
    all_goals simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, *]
  mp_case loop_exit => simpa [cipherBlock.Post, length_range_usize] using hinv
  all_goals (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals simp only [cipherBlock.Pre, Slice.len] at h_pre
  -- the bounds, most of them a fact of arithmetic that the last hypothesis denies
  all_goals first
    | omega
    | (exfalso; rename_i h; simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
        sizeMax] at h <;> omega)
    | (have := ct.bounded; simp_all [release.Pre, and_255_lt] <;> omega)

-- The bytes of `src` from `base` to its end, fewer than 64, each added to the byte of the
-- key-stream block `ks` at its offset in the block and released into the same index of `ct`.
set_option mp.autoProve false in
mp def cipherTail (ct : &mut [UInt8]) (src : &[Secret UInt8]) (ks : &Arr (Secret UInt64) 16)
    (base : usize) requires base ≤ src.len ∧ src.len < base + 64 ∧ src.len = ct.len
    ensures XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (serialize (nats ks)) base src.len : Unit := do
  -- the bytes before `k` are added
  for k in 0...<min (src.len - base) chachaBlockLen invariant pref _ =>
      XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base (base + min pref.length (src.len - base)) do
    let i := base + k
    ct[i] := release (src[i] ^^^ ((ks[k / 4] >>> ((k % 4).toUInt64 * 8)) &&& 255).toUInt8)

mp prove cipherTail by
  mp_vcgen
  mp_case loop_entry =>
    simpa [Slice.toVector] using Rfc8439.xorAt_nil (ct.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (serialize (nats ks)) base
  -- the byte `k` until the end of `src`
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, List.length_append, List.length_singleton,
      Vector.toList_set, List.map_set, Nat.zero_add, cipherTail.Pre, Slice.len] at *
    first
      | rwa [show min 64 (src.toList.length - base) = min pref.length (src.toList.length - base)
          by omega]
      | rw [show min (pref.length + 1) (src.toList.length - base) = pref.length + 1 by omega]
        rw [show min pref.length (src.toList.length - base) = pref.length by omega] at hinv
        have e : (UInt64.ofNat (pref.length % 4) * 8).toNat = pref.length % 4 * 8 := by
          simp [UInt64.toNat_mul]; omega
        refine Rfc8439.xorAt_byte hinv (by simp; omega) ?_
        rw [h_release, Rfc8439.toNat_xor_shift _ _ _ (by omega), e]
        simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, *]
  mp_case loop_exit =>
    simp only [cipherTail.Pre, cipherTail.Post, Slice.len, length_range_usize] at *
    rwa [show base + min 64 (src.toList.length - base) = src.toList.length by omega] at hinv
  all_goals (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals simp only [cipherTail.Pre, Slice.len] at h_pre
  -- the bounds, most of them a fact of arithmetic that the last hypothesis denies
  all_goals first
    | omega
    | (exfalso; rename_i h; simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
        Scalar.bound_u64, sizeMax] at h <;> omega)
    | (have := ct.bounded; simp_all [release.Pre, and_255_lt] <;> omega)

-- The ciphertext of `src` from block counter one, released into `ct`, a block of the key stream
-- at a time.
set_option mp.autoProve false in
mp def encryptInto (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (src : &[Secret UInt8])
    (ct : &mut [UInt8]) requires src.len ≤ maxLen ∧ src.len = ct.len
    ensures Words (nats kw) → Words (nats nw) →
      ct'.toList.map UInt8.toNat = encryptWords (nats kw) 1 (nats nw) (src.toList.map UInt8.toNat) :
    Unit := do
  let mut ks : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let blocks := src.len / chachaBlockLen
  -- the blocks before `b` are added
  for b in 0...<min blocks maxChachaBlocks invariant pref _ => Words (nats kw) → Words (nats nw) →
      XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (keyStream (nats kw) 1 (nats nw) (min pref.length blocks)) 0
        (64 * min pref.length blocks) do
    keyBlock (&kw) (b + 1).toUInt64 (&nw) (&mut ks)
    cipherBlock ct src (&ks) (chachaBlockLen * b)
  if chachaBlockLen * blocks < src.len then
    keyBlock (&kw) (blocks + 1).toUInt64 (&nw) (&mut ks)
    cipherTail ct src (&ks) (chachaBlockLen * blocks)

mp prove encryptInto by
  mp_vcgen
  mp_case loop_entry =>
    simpa [Slice.toVector, keyStream] using Rfc8439.xorAt_nil (ct.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) [] 0
  -- the block `b` of the key stream, added to its bytes
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, List.length_append, List.length_singleton,
      encryptInto.Pre, Slice.len, maxLen, sizeMax, Nat.add_zero, Nat.zero_add, Nat.sub_zero,
      and_self,
      ite_true, Slice.toList_toVector, Slice.toList_ofVector, cipherBlock.Post, keyBlock.Post] at *
    first
      | rwa [show min 256 (src.toList.length / 64) = min pref.length (src.toList.length / 64)
          by omega]
      | rename_i hx hs ha
        intro hk hn
        simp only [hx, hs] at h_cipherBlock
        have hi := hinv hk hn
        rw [show min pref.length (src.toList.length / 64) = pref.length by omega] at hi
        have hl := Rfc8439.length_keyStream (nats kw) 1 (nats nw) pref.length (by simp [nats])
          (by simp [nats])
        have := Rfc8439.xorAt_trans hi (by omega) (by omega) (by omega) h_cipherBlock
        rw [show (UInt64.ofNat (pref.length + 1)).toNat = 1 + pref.length by simp; omega]
          at h_keyBlock
        rw [h_keyBlock hk hn, ← Rfc8439.keyStream_succ] at this
        rwa [ha, show min (pref.length + 1) (src.toList.length / 64) = pref.length + 1
          by omega, show 64 * (pref.length + 1) = 64 * pref.length + 64 by omega]
      | skip
  -- the last block of the key stream, when it is not full, then the whole of `src`
  mp_case loop_exit =>
    simp only [decide_eq_true_eq, length_range_usize, encryptInto.Pre, encryptInto.Post,
      Slice.len, maxLen, sizeMax, Nat.add_zero, Nat.zero_add, Nat.sub_zero, and_self, ite_true,
      Slice.toList_toVector, Slice.toList_ofVector, cipherTail.Post, keyBlock.Post] at *
    first
      | rename_i hx hs ha
        intro hk hn
        simp only [hx, hs] at h_cipherTail
        have hi := hinv hk hn
        rw [show min 256 (src.toList.length / 64) = src.toList.length / 64 by omega] at hi
        have hl := Rfc8439.length_keyStream (nats kw) 1 (nats nw) (src.toList.length / 64)
          (by simp [nats]) (by simp [nats])
        have := Rfc8439.xorAt_trans hi (by omega) (by omega) (by omega) h_cipherTail
        rw [show (UInt64.ofNat (src.toList.length / 64 + 1)).toNat = 1 + src.toList.length / 64 by
          simp; omega] at h_keyBlock
        rw [h_keyBlock hk hn, ← Rfc8439.keyStream_succ] at this
        rw [ha]
        exact Rfc8439.xorAt_encryptWords (by simp [nats]) (by simp [nats]) this (by simp)
          (by simp only [List.length_map]; omega) (by omega)
      | intro hk hn
        have hi := hinv hk hn
        rw [show min 256 (src.toList.length / 64) = src.toList.length / 64 by omega,
          show 64 * (src.toList.length / 64) = src.toList.length by omega] at hi
        exact Rfc8439.xorAt_encryptWords (by simp [nats]) (by simp [nats]) hi (by simp)
          (by simp only [List.length_map]; omega) (by omega)
      | skip
  all_goals (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals (have := ct.bounded; have := src.bounded; simp_all [keyBlock.Pre, cipherBlock.Pre,
    cipherTail.Pre, encryptInto.Pre, Slice.len, sizeMax])
  all_goals omega

-- The 64 bytes of `src` from `base`, each added to the byte of the key-stream block `ks` at its
-- offset in the block and stored at the same index of `pt`, which stays secret.
set_option mp.autoProve false in
mp def plainBlock (pt : &mut [Secret UInt8]) (src : &[UInt8]) (ks : &Arr (Secret UInt64) 16)
    (base : usize) requires base + 64 ≤ src.len ∧ src.len = pt.len
    ensures XorAt (pt.toList.map UInt8.toNat) (pt'.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (serialize (nats ks)) base (base + 64) : Unit := do
  -- the words before `j` are added
  for j in 0...<16 invariant pref _ => XorAt (pt.toList.map UInt8.toNat)
      (pt'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat) (serialize (nats ks)) base
      (base + 4 * pref.length) do
    let k := ks[j]
    let i := base + 4 * j
    pt[i] := src[i] ^^^ (k &&& 255).toUInt8
    pt[i + 1] := src[i + 1] ^^^ ((k >>> 8) &&& 255).toUInt8
    pt[i + 2] := src[i + 2] ^^^ ((k >>> 16) &&& 255).toUInt8
    pt[i + 3] := src[i + 3] ^^^ ((k >>> 24) &&& 255).toUInt8

mp prove plainBlock by
  mp_vcgen
  mp_case loop_entry =>
    simpa [Slice.toVector] using Rfc8439.xorAt_nil (pt.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (serialize (nats ks)) base
  -- the four bytes of word `j`
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [Vector.toList_set, List.map_set, Nat.zero_add, List.length_append,
      List.length_singleton]
    refine Rfc8439.xorAt_word hinv (by simp; omega) ?_ ?_ ?_ ?_
    all_goals first | rw [Rfc8439.toNat_xor_shift _ _ _ (by decide)] | rw [Rfc8439.toNat_xor_low]
    all_goals simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, *]
  mp_case loop_exit => simpa [plainBlock.Post, length_range_usize] using hinv
  all_goals (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals simp only [plainBlock.Pre, Slice.len] at h_pre
  -- the bounds, most of them a fact of arithmetic that the last hypothesis denies
  all_goals first
    | omega
    | (exfalso; rename_i h; simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
        sizeMax] at h <;> omega)
    | (have := pt.bounded; simp_all [and_255_lt] <;> omega)

-- The bytes of `src` from `base` to its end, fewer than 64, each added to the byte of the
-- key-stream block `ks` at its offset in the block and stored at the same index of `pt`.
set_option mp.autoProve false in
mp def plainTail (pt : &mut [Secret UInt8]) (src : &[UInt8]) (ks : &Arr (Secret UInt64) 16)
    (base : usize) requires base ≤ src.len ∧ src.len < base + 64 ∧ src.len = pt.len
    ensures XorAt (pt.toList.map UInt8.toNat) (pt'.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (serialize (nats ks)) base src.len : Unit := do
  -- the bytes before `k` are added
  for k in 0...<min (src.len - base) chachaBlockLen invariant pref _ =>
      XorAt (pt.toList.map UInt8.toNat) (pt'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base (base + min pref.length (src.len - base)) do
    let i := base + k
    pt[i] := src[i] ^^^ ((ks[k / 4] >>> ((k % 4).toUInt64 * 8)) &&& 255).toUInt8

mp prove plainTail by
  mp_vcgen
  mp_case loop_entry =>
    simpa [Slice.toVector] using Rfc8439.xorAt_nil (pt.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (serialize (nats ks)) base
  -- the byte `k` until the end of `src`
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, List.length_append, List.length_singleton,
      Vector.toList_set, List.map_set, Nat.zero_add, plainTail.Pre, Slice.len] at *
    first
      | rwa [show min 64 (src.toList.length - base) = min pref.length (src.toList.length - base)
          by omega]
      | rw [show min (pref.length + 1) (src.toList.length - base) = pref.length + 1 by omega]
        rw [show min pref.length (src.toList.length - base) = pref.length by omega] at hinv
        have e : (UInt64.ofNat (pref.length % 4) * 8).toNat = pref.length % 4 * 8 := by
          simp [UInt64.toNat_mul]; omega
        refine Rfc8439.xorAt_byte hinv (by simp; omega) ?_
        rw [Rfc8439.toNat_xor_shift _ _ _ (by omega), e]
        simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, *]
  mp_case loop_exit =>
    simp only [plainTail.Pre, plainTail.Post, Slice.len, length_range_usize] at *
    rwa [show base + min 64 (src.toList.length - base) = src.toList.length by omega] at hinv
  all_goals (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals simp only [plainTail.Pre, Slice.len] at h_pre
  -- the bounds, most of them a fact of arithmetic that the last hypothesis denies
  all_goals first
    | omega
    | (exfalso; rename_i h; simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
        Scalar.bound_u64, sizeMax] at h <;> omega)
    | (have := pt.bounded; simp_all [and_255_lt] <;> omega)

-- The plaintext of `src` from block counter one into `pt`, a block of the key stream at a time.
set_option mp.autoProve false in
mp def decryptInto (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (src : &[UInt8])
    (pt : &mut [Secret UInt8]) requires src.len ≤ maxLen ∧ src.len = pt.len
    ensures Words (nats kw) → Words (nats nw) →
      pt'.toList.map UInt8.toNat = encryptWords (nats kw) 1 (nats nw) (src.toList.map UInt8.toNat) :
    Unit := do
  let mut ks : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let blocks := src.len / chachaBlockLen
  -- the blocks before `b` are added
  for b in 0...<min blocks maxChachaBlocks invariant pref _ => Words (nats kw) → Words (nats nw) →
      XorAt (pt.toList.map UInt8.toNat) (pt'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (keyStream (nats kw) 1 (nats nw) (min pref.length blocks)) 0
        (64 * min pref.length blocks) do
    keyBlock (&kw) (b + 1).toUInt64 (&nw) (&mut ks)
    plainBlock pt src (&ks) (chachaBlockLen * b)
  if chachaBlockLen * blocks < src.len then
    keyBlock (&kw) (blocks + 1).toUInt64 (&nw) (&mut ks)
    plainTail pt src (&ks) (chachaBlockLen * blocks)

mp prove decryptInto by
  mp_vcgen
  mp_case loop_entry =>
    simpa [Slice.toVector, keyStream] using Rfc8439.xorAt_nil (pt.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) [] 0
  -- the block `b` of the key stream, added to its bytes
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, List.length_append, List.length_singleton,
      decryptInto.Pre, Slice.len, maxLen, sizeMax, Nat.add_zero, Nat.zero_add, Nat.sub_zero,
      and_self,
      ite_true, Slice.toList_toVector, Slice.toList_ofVector, plainBlock.Post, keyBlock.Post] at *
    first
      | rwa [show min 256 (src.toList.length / 64) = min pref.length (src.toList.length / 64)
          by omega]
      | rename_i hx hs ha
        intro hk hn
        simp only [hx, hs] at h_plainBlock
        have hi := hinv hk hn
        rw [show min pref.length (src.toList.length / 64) = pref.length by omega] at hi
        have hl := Rfc8439.length_keyStream (nats kw) 1 (nats nw) pref.length (by simp [nats])
          (by simp [nats])
        have := Rfc8439.xorAt_trans hi (by omega) (by omega) (by omega) h_plainBlock
        rw [show (UInt64.ofNat (pref.length + 1)).toNat = 1 + pref.length by simp; omega]
          at h_keyBlock
        rw [h_keyBlock hk hn, ← Rfc8439.keyStream_succ] at this
        rwa [ha, show min (pref.length + 1) (src.toList.length / 64) = pref.length + 1
          by omega, show 64 * (pref.length + 1) = 64 * pref.length + 64 by omega]
      | skip
  -- the last block of the key stream, when it is not full, then the whole of `src`
  mp_case loop_exit =>
    simp only [decide_eq_true_eq, length_range_usize, decryptInto.Pre, decryptInto.Post,
      Slice.len, maxLen, sizeMax, Nat.add_zero, Nat.zero_add, Nat.sub_zero, and_self, ite_true,
      Slice.toList_toVector, Slice.toList_ofVector, plainTail.Post, keyBlock.Post] at *
    first
      | rename_i hx hs ha
        intro hk hn
        simp only [hx, hs] at h_plainTail
        have hi := hinv hk hn
        rw [show min 256 (src.toList.length / 64) = src.toList.length / 64 by omega] at hi
        have hl := Rfc8439.length_keyStream (nats kw) 1 (nats nw) (src.toList.length / 64)
          (by simp [nats]) (by simp [nats])
        have := Rfc8439.xorAt_trans hi (by omega) (by omega) (by omega) h_plainTail
        rw [show (UInt64.ofNat (src.toList.length / 64 + 1)).toNat = 1 + src.toList.length / 64 by
          simp; omega] at h_keyBlock
        rw [h_keyBlock hk hn, ← Rfc8439.keyStream_succ] at this
        rw [ha]
        exact Rfc8439.xorAt_encryptWords (by simp [nats]) (by simp [nats]) this (by simp)
          (by simp only [List.length_map]; omega) (by omega)
      | intro hk hn
        have hi := hinv hk hn
        rw [show min 256 (src.toList.length / 64) = src.toList.length / 64 by omega,
          show 64 * (src.toList.length / 64) = src.toList.length by omega] at hi
        exact Rfc8439.xorAt_encryptWords (by simp [nats]) (by simp [nats]) hi (by simp)
          (by simp only [List.length_map]; omega) (by omega)
      | skip
  all_goals (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
  all_goals (have := pt.bounded; have := src.bounded; simp_all [keyBlock.Pre, plainBlock.Pre,
    plainTail.Pre, decryptInto.Pre, Slice.len, sizeMax])
  all_goals omega

-- The tag of the ciphertext `ct` with the additional data `aad`, as four words of 32 bits: the
-- Poly1305 of both, each padded to 16 bytes, and of their lengths as little-endian fields of eight
-- bytes, under the one-time key of block counter zero.
set_option mp.autoProve false in
mp def macTag (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (aad ct : &[UInt8])
    (tag : &mut Arr (Secret UInt64) 4) requires aad.len ≤ maxLen ∧ ct.len ≤ maxLen
    ensures Words (nats kw) → Words (nats nw) → Words (nats tag') ∧
      serialize (nats tag') = Rfc8439.mac ((serialize (blockOf (stateOf (nats kw) 0 (nats nw)))).take 32)
        (Rfc8439.macData (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)) : Unit := do
  let mut otk : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  keyBlock (&kw) 0 (&nw) (&mut otk)
  let mut st : Poly := ⟨#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0], #v[0, 0, 0, 0]⟩
  polyInit (&otk) (&mut st)
  polyPadded (&mut st) aad
  polyPadded (&mut st) ct
  let a := LE8.of aad.len.toUInt64
  let c := LE8.of ct.len.toUInt64
  let lens : Arr UInt8 16 := #v[a.bytes[0], a.bytes[1], a.bytes[2], a.bytes[3], a.bytes[4],
    a.bytes[5], a.bytes[6], a.bytes[7], c.bytes[0], c.bytes[1], c.bytes[2], c.bytes[3],
    c.bytes[4], c.bytes[5], c.bytes[6], c.bytes[7]]
  polyPadded (&mut st) (&lens)
  polyFinish (&st) (&mut tag)

mp prove macTag by
  mp_vcgen
  mp_case post =>
    first
      | (constructor <;> simp_all [sizeMax, macTag.Pre, maxLen, Slice.len]) <;> omega
      | rename_i otk _ st1 xa ea _ st2 xc ec _ st3 _ ra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ el _
          st4 _ tg
        simp only [macTag.Post, keyBlock.Post, polyInit.Post, polyPadded.Post, polyFinish.Post,
          LE8.of.Post, Slice.toList_toVector, and_self, ite_true] at *
        intro hk hn
        have hB := h_keyBlock hk hn
        have hBw : Words (nats otk) := hB ▸ Rfc8439.words_blockOf _
        obtain ⟨hR, hA, h0, hr, hpad⟩ := h_polyInit hBw
        obtain ⟨hA1, hr1, hp1', hm1⟩ := h_polyPadded hA hR
        obtain ⟨hA2, hr2, hp2', hm2⟩ := h_polyPadded_2 hA1 (hr1 ▸ hR)
        obtain ⟨hA3, -, hp3', hm3⟩ := h_polyPadded_3 hA2 (hr2 ▸ hr1 ▸ hR)
        have hpw : Words (nats st4.pad) := by
          rw [hp3', hp2', hp1', hpad]
          exact fun x hx => hBw x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        obtain ⟨htw, htv⟩ := h_polyFinish hA3 hpw
        -- the block of the lengths is their little-endian bytes
        obtain ⟨hla, hlc⟩ := h_pre
        simp only [Slice.len, maxLen] at hla hlc
        have hl : x.toList.map UInt8.toNat = (ra.bytes.toList ++ r.bytes.toList).map UInt8.toNat := by
          rw [el, toList_eight ra.bytes, toList_eight r.bytes]; rfl
        rw [h_of, h_of_2, List.map_append, Rfc8439.map_encodeLE, Rfc8439.map_encodeLE,
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hl
        have hxl : x.len = 16 := by
          have := congrArg List.length hl; simp only [List.length_map, List.length_append,
            Rfc8439.length_leBytes] at this; exact this
        -- the accumulator through the three messages
        simp only [Slice.len, ea, ec] at hm1 hm2
        rw [hxl, hl] at hm3
        rw [h0, Nat.zero_mod] at hm1
        rw [hr1, hm1] at hm2
        rw [hr2, hr1, hm2] at hm3
        have hB' : nats otk = blockOf (stateOf (nats kw) 0 (nats nw)) := by simpa using hB
        refine ⟨htw, ?_⟩
        rw [Rfc8439.serialize_eq_leBytes _ htw, htv, ← hB', Rfc8439.mac_words _ hBw,
          Rfc8439.macBlocks_macData, ← hr, show 4 * (nats tg).length = 16 by simp [nats],
          show (2 : Nat) ^ 128 = 256 ^ 16 from rfl, Rfc8439.leBytes_mod, hp3', hp2', hp1', hpad, hm3]
        simp [Rfc8439.pad16]
  all_goals simp_all [keyBlock.Pre, polyInit.Pre, polyPadded.Pre, polyFinish.Pre, LE8.of.Pre,
    macTag.Pre, Slice.len, maxLen, sizeMax]
  all_goals omega

-- The low 32 bits of `x` as four little-endian bytes into `w`.
set_option mp.autoProve false in
mp def putWord (w : &mut Writer UInt8) (x : UInt64) requires w.pos + 4 ≤ w.end
    ensures w'.pos = w.pos + 4 ∧ w'.written = w.written ++ Rfc8439.leBytes 4 x : Unit := do
  let f := LE4.of (x &&& lowWordMask)
  w.put f.bytes[0]
  w.put f.bytes[1]
  w.put f.bytes[2]
  w.put f.bytes[3]

mp prove putWord by
  mp_vcgen
  mp_case post =>
    first
      | grind [putWord.Pre]
      | simp only [putWord.Post]
        simp_all only [Window.start_lo, Window.start_hi, Nat.zero_add, LE4.of.Post]
        -- the four bytes of the field are the low four bytes of `x`
        have hb := congrArg (List.map UInt8.toNat) ‹Vector.toList r.bytes = _›
        rw [toList_four, Rfc8439.map_encodeLE, UInt64.toNat_and,
          show UInt64.toNat 4294967295 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, Rfc8439.leBytes_mod] at hb
        refine ⟨⟨trivial, ?_⟩, trivial⟩
        rw [written_put, written_put, written_put, written_put, Slice.toList_toVector, ← hb]
        simp
  all_goals simp_all [putWord.Pre, LE4.of.Pre]
  all_goals first | exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide) | grind

-- The 16 bytes of a tag, released, each word a little-endian field of four bytes.
set_option mp.autoProve false in
mp def putTag (w : &mut Writer UInt8) (tag : &Arr (Secret UInt64) 4) requires w.pos + 16 ≤ w.end
    ensures w'.pos = w.pos + 16 ∧ w'.written = w.written ++ serialize (nats tag) :
    Unit := do
  putWord (&mut w) (declassify tag[0])
  putWord (&mut w) (declassify tag[1])
  putWord (&mut w) (declassify tag[2])
  putWord (&mut w) (declassify tag[3])

mp prove putTag by
  mp_vcgen
  mp_case post =>
    first
      | show putTag.Post _ _ _ _ _ _
        simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add, and_self, ite_true,
          Slice.toList_ofVector, Slice.toList_toVector, Window.start_lo, Window.start_hi,
          putWord.Post, putTag.Post] at *
        -- each write follows the last, and the four words' bytes follow each other
        rw [Rfc8439.serialize_four]
        simp only [Window.pos] at *
        rename_i s0 v0 e0 _ d0 b0 u0 f0 c0 _ _ s1 v1 e1 _ d1 b1 u1 f1 c1 _ _ s2 v2 e2 _ d2 b2 u2 f2
          c2 _ _ v3 e3 _ d3 b3 f3 g0 k0 g1 k1 g2 k2 g3 k3
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [k3, f3.1, h_putWord_4.1.2, e3.1, g3, f2.1, k2, h_putWord_3.1.2, e2.1, g2, f1.1, k1,
          h_putWord_2.1.2, e1.1, g1, f0.1, k0, h_putWord.1.2, e0.1, g0]
        simp only [List.append_assoc]
      | grind [putTag.Pre, putWord.Pre]
  all_goals grind [putTag.Pre, putWord.Pre, putWord.Post]

-- The 16 bytes of a tag, released, into `out`.
set_option mp.autoProve false in
mp def storeTag (out : &mut [UInt8]) (tag : &Arr (Secret UInt64) 4) requires out.len = 16
    ensures out'.toList.map UInt8.toNat = serialize (nats tag) : Unit := do
  let mut w := out.writer
  putTag (&mut w) (&tag)

mp prove storeTag by
  mp_vcgen
  all_goals (have := out.bounded; simp_all [storeTag.Post, putTag.Post, storeTag.Pre, putTag.Pre,
    written, Slice.len])
  -- `putTag` has written all 16 bytes of `out`
  obtain ⟨⟨hp, ht⟩, -⟩ := h_putTag
  simp only [Window.pos] at hp
  rw [← ht, hp, List.take_of_length_le]
  simp_all

-- Seal `pt` with the additional data `aad` under `key` and `nonce`: write the ciphertext and its
-- tag into `out` and give their length, or `err` when `out` has no room or an input is too long.
set_option mp.autoProve false in
mp def aeadSeal (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (aad : &[UInt8])
    (pt : &[Secret UInt8]) (out : &mut [UInt8])
    ensures ∀ n, result = ok n → n = pt.len + 16 ∧ (out'.toList.map UInt8.toNat).take n =
      Rfc8439.aeadSeal (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
        (aad.toList.map UInt8.toNat) (pt.toList.map UInt8.toNat) : Result Unit usize := do
  let n := pt.len
  if maxLen < aad.len || maxLen < n then return err ()
  if out.len < tagLen then return err ()
  if out.len - tagLen < n then return err ()
  let mut kw : Arr (Secret UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  keyWords (&key) (&mut kw)
  let mut nw : Arr UInt64 3 := #v[0, 0, 0]
  nonceWords (&nonce) (&mut nw)
  encryptInto (&kw) (&nw) pt (&mut out[0...<n])
  let mut tag : Arr (Secret UInt64) 4 := #v[0, 0, 0, 0]
  macTag (&kw) (&nw) aad (&out[0...<n]) (&mut tag)
  storeTag (&mut out[n...<n + tagLen]) (&tag)
  return ok (n + tagLen)

mp prove aeadSeal by
  mp_vcgen
  mp_case post =>
    first
      | (exfalso; contradiction)
      | (simp [aeadSeal.Post]; done)
      | (fail_if_success show aeadSeal.Post _ _ _ _ _ _ _); grind [aeadSeal.Pre]
      | show aeadSeal.Post _ _ _ _ _ _ _
        rename_i _ _ kw _ nw _ sp hsp so hso _ ctv o1 hw1 _ sa hsa sc hsc _ tg _ _ hst _ tb hw2 _
        simp only [aeadSeal.Post, keyWords.Post, nonceWords.Post, encryptInto.Post, macTag.Post,
          storeTag.Post, Slice.len, Nat.add_zero, Nat.sub_zero, Nat.zero_add, and_self, ite_true,
          Slice.toList_ofVector, Slice.toList_toVector, decide_eq_true_eq, Nat.not_lt,
          Nat.add_sub_cancel_left, true_and] at *
        obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key kw h_keyWords
        obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce nw h_nonceWords
        -- the ciphertext is written into the first `pt.len` bytes of `out`
        have hso' := Rfc8439.span_read (fun _ => ⟨by omega, by omega⟩) hso
        have hct : ctv.toList.map UInt8.toNat =
            encryptWords (nats kw) 1 (nats nw) (pt.toList.map UInt8.toNat) := by
          rw [← hsp]; exact h_encryptInto hWK hWN
        have hlc : ctv.toList.length = pt.toList.length := by
          rw [Vector.length_toList, hso']; simp; omega
        have hw1' := Rfc8439.span_write (fun _ => ⟨by omega, by omega⟩) hw1
        have ho1 : o1.toList.take pt.toList.length = ctv.toList := by
          rw [hw1', List.take_zero, List.nil_append, List.take_left' hlc]
        have hsc' := Rfc8439.span_read
          (fun _ => ⟨by omega, by simp only [Vector.length_toList]; omega⟩) hsc
        rw [List.drop_zero, ho1] at hsc'
        -- the tag follows it
        have hst' := Rfc8439.span_read
          (fun _ => ⟨by omega, by simp only [Vector.length_toList]; omega⟩) hst
        have hlt : tb.toList.length = 16 := by rw [Vector.length_toList, hst']; simp; omega
        have hw2' := Rfc8439.span_write
          (fun _ => ⟨by omega, by simp only [Vector.length_toList]; omega⟩) hw2
        intro n hn
        cases hn
        refine ⟨rfl, ?_⟩
        have hlen : (ctv.toList.map UInt8.toNat).length = pt.toList.length := by simp [hlc]
        rw [hw2', ho1, List.map_append, List.map_append, List.append_assoc, List.take_append, hlen,
          List.take_of_length_le (l := ctv.toList.map UInt8.toNat) (by rw [hlen]; omega),
          Nat.add_sub_cancel_left, List.take_left' (by simpa using hlt), hct, h_storeTag]
        exact (Rfc8439.aeadSeal_eq _ _ _ _ _ _ _ _ hK hN rfl
          (by rw [(h_macTag hWK hWN).2, hsa, hsc', hct])).symm
  all_goals first
    | (exfalso; contradiction)
    | (simp_all [keyWords.Pre, nonceWords.Pre]; done)
    | grind [encryptInto.Pre, macTag.Pre, storeTag.Pre]

-- All ones when the difference `diff` of two tags is zero, and zero otherwise, released, since
-- whether a tag holds is what opening shows.
mp def tagHolds (diff : Secret UInt64) ensures result = if diff = 0 then 2 ^ 64 - 1 else 0 :
    UInt64 := declassify (ctIsZero diff)

-- Open the ciphertext `ct` with the additional data `aad` and the 16 bytes of the tag `received`
-- under `key` and `nonce`: when the tag is the ciphertext's, write the plaintext into the first
-- `ct.len` elements of `out` and give its length, and otherwise give `err` and leave `out` as it
-- was. The tags are compared in constant time, and only whether they are equal is released.
set_option mp.autoProve false in
mp def atomic aeadOpen (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (aad : &[UInt8])
    (ct : &[UInt8]) (received : &[UInt8]) (out : &mut [Secret UInt8])
    ensures (∀ n, result = ok n → n = ct.len ∧
        Rfc8439.aeadOpen (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (received.toList.map UInt8.toNat) = some ((out'.toList.map UInt8.toNat).take n)) ∧
      (result = err () → maxLen < aad.len ∨ maxLen < ct.len ∨ out.len < ct.len ∨
        received.len ≠ 16 ∨
        Rfc8439.aeadOpen (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (received.toList.map UInt8.toNat) = none) :
    Result Unit usize := do
  if maxLen < aad.len || maxLen < ct.len then return err ()
  if out.len < ct.len || received.len != tagLen then return err ()
  let mut kw : Arr (Secret UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  keyWords (&key) (&mut kw)
  let mut nw : Arr UInt64 3 := #v[0, 0, 0]
  nonceWords (&nonce) (&mut nw)
  let mut tag : Arr (Secret UInt64) 4 := #v[0, 0, 0, 0]
  macTag (&kw) (&nw) aad ct (&mut tag)
  let mut diff := 0
  -- the difference is zero while each word of the tag is the word of the bytes received
  for k in 0...<4 invariant pref _ => (diff' = 0 ↔ ∀ j (h : j < 4), j < pref.length →
      tag[j].toNat = Rfc8439.padWord (received.toList.map UInt8.toNat) (j * 4)) do
    diff := diff ||| (tag[k] ^^^ wordAt received (k * 4))
  if tagHolds diff == 0 then return err ()
  decryptInto (&kw) (&nw) ct (&mut out[0...<ct.len])
  return ok ct.len

mp prove aeadOpen by
  mp_vcgen
  -- each word compared adds its difference
  mp_case loop_step =>
    first
      | (exfalso; contradiction)
      | (simp only [Nat.zero_add, Nat.le_refl, true_and]; exact Slice.bounded _)
      | rename_i hx
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [wordAt.Post, and_self, ite_true, Slice.toList_toVector] at hx h_wordAt
        rw [hx] at h_wordAt
        rw [Rfc8439.or_xor_eq_zero64, hinv]
        simp only [List.length_append, List.length_singleton]
        constructor
        · rintro ⟨hall, heq⟩ j hj hl
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
          · exact hall j hj hl
          · rw [heq]; exact h_wordAt
        · intro hall
          exact ⟨fun j hj hl => hall j hj (by omega),
            UInt64.toNat_inj.mp ((hall _ ‹_› (by omega)).trans h_wordAt.symm)⟩
  mp_case loop_entry => simp
  mp_case loop_exit =>
    first
      | (exfalso; contradiction)
      | (simp only [Nat.zero_add, Nat.le_refl, true_and]; exact Slice.bounded _)
      | ((fail_if_success show aeadOpen.Post _ _ _ _ _ _ _ _); grind [decryptInto.Pre])
      | show aeadOpen.Post _ _ _ _ _ _ (ok _) _
        rename_i _ kw _ nw sa hsa sc hsc _ tg _ sd hsd hso _ ptv hw
        simp only [keyWords.Post, nonceWords.Post, macTag.Post, decryptInto.Post, tagHolds.Post,
          Slice.len, Nat.add_zero, Nat.sub_zero, Nat.zero_add, and_self, ite_true, true_and,
          Slice.toList_ofVector, Slice.toList_toVector, length_range_usize] at *
        obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key kw h_keyWords
        obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce nw h_nonceWords
        obtain ⟨hWT, hT⟩ := h_macTag hWK hWN
        -- the tag holds, so the opening is the decryption
        have h16 : received.toList.length = 16 := by simpa using ‹¬(_ != 16) = true›
        have hdiff : diff' = 0 := by
          refine Decidable.byContradiction fun h => h_else_5 ?_
          have h' : diff'.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
          rw [ite_eq_right h'] at h_tagHolds
          have : r = 0 := UInt64.toNat_inj.mp (by simpa using h_tagHolds)
          simp [this]
        have hmatch : serialize (nats tg) = received.toList.map UInt8.toNat :=
          (Rfc8439.tags_match tg _ hWT (by simp [h16]) (by simp; exact fun a _ => a.toNat_lt)).2
            fun j hj => hinv.1 hdiff j hj hj
        refine ⟨⟨fun n hn => ?_, fun hn => nomatch hn⟩, fun _ he => nomatch he⟩
        cases hn
        refine ⟨rfl, ?_⟩
        rw [Rfc8439.aeadOpen_eq (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (received.toList.map UInt8.toNat) (nats kw) (nats nw) (serialize (nats tg)) hK hN
          (by rw [hT, hsa, hsc]), ite_eq_left hmatch]
        -- the plaintext is what `decryptInto` wrote into the first `ct.len` elements of `out`
        have hso' := Rfc8439.span_read (fun _ => ⟨by omega, by omega⟩) hso
        have hlp : ptv.toList.length = ct.toList.length := by
          rw [Vector.length_toList, hso']; simp; omega
        have hw' := Rfc8439.span_write (fun _ => ⟨by omega, by omega⟩) hw
        rw [hw', List.take_zero, List.nil_append, List.map_append, List.take_left' (by simp [hlp]),
          h_decryptInto hWK hWN, hsd]
      | show aeadOpen.Post _ _ _ _ _ _ (err _) _
        rename_i kw _ nw sa hsa hsc _ tg
        simp only [keyWords.Post, nonceWords.Post, macTag.Post, tagHolds.Post, and_self, ite_true,
          Slice.toList_toVector, List.drop_zero, length_range_usize] at *
        obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key kw h_keyWords
        obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce nw h_nonceWords
        obtain ⟨hWT, hT⟩ := h_macTag hWK hWN
        -- the tag does not hold, so there is no opening
        have h16 : received.toList.length = 16 := by simpa using ‹¬(_ != 16) = true›
        have hdiff : diff' ≠ 0 := by
          intro h
          have : r = 0 := by simpa using h_then
          simp [h, this] at h_tagHolds
        have hne' : serialize (nats tg) ≠ received.toList.map UInt8.toNat := fun hm =>
          hdiff (hinv.2 fun j hj _ =>
            (Rfc8439.tags_match tg _ hWT (by simp [h16]) (by simp; exact fun a _ => a.toNat_lt)).1 hm j hj)
        refine ⟨⟨fun n hn => (nomatch hn), fun _ => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩,
          fun _ _ => rfl⟩
        exact (Rfc8439.aeadOpen_eq (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (received.toList.map UInt8.toNat) (nats kw) (nats nw) (serialize (nats tg)) hK hN
          (hT.trans (by simp only [hsa, hsc]))).trans (ite_eq_right hne')
  all_goals first
    | (exfalso; contradiction)
    | (simp only [Nat.zero_add, Nat.le_refl, true_and]; exact Slice.bounded _)
    | (refine ⟨⟨fun n hn => (nomatch hn), fun _ => ?_⟩, fun _ _ => rfl⟩; simp_all [maxLen, Slice.len])
    | (simp; done)
    | grind [keyWords.Pre, nonceWords.Pre, macTag.Pre, wordAt.Pre, tagHolds.Pre, decryptInto.Pre]


end Millipede.Examples.Aead

mp unit
