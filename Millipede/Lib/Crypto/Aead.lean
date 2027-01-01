module

public import Millipede.Lib.Crypto.Poly1305
public import Millipede.Lib.Crypto.AeadFacts

/-!
# The ChaCha20-Poly1305 AEAD

This module joins the ChaCha20 block function of `Millipede/Lib/Crypto/CtA.lean` and the Poly1305 of
`Millipede/Lib/Crypto/Poly1305.lean` into the AEAD construction of RFC 8439, section 2.8. `aeadSeal`
encrypts a secret plaintext into the front of a caller's buffer and appends the tag, and
`aeadOpen` checks a tag in constant time and decrypts into a caller's slice only when it holds,
so a failed check leaves the slice as it was.

Both encrypt a block of 64 bytes at a time: a block of the key stream is computed into 16 words,
and each word is combined with four bytes of the input, written at their index of the output. The
bytes after the last whole block are combined one at a time. `release` makes a byte of the
ciphertext public, and it is the only per-byte release of the construction.

The contracts state the functions of `Millipede/Lib/Crypto/Rfc8439.lean`. `aeadSeal` writes
`Rfc8439.aeadSeal` of the bytes of the key and the nonce, the additional data and the plaintext.
`aeadOpen` gives `ok` with the plaintext of `Rfc8439.aeadOpen`, and gives `err` only for an input
too long, an output too short, a tag not of 16 bytes, or a tag that `Rfc8439.aeadOpen` rejects.
`Millipede/Lib/Crypto/AeadProof.lean` proves that a sealed message opens to its plaintext.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Aead

open Millipede Millipede.Lib Millipede.Lib.Crypto.Ct
open Millipede.Lib.Crypto.Rfc8439 (serialize blockOf stateOf encryptWords keyStream XorAt)

/-- The longest message and the longest additional data, the payload of a TLS record. -/
public abbrev maxLen : Nat :=
  16384

/-- The bytes of a block of ChaCha20's key stream. -/
public abbrev chachaBlockLen : Nat :=
  64

/-- The most blocks of the key stream that `maxLen` bytes take. -/
public abbrev maxChachaBlocks : Nat :=
  256

/-- The bytes of a tag. -/
public abbrev tagLen : Nat :=
  16

-- The eight words of a key, each a secret little-endian field of four bytes.
set_option mp.autoProve false in
public mp def keyWords (key : &Arr (Secret LE4) 8) (kw : &mut Arr (Secret UInt64) 8) ensures
  ∀ j (h : j < 8), kw'[j].toNat = decodeLE key[j].bytes.toList : Unit := do
  for i in 0...<8
      invariant pref _ =>
      ∀ j (h : j < 8), j < pref.length → kw'[j].toNat = decodeLE key[j].bytes.toList do
    kw[i] := le32 key[i]

/-- One fixed-size `LE4`-word load step into a `UInt64` vector. This is data. -/
private structure WordLoadStep (n : Nat) where
  /-- Source array of little-endian 4-byte words. -/
  src : Vector LE4 n
  /-- Destination array before writing index `k`. -/
  dst : Vector UInt64 n
  /-- Decoded 32-bit word to store at index `k`. -/
  word : UInt64

/-- Advance a prefix loop invariant over a fixed-size vector of `LE4` words. -/
private theorem words_loop_step {n : Nat} (s : WordLoadStep n) (k : Fin n)
    (hx : s.word.toNat = decodeLE s.src[k.1].bytes.toList)
    (hinv : ∀ j (h : j < n), j < k.1 → s.dst[j].toNat = decodeLE s.src[j].bytes.toList) :
    ∀ j (h : j < n),
      j < k.1 + 1 → (s.dst.set k.1 s.word k.2)[j].toNat = decodeLE s.src[j].bytes.toList := by
  intro j hj hl
  rw [Vector.getElem_set]
  split
  · subst_vars
    exact hx
  · exact hinv j hj (by omega)

mp prove keyWords by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    exact words_loop_step ⟨key, kw', _⟩ ⟨pref.length, by omega⟩ ‹le32.Post _ _›.1 hinv
  mp_case loop_exit =>
    simp only [keyWords.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals simp_all [le32.Pre]
  all_goals
    have := Range.split_usize ‹_ = pref ++ _ :: suff›
    omega

-- The three words of a nonce, each a little-endian field of four bytes.
set_option mp.autoProve false in
public mp def nonceWords (nonce : &Arr LE4 3) (nw : &mut Arr UInt64 3) ensures
  ∀ j (h : j < 3), nw'[j].toNat = decodeLE nonce[j].bytes.toList : Unit := do
  for i in 0...<3
      invariant pref _ =>
      ∀ j (h : j < 3), j < pref.length → nw'[j].toNat = decodeLE nonce[j].bytes.toList do
    nw[i] := LE4.get nonce[i]

mp prove nonceWords by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    exact words_loop_step ⟨nonce, nw', _⟩ ⟨pref.length, by omega⟩ ‹LE4.get.Post _ _›.1 hinv
  mp_case loop_exit =>
    simp only [nonceWords.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals simp_all [LE4.get.Pre]
  all_goals
    have := Range.split_usize ‹_ = pref ++ _ :: suff›
    omega

-- The block of the key stream at the block counter `counter`.
set_option mp.autoProve false in
mp def keyBlock (kw : &Arr (Secret UInt64) 8) (counter : UInt64) (nw : &Arr UInt64 3)
  (ks : &mut Arr (Secret UInt64) 16) ensures
  Words (nats kw) → Words (nats nw) → nats ks' = blockOf (stateOf (nats kw) counter (nats nw)) :
  Unit := do
  let mut st : Arr (Secret UInt64) 16 := .replicate _ 0
  chachaState (&kw) counter (&nw) (&mut st)
  chachaBlock (&st) (&mut ks)

mp prove keyBlock by
  intro kw counter nw ks
  vcgen [keyBlock]
  all_goals
    simp_all [keyBlock.Post, chachaState.Post, chachaBlock.Post, chachaState.Pre, chachaBlock.Pre]
  -- the state of words is a list of words, so the block function's contract applies
  all_goals
    intro hk hn
    apply_assumption
    exact Rfc8439.words_stateOf hk hn _

-- The byte `x` of a ciphertext, released, since encryption is what makes it public.
mp def inline release (x : Secret UInt8) ensures result = x : UInt8 := declassify x

-- The 64 bytes of `src` from `base`, each added to the byte of the key-stream block `ks` at its
-- offset in the block and released into the same index of `ct`, four bytes for each word of `ks`.
set_option mp.autoProve false in
mp def cipherBlock (ct : &mut [UInt8]) (src : &[Secret UInt8]) (ks : &Arr (Secret UInt64) 16)
  (base : usize) requires base + 64 ≤ src.len ∧ src.len = ct.len ensures
  XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
    (serialize (nats ks)) base (base + 64) :
  Unit := do
  -- the words before `j` are added
  for j in 0...<16
      invariant pref _ =>
      XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base (base + 4 * pref.length) do
    let k := ks[j]
    let i := base + 4 * j
    ct[i] := release (src[i] ^^^ (k &&& 255).toUInt8)
    ct[i + 1] := release (src[i + 1] ^^^ ((k >>> 8) &&& 255).toUInt8)
    ct[i + 2] := release (src[i + 2] ^^^ ((k >>> 16) &&& 255).toUInt8)
    ct[i + 3] := release (src[i + 3] ^^^ ((k >>> 24) &&& 255).toUInt8)

/-- Helper building `XorWordBytes` for one key-stream word `ks[j]` XORed against four bytes of
`src` starting at `base + 4 * j`. -/
private theorem xorWordBytes_of_word {src : Slice UInt8} {ks : Vector UInt64 16} {base j : Nat}
    (hj : j < 16) (hsrc : base + 4 * j + 3 < src.toList.length) :
    Rfc8439.XorWordBytes (src.toList.map UInt8.toNat) (nats ks) base j
      (src.toVector[base +
              4 * j]'(by simpa [Slice.len] using Nat.lt_of_le_of_lt (by omega) hsrc) ^^^
          (ks[j] &&& 255).toUInt8).toNat
      (src.toVector[base + 4 * j +
              1]'(by simpa [Slice.len] using Nat.lt_of_le_of_lt (by omega) hsrc) ^^^
          ((ks[j] >>> 8) &&& 255).toUInt8).toNat
      (src.toVector[base + 4 * j +
              2]'(by simpa [Slice.len] using Nat.lt_of_le_of_lt (by omega) hsrc) ^^^
          ((ks[j] >>> 16) &&& 255).toUInt8).toNat
      (src.toVector[base + 4 * j + 3]'(by simpa [Slice.len] using hsrc) ^^^
          ((ks[j] >>> 24) &&& 255).toUInt8).toNat := by
  have h0 : base + 4 * j < src.toList.length := by omega
  have h1 : base + 4 * j + 1 < src.toList.length := by omega
  have h2 : base + 4 * j + 2 < src.toList.length := by omega
  constructor
  · rw [Rfc8439.toNat_xor_low]
    simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, hj, h0]
  · rw [Rfc8439.toNat_xor_shift _ _ 8 (by decide)]
    simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, hj, h1]
  · rw [Rfc8439.toNat_xor_shift _ _ 16 (by decide)]
    simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, hj, h2]
  · rw [Rfc8439.toNat_xor_shift _ _ 24 (by decide)]
    simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, hj, hsrc]

/-- Shared tail-byte XOR equation for `cipherTail` and `plainTail`. -/
private theorem xorTail_byte_eq {src : Slice UInt8} {ks : Vector UInt64 16} {base k : Nat}
    (hk : k < 64) (hsrc : base + k < src.toList.length) :
    (src.toVector[base + k]'(by simpa [Slice.len] using hsrc) ^^^
          ((ks[k / 4] >>> ((UInt64.ofNat (k % 4)) * 8)) &&& 255).toUInt8).toNat =
      (src.toList.map UInt8.toNat).getD (base + k) 0 ^^^
        (nats ks).getD (k / 4) 0 / 2 ^ (k % 4 * 8) % 256 := by
  have he : (UInt64.ofNat (k % 4) * 8).toNat = k % 4 * 8 := by
    simp [UInt64.toNat_mul]
    omega
  rw [Rfc8439.toNat_xor_shift _ _ _ (by omega), he]
  simp [Slice.toVector, nats, List.getD_eq_getElem?_getD, hsrc, show k / 4 < 16 by omega]

mp prove cipherBlock by
  mp_vcgen
  mp_case loop_entry =>
    simpa [Slice.toVector] using
      Rfc8439.xorAt_nil (ct.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [release.Post] at h_release h_release_2 h_release_3 h_release_4
    simp only [cipherBlock.Pre, Slice.len] at h_pre
    simp only [Vector.toList_set, List.map_set, Nat.zero_add, List.length_append,
      List.length_singleton]
    rw [h_release, h_release_2, h_release_3, h_release_4]
    simp only [Nat.zero_add]
    have hbound : base + 4 * pref.length + 4 ≤ (ct'.toList.map UInt8.toNat).length := by
      simp
      omega
    exact
      Rfc8439.xorAt_word hinv hbound
        (xorWordBytes_of_word (src := src) (ks := ks) (by omega) (by omega))
  mp_case loop_exit => simpa [cipherBlock.Post, length_range_usize] using hinv
  mp_case pre => trivial
  all_goals
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    have := ct.bounded
    simp_all [cipherBlock.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
      sizeMax, and_255_lt]
    try omega

-- The bytes of `src` from `base` to its end, fewer than 64, each added to the byte of the
-- key-stream block `ks` at its offset in the block and released into the same index of `ct`.
set_option mp.autoProve false in
mp def cipherTail (ct : &mut [UInt8]) (src : &[Secret UInt8]) (ks : &Arr (Secret UInt64) 16)
  (base : usize) requires base ≤ src.len ∧ src.len < base + 64 ∧ src.len = ct.len ensures
  XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
    (serialize (nats ks)) base src.len :
  Unit := do
  -- the bytes before `k` are added
  for k in 0...<min (src.len - base) chachaBlockLen
      invariant pref _ =>
      XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base (base + min pref.length (src.len - base)) do
    let i := base + k
    ct[i] := release (src[i] ^^^ ((ks[k / 4] >>> ((k % 4).toUInt64 * 8)) &&& 255).toUInt8)

mp prove cipherTail by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    have := ct.bounded
    simp_all [cipherTail.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
      Scalar.bound_u64, sizeMax, and_255_lt]
    try omega
  mp_case loop_entry =>
    simpa [Slice.toVector] using
      Rfc8439.xorAt_nil (ct.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base
  mp_case loop_step.k.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, cipherTail.Pre, Slice.len] at *
    rwa [show min 64 (src.toList.length - base) = min pref.length (src.toList.length - base) by
        omega]
  mp_case loop_step.k.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, List.length_append, List.length_singleton, Vector.toList_set,
      List.map_set, Nat.zero_add, cipherTail.Pre, Slice.len, release.Post] at *
    rw [show min (pref.length + 1) (src.toList.length - base) = pref.length + 1 by omega]
    rw [show min pref.length (src.toList.length - base) = pref.length by omega] at hinv
    have hbound : base + pref.length < (ct'.toList.map UInt8.toNat).length := by
      simp
      omega
    refine Rfc8439.xorAt_byte hinv hbound ?_
    rw [h_release]
    exact xorTail_byte_eq (by omega) (by omega)
  mp_case
    loop_exit =>
    simp only [cipherTail.Pre, cipherTail.Post, Slice.len, length_range_usize] at *
    rwa [show base + min 64 (src.toList.length - base) = src.toList.length by omega] at hinv
  mp_case pre => trivial

-- The ciphertext of `src` from block counter one, released into `ct`, a block of the key stream
-- at a time.
set_option mp.autoProve false in
mp def encryptInto (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (src : &[Secret UInt8])
  (ct : &mut [UInt8]) requires src.len ≤ maxLen ∧ src.len = ct.len ensures
  Words (nats kw) →
    Words (nats nw) →
    ct'.toList.map UInt8.toNat = encryptWords (nats kw) 1 (nats nw) (src.toList.map UInt8.toNat) :
  Unit := do
  let mut ks : Arr (Secret UInt64) 16 := .replicate _ 0
  let blocks := src.len / chachaBlockLen
  -- the blocks before `b` are added
  for b in 0...<min blocks maxChachaBlocks
      invariant pref _ =>
      Words (nats kw) →
        Words (nats nw) →
        XorAt (ct.toList.map UInt8.toNat) (ct'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
          (keyStream (nats kw) 1 (nats nw) (min pref.length blocks)) 0
          (64 * min pref.length blocks) do
    keyBlock (&kw) (b + 1).toUInt64 (&nw) (&mut ks)
    cipherBlock ct src (&ks) (chachaBlockLen * b)
  if chachaBlockLen * blocks < src.len then
    keyBlock (&kw) (blocks + 1).toUInt64 (&nw) (&mut ks)
    cipherTail ct src (&ks) (chachaBlockLen * blocks)

/-- Shared length bundle for ChaCha20 block/tail finish in `encryptInto` and `decryptInto`. -/
private theorem chacha_tail_lengths {kw : Vector UInt64 8} {nw : Vector UInt64 3}
    {src out : Slice UInt8} (heq : src.toList.length = out.toList.length)
    (hrem : 64 * (src.toList.length / 64) < src.toList.length) :
    Rfc8439.TailFinishSide (nats kw) (nats nw) (out.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) :=
  ⟨by simp [nats], by simp [nats], by simp [heq], by simpa using hrem⟩

/-- Shared exact-multiple length bundle for `encryptInto` and `decryptInto`. -/
private theorem chacha_exact_lengths {kw : Vector UInt64 8} {nw : Vector UInt64 3}
    {src out : Slice UInt8} (heq : src.toList.length = out.toList.length)
    (hdiv : 64 * (src.toList.length / 64) = src.toList.length) :
    Rfc8439.EncryptWordsLengths (nats kw) (nats nw) (out.toList.map UInt8.toNat)
      (src.toList.map UInt8.toNat) (src.toList.length / 64) src.toList.length :=
  ⟨by simp [nats], by simp [nats], by simp, by simp [heq], by omega⟩

/-- Shared operands for one ChaCha20 block or tail encryption step. This is data. -/
private structure ChachaStep where
  /-- Eight 32-bit key words. -/
  kw : Vector UInt64 8
  /-- Three 32-bit nonce words. -/
  nw : Vector UInt64 3
  /-- Current 16-word keystream block. -/
  ks : Vector UInt64 16
  /-- Input byte slice. -/
  src : Slice UInt8
  /-- Initial output byte slice. -/
  out : Slice UInt8
  /-- Output bytes before this block or tail. -/
  o1 : List UInt8
  /-- Output bytes after this block or tail. -/
  o2 : List UInt8

/-- Advance a ChaCha20 block-encryption `XorAt` invariant across one 64-byte block. -/
private theorem chacha_block_step {s : ChachaStep} {b : Nat} (hb : b < s.src.toList.length / 64)
    (hinv :
      XorAt (s.out.toList.map UInt8.toNat) (s.o1.map UInt8.toNat) (s.src.toList.map UInt8.toNat)
        (keyStream (nats s.kw) 1 (nats s.nw) (min b (s.src.toList.length / 64))) 0
        (64 * min b (s.src.toList.length / 64)))
    (hks : nats s.ks = blockOf (stateOf (nats s.kw) (UInt64.ofNat (b + 1)).toNat (nats s.nw)))
    (hblk :
      XorAt (s.o1.map UInt8.toNat) (s.o2.map UInt8.toNat) (s.src.toList.map UInt8.toNat)
        (serialize (nats s.ks)) (64 * b) (64 * b + 64)) :
    XorAt (s.out.toList.map UInt8.toNat) (s.o2.map UInt8.toNat) (s.src.toList.map UInt8.toNat)
      (keyStream (nats s.kw) 1 (nats s.nw) (min (b + 1) (s.src.toList.length / 64))) 0
      (64 * min (b + 1) (s.src.toList.length / 64)) := by
  have hbdd := s.src.bounded
  simp only [sizeMax] at hbdd
  have hcnt : (UInt64.ofNat (b + 1)).toNat = 1 + b := by
    simp
    omega
  rw [show min b (s.src.toList.length / 64) = b by omega] at hinv
  rw [hcnt] at hks
  rw [show min (b + 1) (s.src.toList.length / 64) = b + 1 by omega]
  exact
    Rfc8439.xorAt_block_step hinv (Rfc8439.KeyNonceLen.mk (by simp [nats]) (by simp [nats])) hks
      hblk

/-- Side conditions for finishing a ChaCha20 encryption loop on its final partial tail block.
This is proof-only evidence. -/
private structure ChachaTailCond (s : ChachaStep) : Prop where
  /-- Input length fits in the ChaCha20 block cap. -/
  hlen : s.src.toList.length ≤ maxLen
  /-- Input and output slices have the same length. -/
  heq : s.src.toList.length = s.out.toList.length
  /-- Input has a non-empty partial tail block. -/
  hrem : 64 * (s.src.toList.length / 64) < s.src.toList.length

/-- Finish a ChaCha20 encryption/decryption loop after its final partial tail block. -/
private theorem chacha_tail_step {s : ChachaStep} (hc : ChachaTailCond s)
    (hinv :
      XorAt (s.out.toList.map UInt8.toNat) (s.o1.map UInt8.toNat) (s.src.toList.map UInt8.toNat)
        (keyStream (nats s.kw) 1 (nats s.nw) (min 256 (s.src.toList.length / 64))) 0
        (64 * min 256 (s.src.toList.length / 64)))
    (hks :
      nats s.ks =
        blockOf
          (stateOf (nats s.kw) (UInt64.ofNat (s.src.toList.length / 64 + 1)).toNat (nats s.nw)))
    (htail :
      XorAt (s.o1.map UInt8.toNat) (s.o2.map UInt8.toNat) (s.src.toList.map UInt8.toNat)
        (serialize (nats s.ks)) (64 * (s.src.toList.length / 64)) s.src.toList.length) :
    s.o2.map UInt8.toNat =
      encryptWords (nats s.kw) 1 (nats s.nw) (s.src.toList.map UInt8.toNat) := by
  have hlen := hc.hlen
  simp only [maxLen] at hlen
  have hcnt :
    (UInt64.ofNat (s.src.toList.length / 64 + 1)).toNat = 1 + s.src.toList.length / 64 := by
    simp
    omega
  rw [show min 256 (s.src.toList.length / 64) = s.src.toList.length / 64 by omega] at hinv
  rw [hcnt] at hks
  have hmap : (s.src.toList.map UInt8.toNat).length = s.src.toList.length := by simp
  exact
    Rfc8439.xorAt_tail_finish (by simpa [hmap] using hinv) (chacha_tail_lengths hc.heq hc.hrem)
      (by simpa [hmap] using hks) (by simpa [hmap] using htail)

/-- Finish a ChaCha20 encryption/decryption loop when `src.length` is a multiple of 64. -/
private theorem chacha_exact_finish {s : ChachaStep} (hlen : s.src.toList.length ≤ maxLen)
    (heq : s.src.toList.length = s.out.toList.length)
    (hnoTail : ¬64 * (s.src.toList.length / 64) < s.src.toList.length)
    (hinv :
      XorAt (s.out.toList.map UInt8.toNat) (s.o2.map UInt8.toNat) (s.src.toList.map UInt8.toNat)
        (keyStream (nats s.kw) 1 (nats s.nw) (min 256 (s.src.toList.length / 64))) 0
        (64 * min 256 (s.src.toList.length / 64))) :
    s.o2.map UInt8.toNat =
      encryptWords (nats s.kw) 1 (nats s.nw) (s.src.toList.map UInt8.toNat) := by
  simp only [maxLen] at hlen
  rw [show min 256 (s.src.toList.length / 64) = s.src.toList.length / 64 by omega,
    show 64 * (s.src.toList.length / 64) = s.src.toList.length by omega] at hinv
  exact Rfc8439.xorAt_encryptWords (chacha_exact_lengths heq (by omega)) hinv

mp prove encryptInto by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using Slice.bounded _⟩
  all_goals
    try
      simp only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ite_true,
        Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Slice.len] at *
      exact ⟨Nat.le_refl _, by simp_all [Slice.len]⟩
  mp_case obligation pre =>
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    have := ct.bounded
    have := src.bounded
    simp_all [keyBlock.Pre, cipherBlock.Pre, cipherTail.Pre, encryptInto.Pre, Slice.len, sizeMax,
      Scalar.toNat_usize, Scalar.bound_usize, decide_eq_true_eq, maxLen]
    try omega
  mp_case loop_entry =>
    simpa [Slice.toVector, keyStream] using
      Rfc8439.xorAt_nil (ct.toList.map UInt8.toNat) (src.toList.map UInt8.toNat) [] 0
  mp_case loop_step.b.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, encryptInto.Pre, Slice.len] at *
    rwa [show min 256 (src.toList.length / 64) = min pref.length (src.toList.length / 64) by omega]
  mp_case loop_step.b.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, List.length_append, List.length_singleton, encryptInto.Pre,
      Slice.len, sizeMax, Nat.add_zero, Nat.zero_add, Nat.sub_zero, and_self, ite_true,
      Slice.toList_toVector, Slice.toList_ofVector, cipherBlock.Post, keyBlock.Post] at *
    rename_i hx hs ha
    intro hk hn
    simp only [hx, hs] at h_cipherBlock
    have hb : pref.length < src.toList.length / 64 := by omega
    rw [ha]
    exact
      chacha_block_step (s := ⟨kw, nw, _, src, ct, _, _⟩) hb (hinv hk hn) (h_keyBlock hk hn)
        h_cipherBlock
  mp_case
    loop_exit.b.then =>
    simp only [decide_eq_true_eq, length_range_usize, encryptInto.Pre, encryptInto.Post, Slice.len,
      sizeMax, Nat.add_zero, Nat.zero_add, Nat.sub_zero, and_self, ite_true, Slice.toList_toVector,
      Slice.toList_ofVector, cipherTail.Post, keyBlock.Post] at *
    rename_i hx hs ha
    intro hk hn
    simp only [hx, hs] at h_cipherTail
    have hrem : 64 * (src.toList.length / 64) < src.toList.length := by omega
    rw [ha]
    exact
      chacha_tail_step (s := ⟨kw, nw, _, src, ct, _, _⟩) ⟨h_pre.1, h_pre.2, hrem⟩ (hinv hk hn)
        (h_keyBlock hk hn) h_cipherTail
  mp_case
    loop_exit.b.else =>
    simp only [decide_eq_true_eq, length_range_usize, encryptInto.Pre, encryptInto.Post,
      Slice.len] at *
    intro hk hn
    exact
      chacha_exact_finish (s := ⟨kw, nw, ks', src, ct, [], _⟩) h_pre.1 h_pre.2 h_else (hinv hk hn)

-- The 64 bytes of `src` from `base`, each added to the byte of the key-stream block `ks` at its
-- offset in the block and stored at the same index of `pt`, which stays secret.
set_option mp.autoProve false in
mp def plainBlock (pt : &mut [Secret UInt8]) (src : &[UInt8]) (ks : &Arr (Secret UInt64) 16)
  (base : usize) requires base + 64 ≤ src.len ∧ src.len = pt.len ensures
  XorAt (pt.toList.map UInt8.toNat) (pt'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
    (serialize (nats ks)) base (base + 64) :
  Unit := do
  -- the words before `j` are added
  for j in 0...<16
      invariant pref _ =>
      XorAt (pt.toList.map UInt8.toNat) (pt'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base (base + 4 * pref.length) do
    let k := ks[j]
    let i := base + 4 * j
    pt[i] := src[i] ^^^ (k &&& 255).toUInt8
    pt[i + 1] := src[i + 1] ^^^ ((k >>> 8) &&& 255).toUInt8
    pt[i + 2] := src[i + 2] ^^^ ((k >>> 16) &&& 255).toUInt8
    pt[i + 3] := src[i + 3] ^^^ ((k >>> 24) &&& 255).toUInt8

mp prove plainBlock by
  mp_vcgen
  mp_case loop_entry =>
    simpa [Slice.toVector] using
      Rfc8439.xorAt_nil (pt.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [plainBlock.Pre, Slice.len] at h_pre
    simp only [Vector.toList_set, List.map_set, Nat.zero_add, List.length_append,
      List.length_singleton]
    have hbound : base + 4 * pref.length + 4 ≤ (pt'.toList.map UInt8.toNat).length := by
      simp
      omega
    exact
      Rfc8439.xorAt_word hinv hbound
        (xorWordBytes_of_word (src := src) (ks := ks) (by omega) (by omega))
  mp_case loop_exit => simpa [plainBlock.Post, length_range_usize] using hinv
  all_goals
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    have := pt.bounded
    simp_all [plainBlock.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
      sizeMax, and_255_lt]
    try omega

-- The bytes of `src` from `base` to its end, fewer than 64, each added to the byte of the
-- key-stream block `ks` at its offset in the block and stored at the same index of `pt`.
set_option mp.autoProve false in
mp def plainTail (pt : &mut [Secret UInt8]) (src : &[UInt8]) (ks : &Arr (Secret UInt64) 16)
  (base : usize) requires base ≤ src.len ∧ src.len < base + 64 ∧ src.len = pt.len ensures
  XorAt (pt.toList.map UInt8.toNat) (pt'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
    (serialize (nats ks)) base src.len :
  Unit := do
  -- the bytes before `k` are added
  for k in 0...<min (src.len - base) chachaBlockLen
      invariant pref _ =>
      XorAt (pt.toList.map UInt8.toNat) (pt'.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base (base + min pref.length (src.len - base)) do
    let i := base + k
    pt[i] := src[i] ^^^ ((ks[k / 4] >>> ((k % 4).toUInt64 * 8)) &&& 255).toUInt8

mp prove plainTail by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    have := pt.bounded
    simp_all [plainTail.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
      Scalar.bound_u64, sizeMax, and_255_lt]
    try omega
  mp_case loop_entry =>
    simpa [Slice.toVector] using
      Rfc8439.xorAt_nil (pt.toList.map UInt8.toNat) (src.toList.map UInt8.toNat)
        (serialize (nats ks)) base
  mp_case loop_step.k.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, plainTail.Pre, Slice.len] at *
    rwa [show min 64 (src.toList.length - base) = min pref.length (src.toList.length - base) by
        omega]
  mp_case loop_step.k.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, List.length_append, List.length_singleton, Vector.toList_set,
      List.map_set, Nat.zero_add, plainTail.Pre, Slice.len] at *
    rw [show min (pref.length + 1) (src.toList.length - base) = pref.length + 1 by omega]
    rw [show min pref.length (src.toList.length - base) = pref.length by omega] at hinv
    have hbound : base + pref.length < (pt'.toList.map UInt8.toNat).length := by
      simp
      omega
    exact Rfc8439.xorAt_byte hinv hbound (xorTail_byte_eq (by omega) (by omega))
  mp_case
    loop_exit =>
    simp only [plainTail.Pre, plainTail.Post, Slice.len, length_range_usize] at *
    rwa [show base + min 64 (src.toList.length - base) = src.toList.length by omega] at hinv

-- The plaintext of `src` from block counter one into `pt`, a block of the key stream at a time.
set_option mp.autoProve false in
mp def decryptInto (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (src : &[UInt8])
  (pt : &mut [Secret UInt8]) requires src.len ≤ maxLen ∧ src.len = pt.len ensures
  Words (nats kw) →
    Words (nats nw) →
    pt'.toList.map UInt8.toNat = encryptWords (nats kw) 1 (nats nw) (src.toList.map UInt8.toNat) :
  Unit := do
  let mut ks : Arr (Secret UInt64) 16 := .replicate _ 0
  let blocks := src.len / chachaBlockLen
  -- the blocks before `b` are added
  for b in 0...<min blocks maxChachaBlocks
      invariant pref _ =>
      Words (nats kw) →
        Words (nats nw) →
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
  all_goals try exact ⟨by omega, by simpa [Slice.len] using Slice.bounded _⟩
  all_goals
    try
      simp only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ite_true,
        Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Slice.len] at *
      exact ⟨Nat.le_refl _, by simp_all [Slice.len]⟩
  mp_case obligation pre =>
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    have := pt.bounded
    have := src.bounded
    simp_all [keyBlock.Pre, plainBlock.Pre, plainTail.Pre, decryptInto.Pre, Slice.len, sizeMax,
      Scalar.toNat_usize, Scalar.bound_usize, decide_eq_true_eq, maxLen]
    try omega
  mp_case loop_entry =>
    simpa [Slice.toVector, keyStream] using
      Rfc8439.xorAt_nil (pt.toList.map UInt8.toNat) (src.toList.map UInt8.toNat) [] 0
  mp_case loop_step.b.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, decryptInto.Pre, Slice.len] at *
    rwa [show min 256 (src.toList.length / 64) = min pref.length (src.toList.length / 64) by omega]
  mp_case loop_step.b.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, List.length_append, List.length_singleton, decryptInto.Pre,
      Slice.len, sizeMax, Nat.add_zero, Nat.zero_add, Nat.sub_zero, and_self, ite_true,
      Slice.toList_toVector, Slice.toList_ofVector, plainBlock.Post, keyBlock.Post] at *
    rename_i hx hs ha
    intro hk hn
    simp only [hx, hs] at h_plainBlock
    have hb : pref.length < src.toList.length / 64 := by omega
    rw [ha]
    exact
      chacha_block_step (s := ⟨kw, nw, _, src, pt, _, _⟩) hb (hinv hk hn) (h_keyBlock hk hn)
        h_plainBlock
  mp_case
    loop_exit.b.then =>
    simp only [decide_eq_true_eq, length_range_usize, decryptInto.Pre, decryptInto.Post, Slice.len,
      sizeMax, Nat.add_zero, Nat.zero_add, Nat.sub_zero, and_self, ite_true, Slice.toList_toVector,
      Slice.toList_ofVector, plainTail.Post, keyBlock.Post] at *
    rename_i hx hs ha
    intro hk hn
    simp only [hx, hs] at h_plainTail
    have hrem : 64 * (src.toList.length / 64) < src.toList.length := by omega
    rw [ha]
    exact
      chacha_tail_step (s := ⟨kw, nw, _, src, pt, _, _⟩) ⟨h_pre.1, h_pre.2, hrem⟩ (hinv hk hn)
        (h_keyBlock hk hn) h_plainTail
  mp_case
    loop_exit.b.else =>
    simp only [decide_eq_true_eq, length_range_usize, decryptInto.Pre, decryptInto.Post,
      Slice.len] at *
    intro hk hn
    exact
      chacha_exact_finish (s := ⟨kw, nw, ks', src, pt, [], _⟩) h_pre.1 h_pre.2 h_else (hinv hk hn)

-- The tag of the ciphertext `ct` with the additional data `aad`, as four words of 32 bits: the
-- Poly1305 of both, each padded to 16 bytes, and of their lengths as little-endian fields of eight
-- bytes, under the one-time key of block counter zero.
set_option mp.autoProve false in
mp def macTag (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (aad ct : &[UInt8])
  (tag : &mut Arr (Secret UInt64) 4) requires aad.len ≤ maxLen ∧ ct.len ≤ maxLen ensures
  Words (nats kw) →
    Words (nats nw) →
    Words (nats tag') ∧
      serialize (nats tag') =
        Rfc8439.mac ((serialize (blockOf (stateOf (nats kw) 0 (nats nw)))).take 32)
          (Rfc8439.macData (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)) :
  Unit := do
  let mut otk : Arr (Secret UInt64) 16 := .replicate _ 0
  keyBlock (&kw) 0 (&nw) (&mut otk)
  let mut st : Poly := ⟨.replicate _ 0, .replicate _ 0, .replicate _ 0⟩
  polyInit (&otk) (&mut st)
  polyPadded (&mut st) aad
  polyPadded (&mut st) ct
  let a := LE8.of aad.len.toUInt64
  let c := LE8.of ct.len.toUInt64
  let lens : Arr UInt8 16 :=
    #v[a.bytes[0], a.bytes[1], a.bytes[2], a.bytes[3], a.bytes[4], a.bytes[5], a.bytes[6],
      a.bytes[7], c.bytes[0], c.bytes[1], c.bytes[2], c.bytes[3], c.bytes[4], c.bytes[5],
      c.bytes[6], c.bytes[7]]
  polyPadded (&mut st) (&lens)
  polyFinish (&st) (&mut tag)

/-- Bundled Poly1305 intermediate states and postconditions for `macTag`. This is mixed data
and proof evidence. -/
private structure MacTagEvidence (kw : Vector UInt64 8) (nw : Vector UInt64 3)
    (aad ct : Slice UInt8) (tg : Vector UInt64 4) where
  /-- One-time key block from ChaCha20 block 0. -/
  otk : Vector UInt64 16
  /-- Initial Poly1305 state after `polyInit`. -/
  st1 : Poly
  /-- Poly1305 state after absorbing `aad`. -/
  st2 : Poly
  /-- Poly1305 state after absorbing `ct`. -/
  st3 : Poly
  /-- Poly1305 state after absorbing the 16-byte lengths block. -/
  st4 : Poly
  /-- Slice passed for `aad`. -/
  xa : Slice UInt8
  /-- Slice passed for `ct`. -/
  xc : Slice UInt8
  /-- Slice passed for the 16-byte lengths block. -/
  xl : Slice UInt8
  /-- Encoded `aad` length. -/
  ra : LE8
  /-- Encoded `ct` length. -/
  rc : LE8
  /-- `aad` length bound. -/
  haad : aad.len ≤ maxLen
  /-- `ct` length bound. -/
  hct : ct.len ≤ maxLen
  /-- One-time key block contract. -/
  hkey : Words (nats kw) → Words (nats nw) → nats otk = blockOf (stateOf (nats kw) 0 (nats nw))
  /-- Poly1305 init contract. -/
  hinit :
    Words (nats otk) →
      RBound st1.r ∧
        AccBound st1.acc ∧
        limbs st1.acc = 0 ∧
        limbs st1.r = Rfc8439.clamp (Rfc8439.wordsNum ((nats otk).take 4)) ∧
        nats st1.pad = ((nats otk).drop 4).take 4
  /-- `xa` matches `aad`. -/
  hea : xa.toList = aad.toList
  /-- `xc` matches `ct`. -/
  hec : xc.toList = ct.toList
  /-- `xl` holds `ra` followed by `rc`. -/
  hel :
    xl.toList =
      [ra.bytes[0], ra.bytes[1], ra.bytes[2], ra.bytes[3], ra.bytes[4], ra.bytes[5], ra.bytes[6],
        ra.bytes[7], rc.bytes[0], rc.bytes[1], rc.bytes[2], rc.bytes[3], rc.bytes[4], rc.bytes[5],
        rc.bytes[6], rc.bytes[7]]
  /-- `ra` encodes `aad.len`. -/
  hra : ra.bytes.toList = encodeLE 8 aad.len.toUInt64.toNat
  /-- `rc` encodes `ct.len`. -/
  hrc : rc.bytes.toList = encodeLE 8 ct.len.toUInt64.toNat
  /-- Poly1305 step over `aad`. -/
  hp1 :
    AccBound st1.acc →
      RBound st1.r →
      AccBound st2.acc ∧
        st2.r = st1.r ∧
        st2.pad = st1.pad ∧
        limbs st2.acc % Rfc8439.prime =
          Rfc8439.macBlocks (limbs st1.r) ((xa.len + 15) / 16)
            (xa.toList.map UInt8.toNat ++ Rfc8439.pad16 (xa.toList.map UInt8.toNat))
            (limbs st1.acc % Rfc8439.prime)
  /-- Poly1305 step over `ct`. -/
  hp2 :
    AccBound st2.acc →
      RBound st2.r →
      AccBound st3.acc ∧
        st3.r = st2.r ∧
        st3.pad = st2.pad ∧
        limbs st3.acc % Rfc8439.prime =
          Rfc8439.macBlocks (limbs st2.r) ((xc.len + 15) / 16)
            (xc.toList.map UInt8.toNat ++ Rfc8439.pad16 (xc.toList.map UInt8.toNat))
            (limbs st2.acc % Rfc8439.prime)
  /-- Poly1305 step over the lengths block. -/
  hp3 :
    AccBound st3.acc →
      RBound st3.r →
      AccBound st4.acc ∧
        st4.r = st3.r ∧
        st4.pad = st3.pad ∧
        limbs st4.acc % Rfc8439.prime =
          Rfc8439.macBlocks (limbs st3.r) ((xl.len + 15) / 16)
            (xl.toList.map UInt8.toNat ++ Rfc8439.pad16 (xl.toList.map UInt8.toNat))
            (limbs st3.acc % Rfc8439.prime)
  /-- Poly1305 finish contract. -/
  hfin :
    AccBound st4.acc →
      Words (nats st4.pad) →
      Words (nats tg) ∧
        Rfc8439.wordsNum (nats tg) =
          (limbs st4.acc % Rfc8439.prime + Rfc8439.wordsNum (nats st4.pad)) % 2 ^ 128
  /-- Key words are 32-bit words. -/
  hk : Words (nats kw)
  /-- Nonce words are 32-bit words. -/
  hn : Words (nats nw)

/-- Combine the three `polyPadded` calls and `polyFinish` into the RFC 8439 MAC equation. -/
private theorem macTag_post {kw : Vector UInt64 8} {nw : Vector UInt64 3} {aad ct : Slice UInt8}
    {tg : Vector UInt64 4} (ev : MacTagEvidence kw nw aad ct tg) :
    Words (nats tg) ∧
      serialize (nats tg) =
        Rfc8439.mac ((serialize (blockOf (stateOf (nats kw) 0 (nats nw)))).take 32)
          (Rfc8439.macData (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)) := by
  have hB := ev.hkey ev.hk ev.hn
  have hBw : Words (nats ev.otk) := by
    rw [hB]
    exact Rfc8439.words_blockOf _
  have hi := ev.hinit hBw
  have hi2 := hi.2.2
  have hR := hi.1
  have hA := hi.2.1
  have h0 := hi2.1
  have hr := hi2.2.1
  have hpad := hi2.2.2
  have h1 := ev.hp1 hA hR
  have h1t := h1.2.2
  have hr1 := h1.2.1
  have hp1' := h1t.1
  have hm1 := h1t.2
  have hR1 : RBound ev.st2.r := by
    rw [hr1]
    exact hR
  have h2 := ev.hp2 h1.1 hR1
  have h2t := h2.2.2
  have hr2 := h2.2.1
  have hp2' := h2t.1
  have hm2 := h2t.2
  have hR2 : RBound ev.st3.r := by
    rw [hr2]
    exact hR1
  have h3 := ev.hp3 h2.1 hR2
  have h3t := h3.2.2
  have hA3 := h3.1
  have hp3' := h3t.1
  have hm3 := h3t.2
  have hpw : Words (nats ev.st4.pad) := by
    rw [hp3', hp2', hp1', hpad]
    exact fun x hx => hBw x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  obtain ⟨htw, htv⟩ := ev.hfin hA3 hpw
  have hla := ev.haad
  have hlc := ev.hct
  simp only [Slice.len, maxLen] at hla hlc
  have hl :
    ev.xl.toList.map UInt8.toNat = (ev.ra.bytes.toList ++ ev.rc.bytes.toList).map UInt8.toNat := by
    rw [ev.hel, toList_eight ev.ra.bytes, toList_eight ev.rc.bytes]
    rfl
  rw [ev.hra, ev.hrc, List.map_append, Rfc8439.map_encodeLE, Rfc8439.map_encodeLE, Slice.len,
    Slice.len, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hl
  have hxl : ev.xl.len = 16 := by
    have hlen := congrArg List.length hl
    simp only [List.length_map, List.length_append, Rfc8439.length_leBytes] at hlen
    exact hlen
  simp only [Slice.len, ev.hea, ev.hec] at hm1 hm2
  rw [hxl, hl] at hm3
  rw [h0, Nat.zero_mod] at hm1
  rw [hr1, hm1] at hm2
  rw [hr2, hr1, hm2] at hm3
  refine ⟨htw, ?_⟩
  rw [Rfc8439.serialize_eq_leBytes _ htw, htv, ← hB, Rfc8439.mac_words _ hBw,
    Rfc8439.macBlocks_macData, ← hr, show 4 * (nats tg).length = 16 by simp [nats],
    show (2 : Nat) ^ 128 = 256 ^ 16 from rfl, Rfc8439.leBytes_mod, hp3', hp2', hp1', hpad, hm3]
  simp [Rfc8439.pad16]

mp prove macTag by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using aad.bounded⟩
  all_goals try exact ⟨by omega, by simpa [Slice.len] using ct.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case
    post =>
    simp only [macTag.Post, keyBlock.Post, polyInit.Post, polyPadded.Post, polyFinish.Post,
      LE8.of.Post, Slice.toList_toVector, and_self, ite_true] at *
    intro hk hn
    exact
      macTag_post
        { otk := _, st1 := _, st2 := _, st3 := _, st4 := _, xa := _, xc := _, xl := _, ra := _,
          rc := _, haad := h_pre.1, hct := h_pre.2, hkey := by simpa using h_keyBlock,
          hinit := h_polyInit, hea := by assumption, hec := by assumption, hel := by assumption,
          hra := h_of, hrc := h_of_2, hp1 := h_polyPadded, hp2 := h_polyPadded_2,
          hp3 := h_polyPadded_3, hfin := h_polyFinish, hk := hk, hn := hn }
  all_goals
    simp_all [keyBlock.Pre, polyInit.Pre, polyPadded.Pre, polyFinish.Pre, LE8.of.Pre, macTag.Pre,
      Slice.len, sizeMax]
    try omega

-- The low 32 bits of `x` as four little-endian bytes into `w`.
set_option mp.autoProve false in
mp def putWord (w : &mut Writer UInt8) (x : UInt64) requires w.pos + 4 ≤ w.end ensures
  w'.pos = w.pos + 4 ∧ w'.written = w.written ++ Rfc8439.leBytes 4 x : Unit := do
  let f := LE4.of (x &&& lowWordMask)
  w.put f.bytes[0]
  w.put f.bytes[1]
  w.put f.bytes[2]
  w.put f.bytes[3]

mp prove putWord by
  mp_vcgen
  all_goals try grind [putWord.Pre]
  mp_case post =>
    simp only [putWord.Post]
    simp_all only [Window.start_lo, Window.start_hi, Nat.zero_add, LE4.of.Post]
    have hb := congrArg (List.map UInt8.toNat) ‹Vector.toList r.bytes = _›
    rw [toList_four, Rfc8439.map_encodeLE, UInt64.toNat_and,
      show UInt64.toNat 4294967295 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, Rfc8439.leBytes_mod] at hb
    refine ⟨⟨trivial, ?_⟩, trivial⟩
    rw [written_put, written_put, written_put, written_put, Slice.toList_toVector, ← hb]
    simp
  mp_case pre =>
    try exact toNat_and_32_lt x
    try trivial
  all_goals grind [putWord.Pre, LE4.of.Pre]

-- The 16 bytes of a tag, released, each word a little-endian field of four bytes.
set_option mp.autoProve false in
mp def putTag (w : &mut Writer UInt8) (tag : &Arr (Secret UInt64) 4) requires
  w.pos + 16 ≤ w.end ensures w'.pos = w.pos + 16 ∧ w'.written = w.written ++ serialize (nats tag) :
  Unit := do
  putWord (&mut w) (declassify tag[0])
  putWord (&mut w) (declassify tag[1])
  putWord (&mut w) (declassify tag[2])
  putWord (&mut w) (declassify tag[3])

mp prove putTag by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using w_data.bounded⟩
  all_goals try grind [putTag.Pre, putWord.Pre, putWord.Post]
  mp_case
    post =>
    simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add, and_self, ite_true, Slice.toList_ofVector,
      Slice.toList_toVector, Window.start_lo, Window.start_hi, putWord.Post, putTag.Post] at *
    rw [Rfc8439.serialize_four]
    simp only [Window.pos] at *
    rename_i s0 v0 e0 h0 d0 b0 u0 f0 c0 t0 w0 s1 v1 e1 h1 d1 b1 u1 f1 c1 t1 w1 s2 v2 e2 h2 d2 b2 u2
      f2 c2 _ w2 v3 e3 h3 d3 b3 f3 g0 k0 g1 k1 g2 k2 g3 k3
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [k3, f3.1, h_putWord_4.1.2, e3.1, g3, f2.1, k2, h_putWord_3.1.2, e2.1, g2, f1.1, k1,
      h_putWord_2.1.2, e1.1, g1, f0.1, k0, h_putWord.1.2, e0.1, g0]
    simp only [List.append_assoc]
  all_goals grind [putTag.Pre, putWord.Pre, putWord.Post]

-- The 16 bytes of a tag, released, into `out`.
set_option mp.autoProve false in
mp def storeTag (out : &mut [UInt8]) (tag : &Arr (Secret UInt64) 4) requires out.len = 16 ensures
  out'.toList.map UInt8.toNat = serialize (nats tag) : Unit := do
  let mut w := out.writer
  putTag (&mut w) (&tag)

mp prove storeTag by
  mp_vcgen
  all_goals
    have := out.bounded
    simp_all [storeTag.Post, putTag.Post, storeTag.Pre, putTag.Pre, written, Slice.len]
  -- `putTag` has written all 16 bytes of `out`
  obtain ⟨⟨hp, ht⟩, -⟩ := h_putTag
  simp only [Window.pos] at hp
  rw [← ht, hp, List.take_of_length_le]
  simp_all

-- Seal `pt` with the additional data `aad` under `key` and `nonce`: write the ciphertext and its
-- tag into `out` and give their length, or `err` when `out` has no room or an input is too long.
set_option mp.autoProve false in
public mp def aeadSeal (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (aad : &[UInt8])
  (pt : &[Secret UInt8]) (out : &mut [UInt8]) ensures
  ∀ n,
    result = ok n →
      n = pt.len + 16 ∧
        (out'.toList.map UInt8.toNat).take n =
          Rfc8439.aeadSeal (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
            (aad.toList.map UInt8.toNat) (pt.toList.map UInt8.toNat) :
  Result Unit usize := do
  let n := pt.len
  if maxLen < aad.len || maxLen < n then
    return err ()
  if out.len < tagLen then
    return err ()
  if out.len - tagLen < n then
    return err ()
  let mut kw : Arr (Secret UInt64) 8 := .replicate _ 0
  keyWords (&key) (&mut kw)
  let mut nw : Arr UInt64 3 := .replicate _ 0
  nonceWords (&nonce) (&mut nw)
  encryptInto (&kw) (&nw) pt (&mut out[0...<n])
  let mut tag : Arr (Secret UInt64) 4 := .replicate _ 0
  macTag (&kw) (&nw) aad (&out[0...<n]) (&mut tag)
  storeTag (&mut out[n...<n + tagLen]) (&tag)
  return ok (n + tagLen)

/-- Postcondition assembly for the `ok` path of `aeadSeal`. This is mixed data and proof
evidence. -/
private structure SealOkEvidence (key : Vector LE4 8) (nonce : Vector LE4 3)
    (aad pt out : Slice UInt8) (out' : Vector UInt8 out.toList.length) where
  /-- Expanded key words. -/
  kw : Vector UInt64 8
  /-- Expanded nonce words. -/
  nw : Vector UInt64 3
  /-- Plaintext slice passed to `encryptInto`. -/
  sp : Slice UInt8
  /-- Ciphertext slice passed to `encryptInto`. -/
  so : Slice UInt8
  /-- Ciphertext vector returned by `encryptInto`. -/
  ctv : Vector UInt8 so.len
  /-- Output buffer after `encryptInto`. -/
  o1 : Vector UInt8 out.toList.length
  /-- AAD slice passed to `macTag`. -/
  sa : Slice UInt8
  /-- Ciphertext slice passed to `macTag`. -/
  sc : Slice UInt8
  /-- Computed tag words. -/
  tg : Vector UInt64 4
  /-- Tag subslice passed to `storeTag`. -/
  st : Slice UInt8
  /-- Tag bytes returned by `storeTag`. -/
  tb : Vector UInt8 st.len
  /-- Output buffer has room for ciphertext plus tag. -/
  hroom : pt.toList.length + 16 ≤ out.toList.length
  /-- `keyWords` contract. -/
  hkw : ∀ j (h : j < 8), kw[j].toNat = decodeLE key[j].bytes.toList
  /-- `nonceWords` contract. -/
  hnw : ∀ j (h : j < 3), nw[j].toNat = decodeLE nonce[j].bytes.toList
  /-- `sp` equals `pt`. -/
  hsp : sp.toList = pt.toList
  /-- `so` is prefix `0..<pt.len` of `out`. -/
  hso :
    if pt.toList.length = out.toList.length then so.toList = out.toList
    else so.toList = (out.toList.drop 0).take pt.toList.length
  /-- `encryptInto` contract. -/
  henc :
    Words (nats kw) →
      Words (nats nw) →
      ctv.toList.map UInt8.toNat = encryptWords (nats kw) 1 (nats nw) (sp.toList.map UInt8.toNat)
  /-- `o1` is `out` with `ctv` written at `0..<pt.len`. -/
  hw1 :
    if pt.toList.length = out.toList.length then o1.toList = ctv.toList
    else o1.toList = out.toList.take 0 ++ ctv.toList ++ out.toList.drop pt.toList.length
  /-- `sa` equals `aad`. -/
  hsa : sa.toList = aad.toList
  /-- `sc` is prefix `0..<pt.len` of `o1`. -/
  hsc :
    if pt.toList.length = out.toList.length then sc.toList = o1.toList
    else sc.toList = (o1.toList.drop 0).take pt.toList.length
  /-- `macTag` contract. -/
  hmac :
    Words (nats kw) →
      Words (nats nw) →
      Words (nats tg) ∧
        serialize (nats tg) =
          Rfc8439.mac ((serialize (blockOf (stateOf (nats kw) 0 (nats nw)))).take 32)
            (Rfc8439.macData (sa.toList.map UInt8.toNat) (sc.toList.map UInt8.toNat))
  /-- `st` is slice `pt.len..<pt.len + 16` of `o1`. -/
  hst :
    if pt.toList.length = 0 ∧ 16 = out.toList.length then st.toList = o1.toList
    else st.toList = (o1.toList.drop pt.toList.length).take 16
  /-- `storeTag` contract. -/
  htag : tb.toList.map UInt8.toNat = serialize (nats tg)
  /-- `out'` is `o1` with `tb` written at `pt.len..<pt.len + 16`. -/
  hw2 :
    if pt.toList.length = 0 ∧ 16 = out.toList.length then out'.toList = tb.toList
    else
      out'.toList =
        o1.toList.take pt.toList.length ++ tb.toList ++ o1.toList.drop (pt.toList.length + 16)

/-- Assemble the `aeadSeal` postcondition on the `ok` path. -/
private theorem aeadSeal_ok_post {key : Vector LE4 8} {nonce : Vector LE4 3}
    {aad pt out : Slice UInt8} {out' : Vector UInt8 out.toList.length}
    (ev : SealOkEvidence key nonce aad pt out out') :
    (out'.toList.map UInt8.toNat).take (pt.toList.length + 16) =
      Rfc8439.aeadSeal (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
        (aad.toList.map UInt8.toNat) (pt.toList.map UInt8.toNat) := by
  have hroom := ev.hroom
  obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key ev.kw ev.hkw
  obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce ev.nw ev.hnw
  have hso' := Rfc8439.span_read ⟨fun _ => ⟨by omega, by omega⟩, ev.hso⟩
  have hct :
    ev.ctv.toList.map UInt8.toNat =
      encryptWords (nats ev.kw) 1 (nats ev.nw) (pt.toList.map UInt8.toNat) := by
    rw [← ev.hsp]
    exact ev.henc hWK hWN
  have hlc : ev.ctv.toList.length = pt.toList.length := by
    rw [Vector.length_toList]
    change ev.so.toList.length = pt.toList.length
    rw [hso']
    simp
    omega
  have hw1' := Rfc8439.span_write (fun _ => ⟨by omega, by omega⟩) ev.hw1
  have ho1 : ev.o1.toList.take pt.toList.length = ev.ctv.toList := by
    rw [hw1', List.take_zero, List.nil_append, List.take_left' hlc]
  have hsc_cond :
    pt.toList.length = out.toList.length → 0 = 0 ∧ ev.o1.toList.length ≤ pt.toList.length :=
    fun _ =>
    ⟨rfl, by
      simp only [Vector.length_toList]
      omega⟩
  have hsc' := Rfc8439.span_read ⟨hsc_cond, ev.hsc⟩
  rw [List.drop_zero, ho1] at hsc'
  have hst_cond :
    pt.toList.length = 0 ∧ 16 = out.toList.length →
      pt.toList.length = 0 ∧ ev.o1.toList.length ≤ 16 :=
    fun h =>
    ⟨h.1, by
      simp only [Vector.length_toList]
      omega⟩
  have hst' := Rfc8439.span_read ⟨hst_cond, ev.hst⟩
  have hlt : ev.tb.toList.length = 16 := by
    rw [Vector.length_toList]
    change ev.st.toList.length = 16
    rw [hst']
    simp
    omega
  have hw2_cond :
    pt.toList.length = 0 ∧ 16 = out.toList.length →
      pt.toList.length = 0 ∧ ev.o1.toList.length ≤ pt.toList.length + 16 :=
    fun h =>
    ⟨h.1, by
      simp only [Vector.length_toList]
      omega⟩
  have hw2' := Rfc8439.span_write hw2_cond ev.hw2
  have hlen : (ev.ctv.toList.map UInt8.toNat).length = pt.toList.length := by simp [hlc]
  have hctv_le : (ev.ctv.toList.map UInt8.toNat).length ≤ pt.toList.length + 16 := by
    rw [hlen]
    omega
  rw [hw2', ho1, List.map_append, List.map_append, List.append_assoc, List.take_append, hlen,
    List.take_of_length_le hctv_le, Nat.add_sub_cancel_left, List.take_left' (by simpa using hlt),
    hct, ev.htag]
  exact (Rfc8439.aeadSeal_eq hK hN rfl (by rw [(ev.hmac hWK hWN).2, ev.hsa, hsc', hct])).symm

mp prove aeadSeal by
  mp_vcgen
  all_goals
    try
      exfalso
      contradiction
  all_goals
    try
      simp [aeadSeal.Post]
      done
  all_goals
    try
      fail_if_success show aeadSeal.Post key nonce aad pt out _ _
      grind [aeadSeal.Pre, keyWords.Pre, nonceWords.Pre, encryptInto.Pre, macTag.Pre, storeTag.Pre]
  mp_case
    post =>
    simp only [aeadSeal.Post, keyWords.Post, nonceWords.Post, encryptInto.Post, macTag.Post,
      storeTag.Post, Slice.len, Nat.add_zero, Nat.sub_zero, Nat.zero_add, and_self, ite_true,
      Slice.toList_ofVector, Slice.toList_toVector, decide_eq_true_eq, Nat.not_lt,
      Nat.add_sub_cancel_left, true_and] at *
    intro n hn
    cases hn
    refine
      ⟨rfl,
        aeadSeal_ok_post
          { kw := _, nw := _, sp := _, so := _, ctv := _, o1 := _, sa := _, sc := _, tg := _,
            st := _, tb := _, hroom := by omega, hkw := h_keyWords, hnw := h_nonceWords,
            hsp := by assumption, hso := by assumption, henc := h_encryptInto, hw1 := by assumption,
            hsa := by assumption, hsc := by assumption, hmac := h_macTag, hst := by assumption,
            htag := h_storeTag, hw2 := by assumption }⟩

-- All ones when the difference `diff` of two tags is zero, and zero otherwise, released, since
-- whether a tag holds is what opening shows.
public mp def tagHolds (diff : Secret UInt64) ensures result = if diff = 0 then 2 ^ 64 - 1 else 0 :
  UInt64 := declassify (ctIsZero diff)

-- Open the ciphertext `ct` with the additional data `aad` and the 16 bytes of the tag `received`
-- under `key` and `nonce`: when the tag is the ciphertext's, write the plaintext into the first
-- `ct.len` elements of `out` and give its length, and otherwise give `err` and leave `out` as it
-- was. The tags are compared in constant time, and only whether they are equal is released.
set_option mp.autoProve false in
public mp def atomic aeadOpen (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (aad : &[UInt8])
  (ct : &[UInt8]) (received : &[UInt8]) (out : &mut [Secret UInt8]) ensures
  (∀ n,
      result = ok n →
        n = ct.len ∧
          Rfc8439.aeadOpen (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
              (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
              (received.toList.map UInt8.toNat) =
            some ((out'.toList.map UInt8.toNat).take n)) ∧
    (result = err () →
      maxLen < aad.len ∨
        maxLen < ct.len ∨
        out.len < ct.len ∨
        received.len ≠ 16 ∨
        Rfc8439.aeadOpen (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
            (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
            (received.toList.map UInt8.toNat) =
          none) :
  Result Unit usize := do
  if maxLen < aad.len || maxLen < ct.len then
    return err ()
  if out.len < ct.len || received.len != tagLen then
    return err ()
  let mut kw : Arr (Secret UInt64) 8 := .replicate _ 0
  keyWords (&key) (&mut kw)
  let mut nw : Arr UInt64 3 := .replicate _ 0
  nonceWords (&nonce) (&mut nw)
  let mut tag : Arr (Secret UInt64) 4 := .replicate _ 0
  macTag (&kw) (&nw) aad ct (&mut tag)
  let mut diff := 0
  -- the difference is zero while each word of the tag is the word of the bytes received
  for k in 0...<4
      invariant pref _ =>
      (diff' = 0 ↔
        ∀ j (h : j < 4),
          j < pref.length →
            tag[j].toNat = Rfc8439.padWord (received.toList.map UInt8.toNat) (j * 4)) do
    diff := diff ||| (tag[k] ^^^ wordAt received (k * 4))
  if tagHolds diff == 0 then
    return err ()
  decryptInto (&kw) (&nw) ct (&mut out[0...<ct.len])
  return ok ct.len

/-- Advance the tag-comparison accumulator `diff` by one 32-bit word. -/
private theorem tagDiff_loop_step {tg : Vector UInt64 4} {received : Slice UInt8} {diff w : UInt64}
    (k : Fin 4) (hw : w.toNat = Rfc8439.padWord (received.toList.map UInt8.toNat) (k.1 * 4))
    (hinv :
      diff = 0 ↔
        ∀ j (h : j < 4),
          j < k.1 → tg[j].toNat = Rfc8439.padWord (received.toList.map UInt8.toNat) (j * 4)) :
    (diff ||| (tg[k.1] ^^^ w) = 0) ↔
      ∀ j (h : j < 4),
        j < k.1 + 1 → tg[j].toNat = Rfc8439.padWord (received.toList.map UInt8.toNat) (j * 4) := by
  rw [Rfc8439.or_xor_eq_zero64, hinv]
  constructor
  · rintro ⟨hall, heq⟩ j hj hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · exact hall j hj hl
    · rw [heq]
      exact hw
  · intro hall
    exact
      ⟨fun j hj hl => hall j hj (by omega),
        UInt64.toNat_inj.mp ((hall k.1 k.2 (by omega)).trans hw.symm)⟩

/-- Shared MAC and tag-comparison evidence after the 4-word tag loop of `aeadOpen`. This is mixed
data and proof evidence. -/
private structure OpenTagEvidence (key : Vector LE4 8) (nonce : Vector LE4 3)
    (aad ct received : Slice UInt8) where
  /-- Expanded key words. -/
  kw : Vector UInt64 8
  /-- Expanded nonce words. -/
  nw : Vector UInt64 3
  /-- Computed tag words. -/
  tg : Vector UInt64 4
  /-- AAD slice passed to `macTag`. -/
  sa : Slice UInt8
  /-- Ciphertext slice passed to `macTag`. -/
  sc : Slice UInt8
  /-- Accumulated tag difference word. -/
  diff : UInt64
  /-- Released zero-check mask from `tagHolds`. -/
  holds : UInt64
  /-- Received tag is 16 bytes. -/
  h16 : received.toList.length = 16
  /-- `keyWords` contract. -/
  hkw : ∀ j (h : j < 8), kw[j].toNat = decodeLE key[j].bytes.toList
  /-- `nonceWords` contract. -/
  hnw : ∀ j (h : j < 3), nw[j].toNat = decodeLE nonce[j].bytes.toList
  /-- `macTag` contract. -/
  hmac :
    Words (nats kw) →
      Words (nats nw) →
      Words (nats tg) ∧
        serialize (nats tg) =
          Rfc8439.mac ((serialize (blockOf (stateOf (nats kw) 0 (nats nw)))).take 32)
            (Rfc8439.macData (sa.toList.map UInt8.toNat) (sc.toList.map UInt8.toNat))
  /-- `sa` matches `aad`. -/
  hsa : sa.toList = aad.toList
  /-- `sc` matches `ct`. -/
  hsc : sc.toList = ct.toList
  /-- Completed tag comparison loop invariant. -/
  hdiff :
    diff = 0 ↔
      ∀ j (h : j < 4),
        j < 4 → tg[j].toNat = Rfc8439.padWord (received.toList.map UInt8.toNat) (j * 4)
  /-- `tagHolds` contract. -/
  hholds : holds.toNat = if diff.toNat = 0 then 2 ^ 64 - 1 else 0

/-- Postcondition assembly for the `ok` path of `aeadOpen`. This is mixed data and proof
evidence. -/
private structure OpenOkEvidence (key : Vector LE4 8) (nonce : Vector LE4 3)
    (aad ct received out : Slice UInt8) (out' : Vector UInt8 out.toList.length) extends
    OpenTagEvidence key nonce aad ct received where
  /-- Ciphertext slice passed to `decryptInto`. -/
  sc2 : Slice UInt8
  /-- Output subslice passed to `decryptInto`. -/
  so : Slice UInt8
  /-- Plaintext vector returned by `decryptInto`. -/
  ptv : Vector UInt8 so.len
  /-- Output buffer has room for the plaintext. -/
  hroom : ct.toList.length ≤ out.toList.length
  /-- Released tag check succeeded. -/
  hok : ¬(holds == 0) = true
  /-- `decryptInto` contract. -/
  hdec :
    Words (nats kw) →
      Words (nats nw) →
      ptv.toList.map UInt8.toNat = encryptWords (nats kw) 1 (nats nw) (sc2.toList.map UInt8.toNat)
  /-- `sc2` matches `ct`. -/
  hsc2 : sc2.toList = ct.toList
  /-- `so` is prefix `0..<ct.len` of `out`. -/
  hso :
    if ct.toList.length = out.toList.length then so.toList = out.toList
    else so.toList = (out.toList.drop 0).take ct.toList.length
  /-- `out'` is `out` with `ptv` written at `0..<ct.len`. -/
  hw :
    if ct.toList.length = out.toList.length then out'.toList = ptv.toList
    else out'.toList = out.toList.take 0 ++ ptv.toList ++ out.toList.drop ct.toList.length

/-- Prove that `aeadOpen` returns `some pt` matching `decryptInto` when `tagHolds` is nonzero. -/
private theorem aeadOpen_ok_post {key : Vector LE4 8} {nonce : Vector LE4 3}
    {aad ct received out : Slice UInt8} {out' : Vector UInt8 out.toList.length}
    (ev : OpenOkEvidence key nonce aad ct received out out') :
    aeadOpen.Post key nonce aad ct received out (ok ct.len) out' := by
  have hroom := ev.hroom
  obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key ev.kw ev.hkw
  obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce ev.nw ev.hnw
  obtain ⟨hWT, hT⟩ := ev.hmac hWK hWN
  have hso' := Rfc8439.span_read ⟨fun _ => ⟨by omega, by omega⟩, ev.hso⟩
  have hw' := Rfc8439.span_write (fun _ => ⟨by omega, by omega⟩) ev.hw
  have hlen : (ev.ptv.toList.map UInt8.toNat).length = ct.toList.length := by
    rw [List.length_map, Vector.length_toList]
    change ev.so.toList.length = ct.toList.length
    rw [hso']
    simp
    omega
  have hpt :
    (out'.toList.map UInt8.toNat).take ct.toList.length =
      encryptWords (nats ev.kw) 1 (nats ev.nw) (ct.toList.map UInt8.toNat) := by
    rw [hw', List.take_zero, List.nil_append, List.map_append, List.take_left' hlen,
      ev.hdec hWK hWN, ev.hsc2]
  have hdiff0 : ev.diff = 0 := by
    refine Decidable.byContradiction fun h => ev.hok ?_
    have h' : ev.diff.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
    have hh := ev.hholds
    rw [ite_eq_right h'] at hh
    have h0 : ev.holds = 0 := UInt64.toNat_inj.mp (by simpa using hh)
    simp [h0]
  have hbytes : Rfc8439.Bytes16 (received.toList.map UInt8.toNat) :=
    ⟨by simp [ev.h16], fun _ hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact b.toNat_lt⟩
  have hmatch : serialize (nats ev.tg) = received.toList.map UInt8.toNat :=
    (Rfc8439.tags_match ev.tg _ hWT hbytes).2 fun j hj => ev.hdiff.1 hdiff0 j hj hj
  refine ⟨⟨fun n hn => ?_, fun hn => nomatch hn⟩, fun _ he => nomatch he⟩
  cases hn
  refine ⟨rfl, ?_⟩
  rw [Rfc8439.aeadOpen_eq (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
      (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat) (received.toList.map UInt8.toNat)
      (nats ev.kw) (nats ev.nw) (serialize (nats ev.tg)) hK hN (by rw [hT, ev.hsa, ev.hsc]),
    ite_eq_left hmatch]
  exact congrArg some hpt.symm

/-- Prove that `aeadOpen` returns `err ()` with `Rfc8439.aeadOpen = none` when `tagHolds` is zero. -/
private theorem aeadOpen_err_post {key : Vector LE4 8} {nonce : Vector LE4 3}
    {aad ct received out : Slice UInt8} (ev : OpenTagEvidence key nonce aad ct received)
    (herr : (ev.holds == 0) = true) :
    aeadOpen.Post key nonce aad ct received out (err ()) out.toVector := by
  obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key ev.kw ev.hkw
  obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce ev.nw ev.hnw
  obtain ⟨hWT, hT⟩ := ev.hmac hWK hWN
  have hdiffne : ev.diff ≠ 0 := by
    intro h
    have h0 : ev.holds = 0 := by simpa using herr
    have hh := ev.hholds
    simp [h, h0] at hh
  have hbytes : Rfc8439.Bytes16 (received.toList.map UInt8.toNat) :=
    ⟨by simp [ev.h16], fun _ hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact b.toNat_lt⟩
  have hne : serialize (nats ev.tg) ≠ received.toList.map UInt8.toNat := fun hm =>
    hdiffne (ev.hdiff.2 fun j hj _ => (Rfc8439.tags_match ev.tg _ hWT hbytes).1 hm j hj)
  refine
    ⟨⟨fun n hn => (nomatch hn), fun herr => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩, fun h1 h2 => rfl⟩
  exact
    (Rfc8439.aeadOpen_eq (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat) (received.toList.map UInt8.toNat)
          (nats ev.kw) (nats ev.nw) (serialize (nats ev.tg)) hK hN
          (hT.trans (by simp only [ev.hsa, ev.hsc]))).trans
      (ite_eq_right hne)

mp prove aeadOpen by
  mp_vcgen
  all_goals
    try
      exfalso
      contradiction
  all_goals try exact ⟨by omega, by simpa [Slice.len] using Slice.bounded _⟩
  mp_case obligation =>
    try simp
    try grind [keyWords.Pre, nonceWords.Pre, macTag.Pre, wordAt.Pre, tagHolds.Pre, decryptInto.Pre]
  mp_case pre =>
    try simp
    try grind [keyWords.Pre, nonceWords.Pre, macTag.Pre, wordAt.Pre, tagHolds.Pre, decryptInto.Pre]
  mp_case loop_entry => simp
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [wordAt.Post, and_self, ite_true, Slice.toList_toVector, List.length_append,
      List.length_singleton] at *
    rename_i hx
    rw [hx] at h_wordAt
    exact tagDiff_loop_step ⟨pref.length, by omega⟩ h_wordAt hinv
  all_goals
    try
      fail_if_success show aeadOpen.Post key nonce aad ct received out _ _
      grind [keyWords.Pre, nonceWords.Pre, macTag.Pre, wordAt.Pre, tagHolds.Pre, decryptInto.Pre]
  mp_case
    loop_exit.k.else.else.else.else.then =>
    simp only [keyWords.Post, nonceWords.Post, macTag.Post, tagHolds.Post, and_self, ite_true,
      Slice.toList_toVector, List.drop_zero, length_range_usize] at *
    exact
      aeadOpen_err_post
        { kw := _, nw := _, tg := _, sa := _, sc := _, diff := diff', holds := r,
          h16 := by simpa using ‹¬(_ != 16) = true›, hkw := h_keyWords, hnw := h_nonceWords,
          hmac := h_macTag, hsa := by assumption, hsc := by assumption, hdiff := hinv,
          hholds := h_tagHolds }
        h_then
  mp_case
    loop_exit.k.else.else.else.else.else =>
    simp only [keyWords.Post, nonceWords.Post, macTag.Post, decryptInto.Post, tagHolds.Post,
      Slice.len, Nat.add_zero, Nat.sub_zero, Nat.zero_add, and_self, ite_true, true_and,
      Slice.toList_ofVector, Slice.toList_toVector, length_range_usize] at *
    exact
      aeadOpen_ok_post
        { kw := _, nw := _, tg := _, sa := _, sc := _, diff := diff', holds := r, sc2 := _, so := _,
          ptv := _, h16 := by simpa using ‹¬(_ != 16) = true›, hkw := h_keyWords,
          hnw := h_nonceWords, hmac := h_macTag, hsa := by assumption, hsc := by assumption,
          hdiff := hinv, hholds := h_tagHolds, hroom := by omega, hok := h_else_5,
          hdec := h_decryptInto, hsc2 := by assumption, hso := by assumption, hw := by assumption }
  mp_case post =>
    refine ⟨⟨fun n hn => (nomatch hn), fun herr => ?_⟩, fun h1 h2 => rfl⟩
    simp_all [Slice.len]
  all_goals try simp
  all_goals
    grind [keyWords.Pre, nonceWords.Pre, macTag.Pre, wordAt.Pre, tagHolds.Pre, decryptInto.Pre]

end Millipede.Lib.Crypto.Aead

mp unit
