module

public import Millipede.Lib.Crypto.CtA

/-!
# Facts about RFC 8439 that the AEAD's contracts use

This module proves facts about the specification of `Millipede/Lib/Crypto/Rfc8439.lean` in the shape
the loops of `Millipede/Lib/Crypto/Poly1305.lean` and `Aead.lean` meet them: the key stream a block
at a time, the bytes of an encryption a word and a byte at a time, the Poly1305 accumulator one
block at a time and over a message in parts, and the bytes of a list of words.

The ChaCha20 facts are about `XorAt prev out src blk lo hi`, which says that `out` is `prev` with
the bytes from `lo` to `hi` replaced by those of `src` combined with the block `blk`. `xorAt_word`
and `xorAt_byte` extend it by a word and by a byte, `xorAt_trans` joins two blocks, and
`xorAt_encryptWords` gives the encryption once the whole message is covered. The
Poly1305 facts are `macBlocks_succ`, one more block at the end of a message, and
`macBlocks_append`, a message in parts.

The AEAD's facts read keys and nonces as fields of four bytes, `fields_words`, and compare a tag
word by word, `tags_match`. `aeadSeal_eq` and `aeadOpen_eq` give the sealed message and the
opening for the words of the key and the nonce, and `encryptWords_encryptWords` says that
decryption undoes encryption.
-/

@[expose] public section

namespace Millipede.Lib.Crypto.Rfc8439

open Millipede Millipede.Lib.Crypto.Ct

/-! ## Lengths -/

@[simp]
theorem length_leBytes (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v <;> simp_all [leBytes]

@[simp]
theorem length_serialize (ws : List Nat) : (serialize ws).length = 4 * ws.length := by
  induction ws <;> simp_all [serialize] <;> omega

@[simp]
theorem length_quarter (s : List Nat) (a b c d : Nat) : (quarter s a b c d).length = s.length := by
  simp [quarter]

@[simp]
theorem length_doubleRound (s : List Nat) : (doubleRound s).length = s.length := by
  simp [doubleRound]

@[simp]
theorem length_repeat_doubleRound (n : Nat) (s : List Nat) :
    (Nat.repeat doubleRound n s).length = s.length := by induction n <;> simp_all [Nat.repeat]

@[simp]
theorem length_blockOf (s : List Nat) : (blockOf s).length = s.length := by simp [blockOf]

@[simp]
theorem length_stateOf (kw : List Nat) (counter : Nat) (nw : List Nat) :
    (stateOf kw counter nw).length = kw.length + nw.length + 5 := by
  simp [stateOf]
  omega

/-! ## Bytes at an index -/

/-- An index of the first part of a list reads that part. -/
theorem getD_append_left {l l' : List Nat} {j : Nat} (h : j < l.length) :
    (l ++ l').getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- An index past the first part of a list reads the second. -/
theorem getD_append_right {l l' : List Nat} {j : Nat} (h : l.length ≤ j) :
    (l ++ l').getD j 0 = l'.getD (j - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The byte at an index of the bytes of a number is the number shifted down by as many bytes,
and zero past the end. -/
theorem getD_leBytes (n v j : Nat) :
    (leBytes n v).getD j 0 = if j < n then v / 256 ^ j % 256 else 0 := by
  induction n generalizing v j with
  | zero => simp [leBytes]
  | succ n ih =>
    cases j with
    | zero => simp [leBytes]
    | succ
      j =>
      simp only [leBytes, List.getD_cons_succ, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]
      split
      · split
        · congr 2
          ac_rfl
        · omega
      · split
        · omega
        · rfl

/-- The byte at an index of the serialised words is the byte of the word it falls in, and zero
past the end. -/
theorem getD_serialize (ws : List Nat) (j : Nat) :
    (serialize ws).getD j 0 = ws.getD (j / 4) 0 / 256 ^ (j % 4) % 256 := by
  induction ws generalizing j with
  | nil => simp [serialize]
  | cons w ws ih =>
    have hs : serialize (w :: ws) = leBytes 4 w ++ serialize ws := rfl
    rw [hs]
    by_cases hj : j < 4
    · rw [getD_append_left (by simpa using hj), getD_leBytes, ite_eq_left hj]
      simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · have h4 : (leBytes 4 w).length ≤ j := by
        simp
        omega
      rw [getD_append_right h4, length_leBytes, ih]
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
      simp [Nat.add_div_right, Nat.add_mod_right]

/-! ## The key stream -/

/-- The key stream of `n + 1` blocks is that of `n` blocks followed by the block after them. -/
theorem keyStream_succ (kw nw : List Nat) (counter n : Nat) :
    keyStream kw counter nw (n + 1) =
      keyStream kw counter nw n ++ serialize (blockOf (stateOf kw (counter + n) nw)) := by
  induction n generalizing counter with
  | zero => rw [keyStream, keyStream, keyStream, List.nil_append, List.append_nil, Nat.add_zero]
  | succ n ih =>
    rw [keyStream, ih (counter + 1), keyStream, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 n]

/-- A key stream of `n` blocks has 64 bytes for each. -/
theorem length_keyStream {kw nw : List Nat} (counter n : Nat) (hkw : kw.length = 8)
    (hnw : nw.length = 3) : (keyStream kw counter nw n).length = 64 * n := by
  induction n generalizing counter with
  | zero => simp [keyStream]
  | succ n ih =>
    simp [keyStream, ih, hkw, hnw]
    omega

/-- An encryption has the length of its message. -/
@[simp]
theorem length_encryptWords {kw nw : List Nat} (counter : Nat) (msg : List Nat)
    (hkw : kw.length = 8) (hnw : nw.length = 3) :
    (encryptWords kw counter nw msg).length = msg.length := by
  simp [encryptWords, length_keyStream counter _ hkw hnw]
  omega

/-! ## Words -/

/-- The state of a key and a nonce of words is a list of words. -/
theorem words_stateOf {kw nw : List Nat} (hk : Words kw) (hn : Words nw) (counter : Nat) :
    Words (stateOf kw counter nw) := by
  intro x hx
  simp only [stateOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((((rfl | rfl | rfl | rfl) | hx) | rfl) | hx)
  any_goals decide
  · exact hk x hx
  · exact Nat.mod_lt _ (by decide)
  · exact hn x hx

/-- A block is a list of words, each a sum modulo `2^32`. -/
theorem words_blockOf (s : List Nat) : Words (blockOf s) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [blockOf, List.getElem_zipWith]
  exact add_lt _ _

/-! ## Encryption a block at a time -/

/-- The bytes `out` are the bytes `prev` but at the indices from `lo` to `hi`, each of which holds
the byte of `src` there added to the byte of `blk` at its offset from `lo`. This is a
proposition. -/
def XorAt (prev out src blk : List Nat) (lo hi : Nat) : Prop :=
  out.length = prev.length ∧
    ∀ m,
      m < out.length →
        out.getD m 0 =
          if lo ≤ m ∧ m < hi then src.getD m 0 ^^^ blk.getD (m - lo) 0 else prev.getD m 0

/-- No index has changed at the start. -/
theorem xorAt_nil (prev src blk : List Nat) (lo : Nat) : XorAt prev prev src blk lo lo :=
  ⟨rfl, fun m _ => by rw [ite_eq_right (by omega)]⟩

/-- One more byte at the end of the indices that have changed. -/
theorem xorAt_set {prev out src blk : List Nat} {lo hi : Nat} (h : XorAt prev out src blk lo hi)
    (hlo : lo ≤ hi) (hhi : hi < out.length) :
    XorAt prev (out.set hi (src.getD hi 0 ^^^ blk.getD (hi - lo) 0)) src blk lo (hi + 1) := by
  refine ⟨by simp [h.1], fun m hm => ?_⟩
  rw [List.length_set] at hm
  by_cases hmh : m = hi
  · subst hmh
    simp [List.getD_eq_getElem?_getD, hhi, hlo]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmh), ←
      List.getD_eq_getElem?_getD, h.2 m hm]
    by_cases hin : lo ≤ m ∧ m < hi
    · rw [ite_eq_left hin, ite_eq_left ⟨hin.1, by omega⟩]
    · rw [ite_eq_right hin, ite_eq_right (by omega)]

/-- Equalities identifying four output bytes with the XOR of source bytes and the four bytes of
word `j`. This is proof-only evidence. -/
structure XorWordBytes (src ws : List Nat) (lo j v0 v1 v2 v3 : Nat) : Prop where
  /-- Byte 0 of word `j`. -/
  b0 : v0 = src.getD (lo + 4 * j) 0 ^^^ ws.getD j 0 % 256
  /-- Byte 1 of word `j`. -/
  b1 : v1 = src.getD (lo + 4 * j + 1) 0 ^^^ ws.getD j 0 / 2 ^ 8 % 256
  /-- Byte 2 of word `j`. -/
  b2 : v2 = src.getD (lo + 4 * j + 2) 0 ^^^ ws.getD j 0 / 2 ^ 16 % 256
  /-- Byte 3 of word `j`. -/
  b3 : v3 = src.getD (lo + 4 * j + 3) 0 ^^^ ws.getD j 0 / 2 ^ 24 % 256

/-- The four bytes of the word `j` of `ws` added in turn, after the words before it. -/
theorem xorAt_word {prev out src ws : List Nat} {lo j v0 v1 v2 v3 : Nat}
    (h : XorAt prev out src (serialize ws) lo (lo + 4 * j)) (hlen : lo + 4 * j + 4 ≤ out.length)
    (hb : XorWordBytes src ws lo j v0 v1 v2 v3) :
    XorAt prev
      ((((out.set (lo + 4 * j) v0).set (lo + 4 * j + 1) v1).set (lo + 4 * j + 2) v2).set
        (lo + 4 * j + 3) v3)
      src (serialize ws) lo (lo + 4 * (j + 1)) := by
  have byte :
    ∀ r m,
      r < 4 → m = lo + 4 * j + r → (serialize ws).getD (m - lo) 0 = ws.getD j 0 / 256 ^ r % 256 :=
    fun r m hr hm => by
    rw [getD_serialize, show (m - lo) / 4 = j by omega, show (m - lo) % 4 = r by omega]
  have s1 := xorAt_set h (by omega) (by omega)
  rw [byte 0 (lo + 4 * j) (by decide) rfl, Nat.pow_zero, Nat.div_one, ← hb.b0] at s1
  have hl1 : lo + 4 * j + 1 < (out.set (lo + 4 * j) v0).length := by
    simp
    omega
  have s2 := xorAt_set s1 (by omega) hl1
  rw [byte 1 (lo + 4 * j + 1) (by decide) rfl, show (256 : Nat) ^ 1 = 2 ^ 8 from rfl, ← hb.b1] at s2
  have hl2 : lo + 4 * j + 2 < ((out.set (lo + 4 * j) v0).set (lo + 4 * j + 1) v1).length := by
    simp
    omega
  have s3 := xorAt_set s2 (by omega) hl2
  rw [byte 2 (lo + 4 * j + 2) (by decide) rfl, show (256 : Nat) ^ 2 = 2 ^ 16 from rfl, ←
    hb.b2] at s3
  have hl3 :
    lo + 4 * j + 3 <
      (((out.set (lo + 4 * j) v0).set (lo + 4 * j + 1) v1).set (lo + 4 * j + 2) v2).length := by
    simp
    omega
  have s4 := xorAt_set s3 (by omega) hl3
  rw [byte 3 (lo + 4 * j + 3) (by decide) rfl, show (256 : Nat) ^ 3 = 2 ^ 24 from rfl, ←
    hb.b3] at s4
  rwa [show lo + 4 * (j + 1) = lo + 4 * j + 1 + 1 + 1 + 1 by omega]

/-- The byte `k` of the block after the bytes before it. -/
theorem xorAt_byte {prev out src ws : List Nat} {lo k v : Nat}
    (h : XorAt prev out src (serialize ws) lo (lo + k)) (hlen : lo + k < out.length)
    (hv : v = src.getD (lo + k) 0 ^^^ ws.getD (k / 4) 0 / 2 ^ (k % 4 * 8) % 256) :
    XorAt prev (out.set (lo + k) v) src (serialize ws) lo (lo + k + 1) := by
  have s := xorAt_set h (by omega) hlen
  rwa [Nat.add_sub_cancel_left, getD_serialize, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul,
    Nat.mul_comm, ← hv] at s

/-- A byte added to the low byte of a word. -/
theorem toNat_xor_low (a : UInt8) (k : UInt64) :
    (a ^^^ (k &&& 255).toUInt8).toNat = a.toNat ^^^ k.toNat % 256 := by
  rw [UInt8.toNat_xor, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_ofNat]
  rw [show (255 % 2 ^ 64 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- A byte added to the byte of a word `s` bits up. -/
theorem toNat_xor_shift (a : UInt8) (k s : UInt64) (hs : s.toNat < 64) :
    (a ^^^ ((k >>> s) &&& 255).toUInt8).toNat = a.toNat ^^^ k.toNat / 2 ^ s.toNat % 256 := by
  rw [toNat_xor_low, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

/-- Ordering and length side conditions for joining two adjacent `XorAt` ranges. This is
proof-only evidence. -/
private structure XorSpanSplit (ks : List Nat) (lo hi top : Nat) : Prop where
  /-- The first key-stream slice covers the interval from `lo` to `hi`. -/
  ksLen : ks.length = hi - lo
  /-- The lower bound does not exceed the split point. -/
  loLe : lo ≤ hi
  /-- The split point does not exceed the upper bound. -/
  hiLe : hi ≤ top

/-- Bytes from `lo` to `hi` with the key stream `ks`, then from `hi` to `top` with the block
`blk`, are the bytes from `lo` to `top` with the key stream followed by the block. -/
private theorem xorAt_trans {prev mid out src ks blk : List Nat} {lo hi top : Nat}
    (h1 : XorAt prev mid src ks lo hi) (hsp : XorSpanSplit ks lo hi top)
    (h2 : XorAt mid out src blk hi top) : XorAt prev out src (ks ++ blk) lo top := by
  have hks := hsp.ksLen
  have hlo := hsp.loLe
  have htop := hsp.hiLe
  refine ⟨h2.1.trans h1.1, fun m hm => ?_⟩
  rw [h2.2 m hm]
  by_cases hm1 : hi ≤ m ∧ m < top
  · rw [ite_eq_left hm1, ite_eq_left ⟨by omega, hm1.2⟩, getD_append_right (by omega), hks,
      show m - lo - (hi - lo) = m - hi by omega]
  · have hm_mid : m < mid.length := by
      rw [← h2.1]
      exact hm
    rw [ite_eq_right hm1, h1.2 m hm_mid]
    by_cases hm2 : lo ≤ m ∧ m < hi
    · rw [ite_eq_left hm2, ite_eq_left ⟨hm2.1, by omega⟩, getD_append_left (by omega)]
    · rw [ite_eq_right hm2, ite_eq_right (by omega)]

/-- Length invariants for concluding full-message ChaCha20 encryption from `XorAt`. This is
proof-only evidence. -/
structure EncryptWordsLengths (kw nw prev src : List Nat) (n len : Nat) : Prop where
  /-- Key has 8 words. -/
  kwLen : kw.length = 8
  /-- Nonce has 3 words. -/
  nwLen : nw.length = 3
  /-- Source has `len` bytes. -/
  srcLen : src.length = len
  /-- Initial output buffer has `len` bytes. -/
  prevLen : prev.length = len
  /-- Block count `n` covers `len` bytes. -/
  blocksEq : (len + 63) / 64 = n

/-- Bytes from the start to the end of `src`, with a key stream of `n` blocks that covers them,
are the encryption of `src`. -/
theorem xorAt_encryptWords {kw nw prev out src : List Nat} {n len : Nat}
    (hl : EncryptWordsLengths kw nw prev src n len)
    (h : XorAt prev out src (keyStream kw 1 nw n) 0 len) : out = encryptWords kw 1 nw src := by
  have hkw := hl.kwLen
  have hnw := hl.nwLen
  have hs := hl.srcLen
  have hp := hl.prevLen
  have hn := hl.blocksEq
  subst hs
  have hks := length_keyStream 1 n hkw hnw
  have hlen : out.length = src.length := h.1.trans hp
  apply List.ext_getElem
  · rw [length_encryptWords 1 src hkw hnw, h.1, hp]
  · intro m hm _
    have := h.2 m hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at this
    rw [this, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
    simp only [encryptWords, hn, List.getElem_zipWith, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    rfl

/-- Lengths of ChaCha20 key and nonce word lists. This is proof-only evidence. -/
structure KeyNonceLen (kw nw : List Nat) : Prop where
  /-- Key has 8 words. -/
  kwLen : kw.length = 8
  /-- Nonce has 3 words. -/
  nwLen : nw.length = 3

/-- Side conditions for finishing an encryption loop after a partial tail block. This is
proof-only evidence. -/
structure TailFinishSide (kw nw prev src : List Nat) : Prop where
  /-- Key has 8 words. -/
  kwLen : kw.length = 8
  /-- Nonce has 3 words. -/
  nwLen : nw.length = 3
  /-- Initial output buffer matches the source length. -/
  prevLen : prev.length = src.length
  /-- The message has a non-empty partial tail block. -/
  hasTail : 64 * (src.length / 64) < src.length

/-- Advance a block-loop `XorAt` invariant by one 64-byte ChaCha20 key-stream block. -/
theorem xorAt_block_step {kw nw prev mid out src blk : List Nat} {b : Nat}
    (h1 : XorAt prev mid src (keyStream kw 1 nw b) 0 (64 * b)) (hkn : KeyNonceLen kw nw)
    (hblk : blk = blockOf (stateOf kw (1 + b) nw))
    (h2 : XorAt mid out src (serialize blk) (64 * b) (64 * b + 64)) :
    XorAt prev out src (keyStream kw 1 nw (b + 1)) 0 (64 * (b + 1)) := by
  have hl := length_keyStream 1 b hkn.kwLen hkn.nwLen
  have htr := xorAt_trans h1 ⟨by omega, by omega, by omega⟩ h2
  rw [hblk, ← keyStream_succ] at htr
  rwa [show 64 * (b + 1) = 64 * b + 64 by omega]

/-- Finish a block-loop `XorAt` invariant after an optional partial tail block. -/
theorem xorAt_tail_finish {kw nw prev mid out src blk : List Nat}
    (h1 : XorAt prev mid src (keyStream kw 1 nw (src.length / 64)) 0 (64 * (src.length / 64)))
    (hsides : TailFinishSide kw nw prev src)
    (hblk : blk = blockOf (stateOf kw (1 + src.length / 64) nw))
    (h2 : XorAt mid out src (serialize blk) (64 * (src.length / 64)) src.length) :
    out = encryptWords kw 1 nw src := by
  have hl := length_keyStream 1 (src.length / 64) hsides.kwLen hsides.nwLen
  have htail := hsides.hasTail
  have htr := xorAt_trans h1 ⟨by omega, by omega, by omega⟩ h2
  rw [hblk, ← keyStream_succ] at htr
  exact xorAt_encryptWords ⟨hsides.kwLen, hsides.nwLen, rfl, hsides.prevLen, by omega⟩ htr

/-! ## Slices of a slice -/

/-- Condition and conditional slice equality witnessing a subslice read of `l[lo..<lo+len]`.
This is proof-only evidence. -/
structure SpanReadHyp {α : Type} (c : Prop) [Decidable c] (l x : List α) (lo len : Nat) : Prop where
  /-- when the full-slice branch `c` holds, the slice starts at `0` and covers all of `l` -/
  fullCovers : c → lo = 0 ∧ l.length ≤ len
  /-- conditional subslice equality produced by `mp_vcgen` -/
  sliceEq : if c then x = l else x = (l.drop lo).take len

/-- The elements of a subslice of `l` from `lo` of `len` elements, as a call that passes it states
them: all of `l` when the subslice is all of it. -/
theorem span_read {α : Type} {c : Prop} [Decidable c] {l x : List α} {lo len : Nat}
    (h : SpanReadHyp c l x lo len) : x = (l.drop lo).take len := by
  have hs := h.sliceEq
  split at hs
  · next hc' =>
      rw [hs, (h.fullCovers hc').1, List.drop_zero, List.take_of_length_le (h.fullCovers hc').2]
  · exact hs

/-- The elements of `l` after a call has written `v` into its subslice from `lo` to `hi`, as the
call states them: `v` when the subslice is all of `l`. -/
theorem span_write {c : Prop} [Decidable c] {l a v : List UInt8} {lo hi : Nat}
    (hc : c → lo = 0 ∧ l.length ≤ hi) (h : if c then a = v else a = l.take lo ++ v ++ l.drop hi) :
    a = l.take lo ++ v ++ l.drop hi := by
  split at h
  · next hc' =>
      rw [h, (hc hc').1, List.drop_of_length_le (hc hc').2]
      simp
  · exact h

/-! ## Poly1305 -/

/-- A loop over `0...<n` that stops at a bound `len` that the counter `i` has reached has run
`len` times, as if it had run to the end. -/
theorem min_range_of_le {n : Nat} {pref suff : List Nat} {i len : Nat}
    (hsplit : ({ lo := 0, hi := n } : Range usize).toList = pref ++ i :: suff) (hlen : len ≤ i) :
    min ({ lo := 0, hi := n } : Range usize).toList.length len = min pref.length len := by
  have := Range.split_usize hsplit
  rw [length_range_usize]
  omega

/-- The number of a list of words of 32 bits, least significant first. -/
def wordsNum (ws : List Nat) : Nat :=
  ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0

/-- The little-endian word of the four bytes of `d` from `i`, a byte past the end of `d` read as
zero. -/
def padWord (d : List Nat) (i : Nat) : Nat :=
  leNum [d.getD i 0, d.getD (i + 1) 0, d.getD (i + 2) 0, d.getD (i + 3) 0]

/-- A little-endian number of bytes read as its stored bytes is the specification's number. -/
theorem decodeLE_eq_leNum (l : List UInt8) :
    Millipede.Lib.decodeLE l = leNum (l.map UInt8.toNat) := by
  induction l with
  | nil => rfl
  | cons b l
    ih =>
    simp only [Millipede.Lib.decodeLE, List.reverse_cons, Millipede.Lib.decodeBE_append] at ih ⊢
    rw [ih]
    simp [leNum]
    omega

/-- An element of an array of bytes after a write, as a contract reads the bytes. -/
theorem getD_map_set {n : Nat} (b : Vector UInt8 n) (k j : Nat) (v : UInt8) (h : k < n) :
    ((b.set k v h).toList.map UInt8.toNat).getD j 0 =
      if j = k then v.toNat else (b.toList.map UInt8.toNat).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, Vector.toList_set, List.map_set, List.getElem?_set]
  by_cases hjk : j = k
  · subst hjk
    simp [h]
  · simp [Ne.symm hjk, hjk]

/-- The number of two lists of bytes one after the other. -/
theorem leNum_append (a b : List Nat) : leNum (a ++ b) = leNum a + 256 ^ a.length * leNum b := by
  induction a with
  | nil => simp [leNum]
  | cons x a
    ih =>
    simp only [List.cons_append, leNum, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_add]
    ac_rfl

/-- Four bytes from `i` of a list that holds them. -/
theorem take_four_drop (l : List Nat) (i : Nat) (h : i + 4 ≤ l.length) :
    (l.drop i).take 4 = [l.getD i 0, l.getD (i + 1) 0, l.getD (i + 2) 0, l.getD (i + 3) 0] := by
  have hd : ∀ k, l.getD (i + k) 0 = (l.drop i).getD k 0 := fun k => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hl : 4 ≤ (l.drop i).length := by
    simp
    omega
  rw [show l.getD i 0 = l.getD (i + 0) 0 from rfl, hd 0, hd 1, hd 2, hd 3]
  generalize l.drop i = m at hl ⊢
  match m, hl with
  | _ :: _ :: _ :: _ :: _, _ => rfl

/-- A message padded with zeros reads as the message, and as zero past its end. -/
theorem getD_pad16 (d : List Nat) (k : Nat) : (d ++ pad16 d).getD k 0 = d.getD k 0 := by
  by_cases hk : k < d.length
  · exact getD_append_left hk
  · rw [getD_append_right (by omega)]
    simp [pad16, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      List.getElem?_eq_none (show d.length ≤ k by omega)]
    split <;> rfl

/-- A message padded to 16 bytes has `16` bytes for each of its blocks. -/
theorem length_pad16 (d : List Nat) : (d ++ pad16 d).length = 16 * ((d.length + 15) / 16) := by
  simp [pad16]
  omega

/-- Four bytes of a padded message from `i`, read as a number, are the word of the message there. -/
theorem leNum_four_pad (d : List Nat) (i : Nat) :
    leNum
        [(d ++ pad16 d).getD i 0, (d ++ pad16 d).getD (i + 1) 0, (d ++ pad16 d).getD (i + 2) 0,
          (d ++ pad16 d).getD (i + 3) 0] =
      padWord d i := by
  simp only [getD_pad16, padWord]

/-- Block `j` of a message padded to 16 bytes, read as a number, is its four words, each read with
zeros past the end. -/
theorem leNum_block (d : List Nat) (j : Nat) (hj : j < (d.length + 15) / 16) :
    leNum (((d ++ pad16 d).drop (16 * j)).take 16) =
        padWord d (16 * j) + 2 ^ 32 * padWord d (16 * j + 4) + 2 ^ 64 * padWord d (16 * j + 8) +
          2 ^ 96 * padWord d (16 * j + 12) ∧
      (((d ++ pad16 d).drop (16 * j)).take 16).length = 16 := by
  have hlen := length_pad16 d
  refine ⟨?_, ?_⟩
  · -- the block is four runs of four bytes
    have h4 : ∀ k, k ≤ 12 → 16 * j + k + 4 ≤ (d ++ pad16 d).length := fun k hk => by
      rw [hlen]
      omega
    rw [show 16 = 4 + (4 + (4 + 4)) from rfl, List.take_add, List.take_add, List.take_add]
    simp only [List.drop_drop]
    rw [take_four_drop (d ++ pad16 d) (16 * j) (h4 0 (by decide)),
      take_four_drop (d ++ pad16 d) (16 * j + 4) (h4 4 (by decide)),
      take_four_drop (d ++ pad16 d) (16 * j + 8) (h4 8 (by decide)),
      take_four_drop (d ++ pad16 d) (16 * j + 12) (h4 12 (by decide))]
    rw [leNum_append, leNum_append, leNum_append, leNum_four_pad, leNum_four_pad, leNum_four_pad,
      leNum_four_pad]
    simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd]
    omega
  · rw [List.length_take, List.length_drop, hlen]
    omega

/-- A word read with zeros past the end of a list of bytes is a word. -/
theorem padWord_lt (d : List Nat) (hd : ∀ x ∈ d, x < 256) (i : Nat) : padWord d i < 2 ^ 32 := by
  have hb : ∀ k, d.getD k 0 < 256 := fun k => by
    rw [List.getD_eq_getElem?_getD]
    cases h : d[k]? with
    | none => simp
    | some x => exact hd x (List.mem_of_getElem? h)
  have h0 := hb i
  have h1 := hb (i + 1)
  have h2 := hb (i + 2)
  have h3 := hb (i + 3)
  simp only [padWord, leNum, List.foldr_cons, List.foldr_nil]
  omega

/-- The accumulator after one more block at the end of a message. -/
theorem macBlocks_succ (r : Nat) (n : Nat) (msg : List Nat) (acc : Nat) :
    macBlocks r (n + 1) msg acc =
      (macBlocks r n msg acc + leNum ((msg.drop (16 * n)).take 16) +
            2 ^ (8 * ((msg.drop (16 * n)).take 16).length)) *
          r %
        prime := by
  induction n generalizing msg acc with
  | zero => simp [macBlocks]
  | succ n ih =>
    rw [macBlocks, ih, macBlocks, List.drop_drop, show 16 + 16 * n = 16 * (n + 1) by omega]

/-- The accumulator over a message in two parts, the first a whole number of blocks. -/
theorem macBlocks_append (r n m : Nat) (a b : List Nat) (ha : a.length = 16 * n) (acc : Nat) :
    macBlocks r (n + m) (a ++ b) acc = macBlocks r m b (macBlocks r n a acc) := by
  induction n generalizing a acc with
  | zero => simp_all [macBlocks]
  | succ n
    ih =>
    have hd16 : (a.drop 16).length = 16 * n := by
      simp
      omega
    rw [show n + 1 + m = (n + m) + 1 by omega, macBlocks, macBlocks,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact ih (a.drop 16) hd16 _

/-- One more block of a padded message: the accumulator plus the block's four words and the bit
`2^128`, times `r`, modulo the prime. -/
theorem macBlocks_padded_succ (r j acc : Nat) (d : List Nat) (hj : j < (d.length + 15) / 16) :
    macBlocks r (j + 1) (d ++ pad16 d) acc =
      (macBlocks r j (d ++ pad16 d) acc + padWord d (16 * j) + 2 ^ 32 * padWord d (16 * j + 4) +
            2 ^ 64 * padWord d (16 * j + 8) +
            2 ^ 96 * padWord d (16 * j + 12) +
            2 ^ 128) *
          r %
        prime := by
  obtain ⟨hnum, hlen⟩ := leNum_block d j hj
  rw [macBlocks_succ, hnum, hlen]
  simp only [Nat.add_assoc, Nat.reduceMul]

/-- A sum times `r` modulo the prime depends on the first term only modulo the prime. -/
theorem mod_add_mul (a x r : Nat) : (a + x) * r % prime = (a % prime + x) * r % prime := by
  rw [Nat.mul_mod, Nat.mul_mod (a % prime + x), Nat.mod_add_mod]

/-- Equalities identifying four block words with consecutive `padWord` slices at block `j`. This
is proof-only evidence. -/
structure BlockWordsAt (d : List Nat) (j t0 t1 t2 t3 : Nat) : Prop where
  /-- Word 0 of block `j`. -/
  w0 : t0 = padWord d (j * 16)
  /-- Word 1 of block `j`. -/
  w1 : t1 = padWord d (j * 16 + 4)
  /-- Word 2 of block `j`. -/
  w2 : t2 = padWord d (j * 16 + 8)
  /-- Word 3 of block `j`. -/
  w3 : t3 = padWord d (j * 16 + 12)

/-- One block of a padded message, in the shape the loop of `polyPadded` meets it: when the
accumulator stands for the first `j` blocks, and the next is the accumulator plus the block's four
words and the bit `2^128`, times `r`, the next stands for the first `j + 1`. -/
theorem padded_step {r a0 acc acc' j t0 t1 t2 t3 : Nat} {d : List Nat}
    (hj : j < (d.length + 15) / 16) (hacc : acc % prime = macBlocks r j (d ++ pad16 d) a0)
    (ht : BlockWordsAt d j t0 t1 t2 t3)
    (hstep :
      acc' % prime = (acc + t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 + 2 ^ 96 * t3 + 2 ^ 128) * r % prime) :
    acc' % prime = macBlocks r (j + 1) (d ++ pad16 d) a0 := by
  rw [ht.w0, ht.w1, ht.w2, ht.w3] at hstep
  rw [hstep, macBlocks_padded_succ r j a0 d hj, ← hacc, Nat.mul_comm j 16]
  simp only [Nat.add_assoc]
  exact mod_add_mul _ _ _

/-- A mask on a number of two parts, cut at bit `k`, is the mask on each part. -/
theorem and_split {a b m0 m1 k : Nat} (ha : a < 2 ^ k) (hm : m0 < 2 ^ k) :
    (a + 2 ^ k * b) &&& (m0 + 2 ^ k * m1) = (a &&& m0) + 2 ^ k * (b &&& m1) := by
  have ham : a &&& m0 < 2 ^ k := Nat.and_lt_two_pow _ hm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm a, Nat.add_comm m0, Nat.add_comm (a &&& m0), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hm,
    Nat.testBit_two_pow_mul_add _ ham]
  split <;> simp

/-- The clamp of a number of four words of 32 bits is the clamp of each word. -/
theorem clamp_words {w0 w1 w2 w3 : Nat} (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h3 : w3 < 2 ^ 32) :
    clamp (wordsNum [w0, w1, w2, w3]) =
      (w0 &&& 0x0fffffff) + 2 ^ 32 * (w1 &&& 0x0ffffffc) + 2 ^ 64 * (w2 &&& 0x0ffffffc) +
        2 ^ 96 * (w3 &&& 0x0ffffffc) := by
  have hm :
    (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) =
      0x0fffffff +
        2 ^ 32 * (0x0ffffffc + 2 ^ 32 * (0x0ffffffc + 2 ^ 32 * (0x0ffffffc + 2 ^ 32 * 0))) :=
    rfl
  simp only [clamp, wordsNum, List.foldr_cons, List.foldr_nil, hm]
  rw [and_split h0 (by decide), and_split h1 (by decide), and_split h2 (by decide),
    and_split h3 (by decide)]
  simp only [Nat.and_zero, Nat.mul_zero, Nat.add_zero]
  omega

/-! ## Tags as bytes -/

/-- The bytes of `encodeLE`, as numbers, are `leBytes`. -/
theorem map_encodeLE (n v : Nat) : (Millipede.Lib.encodeLE n v).map UInt8.toNat = leBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n
    ih =>
    simp only [Millipede.Lib.encodeLE, Millipede.Lib.encodeBE, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      leBytes, UInt8.toNat_ofNat']
    rw [← ih]
    rfl

/-- The bytes of a number depend on it only modulo `256` to their count. -/
theorem leBytes_mod (n v : Nat) : leBytes n (v % 256 ^ n) = leBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [leBytes]
    rw [Nat.pow_succ', Nat.mod_mul_right_div_self, ih, Nat.mod_mul_right_mod]

/-- The bytes of a number, the first `m` and then the rest. -/
theorem leBytes_add (m n v : Nat) : leBytes (m + n) v = leBytes m v ++ leBytes n (v / 256 ^ m) := by
  induction m generalizing v with
  | zero => simp [leBytes]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [leBytes, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- The number of the bytes of a number is the number modulo `256` to their count. -/
theorem leNum_leBytes (n v : Nat) : leNum (leBytes n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [leNum, leBytes, Nat.mod_one]
  | succ n ih =>
    simp only [leBytes, leNum, List.foldr_cons] at ih ⊢
    rw [ih, Nat.pow_succ', Nat.mod_mul]

/-- The bytes of words are the bytes of the number of the words. -/
theorem serialize_eq_leBytes (ws : List Nat) (h : Words ws) :
    serialize ws = leBytes (4 * ws.length) (wordsNum ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : w < 2 ^ 32 := h w (by simp)
    have hs : Words ws := fun x hx => h x (by simp [hx])
    have h4 : 4 * (w :: ws).length = 4 + 4 * ws.length := by
      simp
      omega
    rw [h4, leBytes_add, ← leBytes_mod 4]
    simp only [serialize, List.flatMap_cons, wordsNum, List.foldr_cons] at ih ⊢
    rw [ih hs]
    congr 2 <;> omega

/-- The number of the bytes of words is the number of the words. -/
theorem leNum_serialize (ws : List Nat) (h : Words ws) : leNum (serialize ws) = wordsNum ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : w < 2 ^ 32 := h w (by simp)
    have hs : Words ws := fun x hx => h x (by simp [hx])
    simp only [serialize, List.flatMap_cons, wordsNum, List.foldr_cons] at ih ⊢
    rw [leNum_append, ih hs, leNum_leBytes, length_leBytes]
    omega

/-- The bytes of four words, a word at a time. -/
theorem serialize_four (v : Vector UInt64 4) :
    serialize (nats v) =
      leBytes 4 v[0].toNat ++
        (leBytes 4 v[1].toNat ++ (leBytes 4 v[2].toNat ++ leBytes 4 v[3].toNat)) := by
  rw [nats, Millipede.Lib.toList_four]
  rfl

/-- The bytes of the first `k` words. -/
theorem serialize_take (ws : List Nat) (k : Nat) :
    (serialize ws).take (4 * k) = serialize (ws.take k) := by
  induction ws generalizing k with
  | nil => simp [serialize]
  | cons w ws ih =>
    cases k with
    | zero => simp [serialize]
    | succ k =>
      simp only [serialize, List.flatMap_cons, List.take_succ_cons] at ih ⊢
      have h4 : 4 * (k + 1) = (leBytes 4 w).length + 4 * k := by
        simp
        omega
      rw [h4, List.take_length_add_append, ih]

/-- The bytes past the first `k` words. -/
theorem serialize_drop (ws : List Nat) (k : Nat) :
    (serialize ws).drop (4 * k) = serialize (ws.drop k) := by
  induction ws generalizing k with
  | nil => simp [serialize]
  | cons w ws ih =>
    cases k with
    | zero => simp [serialize]
    | succ k =>
      simp only [serialize, List.flatMap_cons, List.drop_succ_cons] at ih ⊢
      have h4 : 4 * (k + 1) = (leBytes 4 w).length + 4 * k := by
        simp
        omega
      rw [h4, List.drop_length_add_append, ih]

/-- The MAC under the first 32 bytes of a block of words, in the words: `r` is the clamp of the
first four, and `s` the next four. -/
theorem mac_words (b : List Nat) (hb : Words b) (msg : List Nat) :
    mac ((serialize b).take 32) msg =
      leBytes 16
        (macBlocks (clamp (wordsNum (b.take 4))) ((msg.length + 15) / 16) msg 0 +
          wordsNum ((b.drop 4).take 4)) := by
  have ht : ∀ k, Words (b.take k) := fun k x hx => hb x (List.mem_of_mem_take hx)
  have hd : Words ((b.drop 4).take 4) := fun x hx =>
    hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  simp only [mac, List.take_take, List.drop_take, Nat.min_def]
  simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
  rw [show (16 : Nat) = 4 * 4 from rfl, serialize_take, serialize_drop, serialize_take,
    leNum_serialize _ (ht 4), leNum_serialize _ hd]

/-- The blocks of the message of section 2.8: those of the additional data, padded, then those of
the ciphertext, padded, then the block of the two lengths. -/
theorem macBlocks_macData (r : Nat) (aad ct : List Nat) (acc : Nat) :
    macBlocks r (((macData aad ct).length + 15) / 16) (macData aad ct) acc =
      macBlocks r 1 (leBytes 8 aad.length ++ leBytes 8 ct.length)
        (macBlocks r ((ct.length + 15) / 16) (ct ++ pad16 ct)
          (macBlocks r ((aad.length + 15) / 16) (aad ++ pad16 aad) acc)) := by
  have ha := length_pad16 aad
  have hc := length_pad16 ct
  have hlen :
    ((macData aad ct).length + 15) / 16 = (aad.length + 15) / 16 + ((ct.length + 15) / 16 + 1) := by
    simp only [macData, List.length_append, length_leBytes] at ha hc ⊢
    omega
  rw [hlen,
    show
      macData aad ct =
        (aad ++ pad16 aad) ++ ((ct ++ pad16 ct) ++ (leBytes 8 aad.length ++ leBytes 8 ct.length))
      by simp [macData],
    macBlocks_append r ((aad.length + 15) / 16) ((ct.length + 15) / 16 + 1) (aad ++ pad16 aad)
      ((ct ++ pad16 ct) ++ (leBytes 8 aad.length ++ leBytes 8 ct.length)) ha acc,
    macBlocks_append r ((ct.length + 15) / 16) 1 (ct ++ pad16 ct)
      (leBytes 8 aad.length ++ leBytes 8 ct.length) hc]

/-! ## Keys, nonces and tags as fields of bytes -/

/-- The words of bytes given as fields of four are the little-endian numbers of the fields. -/
theorem leWords_flatten (l : List (List Nat)) (h : ∀ f ∈ l, f.length = 4) :
    leWords l.flatten = l.map leNum := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    have hf := h f (by simp)
    have hl : ∀ f ∈ l, f.length = 4 := fun g hg => h g (by simp [hg])
    match f, hf with
    | [a, b, c, d], _ => simp [leWords, ih hl]

/-- An array of words is the list of the numbers `f` gives the elements of another array, when
it is so at every index. -/
theorem nats_eq_map {α : Type} {n : Nat} (v : Vector UInt64 n) (u : Vector α n) (f : α → Nat)
    (h : ∀ j (hj : j < n), v[j].toNat = f u[j]) : nats v = u.toList.map f := by
  apply List.ext_getElem (by simp [nats])
  intro j h1 _
  simp only [nats, List.getElem_map, Vector.getElem_toList]
  exact h j (by simpa [nats] using h1)

/-- Four 32-bit words, each below `2^32`. This is proof-only evidence. -/
private structure Words4 (ws : List Nat) : Prop where
  /-- Every word is below `2^32`. -/
  words : Words ws
  /-- The list has four words. -/
  len : ws.length = 4

/-- Sixteen byte values, each below 256. This is proof-only evidence. -/
structure Bytes16 (bs : List Nat) : Prop where
  /-- The list has sixteen bytes. -/
  len : bs.length = 16
  /-- Every byte is below 256. -/
  lt : ∀ x ∈ bs, x < 256

/-- Four words are equal to four others below `2^32` when their numbers are. -/
private theorem eq_of_wordsNum {v w : List Nat} (hv : Words4 v) (hw : Words4 w)
    (h : wordsNum v = wordsNum w) : v = w := by
  have hlv := hv.len
  have hlw := hw.len
  match v, w, hlv, hlw with
  | [v0, v1, v2, v3], [w0, w1, w2, w3], _,
    _ =>
    have hv0 := hv.words v0 (by simp)
    have hv1 := hv.words v1 (by simp)
    have hv2 := hv.words v2 (by simp)
    have hv3 := hv.words v3 (by simp)
    have hw0 := hw.words w0 (by simp)
    have hw1 := hw.words w1 (by simp)
    have hw2 := hw.words w2 (by simp)
    have hw3 := hw.words w3 (by simp)
    simp only [wordsNum, List.foldr_cons, List.foldr_nil] at h
    simp only [List.cons.injEq, and_true]
    omega

/-- Four bytes are the bytes of their little-endian number. -/
theorem leBytes_leNum4 {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    leBytes 4 (leNum [a, b, c, d]) = [a, b, c, d] := by
  simp only [leBytes, leNum, List.foldr_cons, List.foldr_nil, List.cons.injEq, and_true]
  omega

/-- Sixteen bytes are the bytes of their four little-endian words. -/
theorem serialize_padWords (l : List Nat) (hl : l.length = 16) (hb : ∀ x ∈ l, x < 256) :
    serialize [padWord l 0, padWord l 4, padWord l 8, padWord l 12] = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15],
    _ =>
    have hlt :
      ∀ x, x ∈ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] → x < 256 :=
      hb
    simp only [serialize, padWord, List.flatMap_cons, List.flatMap_nil, List.getD_cons_zero,
      List.getD_cons_succ,
      leBytes_leNum4 (hlt b0 (by simp)) (hlt b1 (by simp)) (hlt b2 (by simp)) (hlt b3 (by simp)),
      leBytes_leNum4 (hlt b4 (by simp)) (hlt b5 (by simp)) (hlt b6 (by simp)) (hlt b7 (by simp)),
      leBytes_leNum4 (hlt b8 (by simp)) (hlt b9 (by simp)) (hlt b10 (by simp)) (hlt b11 (by simp)),
      leBytes_leNum4 (hlt b12 (by simp)) (hlt b13 (by simp)) (hlt b14 (by simp))
          (hlt b15 (by simp))]
    rfl

/-- The bytes of four words are sixteen given bytes exactly when each word is the little-endian
word of its four bytes. -/
private theorem serialize_eq_iff (ws l : List Nat) (hw : Words4 ws) (hl : Bytes16 l) :
    serialize ws = l ↔ ws = [padWord l 0, padWord l 4, padWord l 8, padWord l 12] := by
  have hp : Words4 [padWord l 0, padWord l 4, padWord l 8, padWord l 12] :=
    ⟨by
      simp only [Words, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) <;> exact padWord_lt l hl.lt _, rfl⟩
  constructor
  · intro h
    apply eq_of_wordsNum hw hp
    rw [← leNum_serialize _ hw.words, ← leNum_serialize _ hp.words, h,
      serialize_padWords l hl.len hl.lt]
  · rintro rfl
    exact serialize_padWords l hl.len hl.lt

/-! ## Decryption undoes encryption -/

/-- The encryption of an encryption under the same key, nonce and counter is the message: each
byte is added to the same byte of the key stream twice. -/
theorem encryptWords_encryptWords {kw nw : List Nat} (c : Nat) (msg : List Nat)
    (hkw : kw.length = 8) (hnw : nw.length = 3) :
    encryptWords kw c nw (encryptWords kw c nw msg) = msg := by
  have hlen := length_encryptWords c msg hkw hnw
  have hks : msg.length ≤ (keyStream kw c nw ((msg.length + 63) / 64)).length := by
    rw [length_keyStream c _ hkw hnw]
    omega
  apply List.ext_getElem (by rw [length_encryptWords c _ hkw hnw, hlen])
  intro i h1 h2
  simp only [encryptWords, List.getElem_zipWith, List.length_zipWith, Nat.min_eq_left hks]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ## Keys and nonces as fields -/

/-- The bytes of an array of little-endian fields of four bytes, in order, as the specification
reads them. -/
def fieldBytes {n : Nat} (v : Vector Millipede.Lib.LE4 n) : List Nat :=
  (v.toList.map fun f => f.bytes.toList.map UInt8.toNat).flatten

/-- An array of `n` fields has four bytes for each. -/
@[simp]
theorem length_fieldBytes {n : Nat} (v : Vector Millipede.Lib.LE4 n) :
    (fieldBytes v).length = 4 * n := by
  have h : ∀ l : List Millipede.Lib.LE4, (l.map fun _ => 4).sum = 4 * l.length := by
    intro l
    induction l <;> simp_all
    omega
  simpa [fieldBytes, List.length_flatten, Function.comp_def] using h v.toList

/-- The words of a list of bytes are one for each four of them. -/
theorem length_leWords : ∀ l : List Nat, (leWords l).length = l.length / 4
  | _ :: _ :: _ :: _ :: rest => by
    simp [leWords, length_leWords rest]
    omega
  | [] | [_] | [_, _] | [_, _, _] => by simp [leWords]

/-- Words read from an array of fields one field at a time are the specification's words of its
bytes, and each is below `2^32`. -/
theorem fields_words {n : Nat} (v : Vector Millipede.Lib.LE4 n) (w : Vector UInt64 n)
    (h : ∀ j (hj : j < n), w[j].toNat = Millipede.Lib.decodeLE v[j].bytes.toList) :
    nats w = leWords (fieldBytes v) ∧ Words (nats w) := by
  have hw : nats w = v.toList.map fun f => leNum (f.bytes.toList.map UInt8.toNat) :=
    nats_eq_map w v _ fun j hj => by rw [h j hj, decodeLE_eq_leNum]
  refine ⟨?_, ?_⟩
  · rw [hw, fieldBytes, leWords_flatten _ (by simp), List.map_map]
    rfl
  · rw [hw]
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨f, -, rfl⟩ := hx
    rw [Millipede.Lib.toList_four]
    have h0 := f.bytes[0].toNat_lt
    have h1 := f.bytes[1].toNat_lt
    have h2 := f.bytes[2].toNat_lt
    have h3 := f.bytes[3].toNat_lt
    simp only [List.map_cons, List.map_nil, leNum, List.foldr_cons, List.foldr_nil]
    omega

/-- A sealed message is the ciphertext and then the tag over it, for the words of the key and the
nonce. -/
theorem aeadSeal_eq {K N A P kw nw ct tg : List Nat} (hk : kw = leWords K) (hn : nw = leWords N)
    (hct : ct = encryptWords kw 1 nw P)
    (htg : tg = mac ((serialize (blockOf (stateOf kw 0 nw))).take 32) (macData A ct)) :
    aeadSeal K N A P = ct ++ tg := by
  subst_vars
  simp only [aeadSeal, tag, macKey, block, initState, encrypt]

/-- An opening is the decryption when the tag over the ciphertext is the tag received, for the words
of the key and the nonce. -/
theorem aeadOpen_eq (K N A C R kw nw tg : List Nat) (hk : kw = leWords K) (hn : nw = leWords N)
    (htg : tg = mac ((serialize (blockOf (stateOf kw 0 nw))).take 32) (macData A C)) :
    aeadOpen K N A C R = if tg = R then some (encryptWords kw 1 nw C) else none := by
  subst_vars
  simp only [aeadOpen, tag, macKey, block, initState, encrypt]
  split <;> simp_all

/-- A difference of words gathered with `|||` stays zero exactly while each word equals the word
it is compared with. -/
theorem or_xor_eq_zero (d a b : Nat) : d ||| (a ^^^ b) = 0 ↔ d = 0 ∧ a = b := by
  rw [Nat.or_eq_zero_iff]
  refine
    and_congr Iff.rfl
      ⟨fun h => ?_, fun h => by
        subst h
        exact Nat.xor_self a⟩
  have := congrArg (· ^^^ b) h
  simpa [Nat.xor_assoc] using this

/-- The same for words of 64 bits. -/
theorem or_xor_eq_zero64 (d a b : UInt64) : d ||| (a ^^^ b) = 0 ↔ d = 0 ∧ a = b := by
  simp only [← UInt64.toNat_inj, UInt64.toNat_or, UInt64.toNat_xor, UInt64.toNat_zero]
  exact or_xor_eq_zero _ _ _

/-- The bytes of a tag of four words are 16 bytes received exactly when each word is the
little-endian word of its four bytes, which is what comparing word by word checks. -/
theorem tags_match (tg : Vector UInt64 4) (R : List Nat) (hw : Words (nats tg)) (hR : Bytes16 R) :
    serialize (nats tg) = R ↔ ∀ j (h : j < 4), tg[j].toNat = padWord R (j * 4) := by
  rw [serialize_eq_iff _ _ ⟨hw, by simp [nats]⟩ hR, nats, Millipede.Lib.toList_four]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ j hj
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

end Millipede.Lib.Crypto.Rfc8439
