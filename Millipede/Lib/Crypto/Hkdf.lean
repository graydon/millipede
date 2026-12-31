module

public import Millipede.Lib.Crypto.Blake2s
public import Millipede.Lib.Crypto.Rfc7693
import Millipede.Lib.Crypto.AeadFacts

/-!
# HMAC-BLAKE2s and the key derivation of WireGuard

This module computes HMAC of RFC 2104 over BLAKE2s and the key derivation that WireGuard's
handshake builds on it, in constant-time mode. A key of HMAC is 32 bytes, the size of every
chaining key and hash of WireGuard, and it is padded with zeros to a block of 64 bytes. The
functions are generic over a label of secrecy like those of `Lib/Crypto/Blake2s.lean`, so a chaining
key derived from a secret stays secret and a public input flows in where a secret one may.

Every variable-length input is passed as a slice `&[Labeled ℓ UInt8]`, whose length is public
even when the slice views an array of secret bytes.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Blake2s

open Millipede Millipede.Lib.Crypto.Ct Millipede.Lib.Crypto.Rfc8439
variable {ℓ : Secrecy}

/-- The byte that pads HMAC's inner key, `ipad` of RFC 2104. -/
public abbrev ipad : UInt8 :=
  0x36

/-- The byte that pads HMAC's outer key, `opad` of RFC 2104. -/
public abbrev opad : UInt8 :=
  0x5c

/-- A prefix slice of a vector has `.toList` equal to `List.take len v.toList`. -/
private theorem span_slice_eq {n : Nat} {v : Vector UInt8 n} {len : Nat} (_ : len ≤ n)
    {s : Slice UInt8}
    (hs :
      if True ∧ len - 0 = n then s.toList = v.toList
      else s.toList = List.take (len - 0) (List.drop 0 v.toList)) :
    s.toList = List.take len v.toList := by
  simp only [Nat.sub_zero, List.drop_zero, true_and] at hs
  split at hs
  · next heq => rw [hs, heq, List.take_of_length_le (by simp)]
  · exact hs

/-- A full-list slice hypothesis gives `s.toList = l`. -/
private theorem full_slice_eq {α : Type} {l : List α} {s : Slice α}
    (hs : if True ∧ True then s.toList = l else s.toList = List.take l.length (List.drop 0 l)) :
    s.toList = l := by simpa using hs

/-- Splitting `head.take (64 + len)` at offset `64` recovers the 64-byte prefix and `len`-byte
suffix. -/
private theorem take_add_64_eq {head : Vector UInt8 128} {src : List UInt8}
    (hsuf : (head.toList.drop 64).take src.length = src) :
    head.toList.take (64 + src.length) = head.toList.take 64 ++ src := by rw [List.take_add, hsuf]

-- Fill the first 64 bytes of `head` with `key` zero-padded to 64 bytes and XORed with `pad`.
set_option mp.autoProve false in
mp def fillPaddedKey (key : &Arr (Labeled ℓ UInt8) hashLen) (pad : UInt8)
  (head : &mut Arr (Labeled ℓ UInt8) headCap) ensures
  (head'.toList.take blockLen).map UInt8.toNat =
    (key.toList.map UInt8.toNat ++ List.replicate hashLen 0).map (· ^^^ pad) :
  Unit := do
  for i in 0...<blockLen
      invariant pref _ =>
      ∀ j,
        j < blockLen →
          j < pref.length →
          head'[j]!.toNat = if j < hashLen then key[j]!.toNat ^^^ pad.toNat else pad.toNat do
    head[i] := if i < hashLen then key[i] ^^^ pad else pad

mp prove fillPaddedKey by
  mp_vcgen
  mp_case obligation =>
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    simp_all [Scalar.toNat_usize, sizeMax]
    try omega
  mp_case loop_entry => exact absurd ‹_ < [].length› (Nat.not_lt_zero _)
  mp_case loop_step.i.then =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    intro j hj hl
    simp only [decide_eq_true_eq, List.length_append, List.length_singleton,
      Nat.lt_succ_iff_lt_or_eq] at *
    rw [getElem!_pos _ j (by omega), Vector.getElem_set]
    split
    · subst_vars
      rw [ite_eq_left (by omega), UInt8.toNat_xor, getElem!_pos key _ (by omega)]
    · rw [← getElem!_pos _ j (by omega)]
      exact hinv j hj (by omega)
  mp_case loop_step.i.else =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    intro j hj hl
    simp only [decide_eq_true_eq, List.length_append, List.length_singleton,
      Nat.lt_succ_iff_lt_or_eq] at *
    rw [getElem!_pos _ j (by omega), Vector.getElem_set]
    split
    · subst_vars
      rw [ite_eq_right (by omega)]
    · rw [← getElem!_pos _ j (by omega)]
      exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [fillPaddedKey.Post, length_range_usize] at *
    apply List.ext_getElem (by simp)
    intro j hj1 _
    have hj64 : j < 64 := by simpa using hj1
    rw [List.getElem_map, List.getElem_take, Vector.getElem_toList, ← getElem!_pos _ j (by omega),
      hinv j hj64 hj64, List.getElem_map]
    by_cases hj32 : j < 32
    · have hl : j < (key.toList.map UInt8.toNat).length := by
        simp
        omega
      rw [ite_eq_left hj32, List.getElem_append_left hl, List.getElem_map, getElem!_pos key j hj32,
        Vector.getElem_toList]
    · have hr : (key.toList.map UInt8.toNat).length ≤ j := by
        simp
        omega
      rw [ite_eq_right hj32, List.getElem_append_right hr, List.getElem_replicate, Nat.zero_xor]

-- Copy `src` into `head[64..<64 + src.len]`, preserving the first 64 bytes of `head`.
set_option mp.autoProve false in
mp def copyBlockSuffix (src : &[Labeled ℓ UInt8])
  (head : &mut Arr (Labeled ℓ UInt8) headCap) requires src.len ≤ blockLen ensures
  head'.toList.take blockLen = head.toList.take blockLen ∧
    (head'.toList.drop blockLen).take src.len = src.toList :
  Unit := do
  for i in 0...<min src.len blockLen
      invariant pref _ =>
      head'.toList.take blockLen = head.toList.take blockLen ∧
        ∀ j, j < min pref.length src.len → head'[blockLen + j]! = src[j]! do
    head[blockLen + i] := src[i]

/-- Advance `copyBlockSuffix`'s suffix-copy invariant by one byte at offset `64 + k`. -/
private theorem copyBlockSuffix_step {src : Slice UInt8} {head head' : Vector UInt8 128} {k : Nat}
    (hk64 : k < 64) (hk : k < src.toList.length)
    (hinv :
      head'.toList.take 64 = head.toList.take 64 ∧
        ∀ j, j < min k src.toList.length → head'[64 + j]! = src[j]!) :
    (head'.set (64 + k) (src.toVector[k]'(by simpa [Slice.len] using hk)) (by omega)).toList.take
          64 =
        head.toList.take 64 ∧
      ∀ j,
        j < min (k + 1) src.toList.length →
          (head'.set (64 + k) (src.toVector[k]'(by simpa [Slice.len] using hk))
                (by omega))[64 + j]! =
            src[j]! := by
  obtain ⟨hpre, hsuf⟩ := hinv
  refine ⟨?_, ?_⟩
  · rw [Vector.toList_set, List.take_set_of_le (by omega), hpre]
  · intro j hj
    rw [Nat.min_eq_left (by omega)] at hj
    rw [getElem!_pos _ (64 + j) (by omega), Vector.getElem_set]
    split
    · have hjp : j = k := by omega
      subst hjp
      have hlt : j < src.len := by
        simp only [Slice.len]
        omega
      rw [getElem!_pos src j hlt]
      rfl
    · rw [← getElem!_pos _ (64 + j) (by omega)]
      have hjm : j < min k src.toList.length := by
        rw [Nat.min_eq_left (by omega)]
        omega
      exact hsuf j hjm

mp prove copyBlockSuffix by
  mp_vcgen
  mp_case obligation =>
    have := src.bounded
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    simp_all [copyBlockSuffix.Pre, Slice.len, Scalar.toNat_usize, sizeMax]
    try omega
  mp_case loop_entry =>
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.length_nil, Nat.zero_min] at hj
    exact absurd hj (Nat.not_lt_zero _)
  mp_case loop_step.i.then =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize] at *
    rw [show min 64 src.toList.length = min pref.length src.toList.length by omega]
    exact hinv
  mp_case loop_step.i.else =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, Nat.zero_add, List.length_append, List.length_singleton] at *
    exact copyBlockSuffix_step (by omega) (by omega) hinv
  mp_case
    loop_exit =>
    simp only [copyBlockSuffix.Pre, copyBlockSuffix.Post, Slice.len, length_range_usize] at *
    obtain ⟨hpre, hsuf⟩ := hinv
    refine ⟨hpre, ?_⟩
    apply List.ext_getElem
    · simp
      omega
    intro j hj1 _
    have hjl : j < src.toList.length := by simpa [Nat.min_eq_left h_pre] using hj1
    have hjm : j < min 64 src.toList.length := by
      rw [Nat.min_eq_right h_pre]
      exact hjl
    have hjs : j < src.len := by
      simp only [Slice.len]
      exact hjl
    rw [List.getElem_take, List.getElem_drop, Vector.getElem_toList, ←
      getElem!_pos _ (64 + j) (by omega), hsuf j hjm, getElem!_pos src j hjs]
    rfl

-- HMAC-BLAKE2s under `key` of the message that is `msg` followed by `tail`, 32 bytes into `out`:
-- the hash of the key padded with `opad` and the inner hash, which is the hash of the key padded
-- with `ipad` and the message.
set_option mp.autoProve false in
mp def hmacInto (key : &Arr (Labeled ℓ UInt8) hashLen) (msg : &[Labeled ℓ UInt8])
  (tail : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires
  msg.len ≤ blockLen ∧ tail.len ≤ maxLen ensures
  out'.toList.map UInt8.toNat =
    Rfc7693.hmac (key.toList.map UInt8.toNat) ((msg.toList ++ tail.toList).map UInt8.toNat) :
  Unit := do
  -- the inner hash: the padded key's block, then the message
  let mut head : Arr (Labeled ℓ UInt8) headCap := .replicate _ 0
  fillPaddedKey (&key) ipad (&mut head)
  copyBlockSuffix msg (&mut head)
  let mut st : Arr (Labeled ℓ UInt64) 8 := .replicate _ 0
  hashInto hashParam (&head[0...<blockLen + msg.len]) tail (&mut st)
  let mut inner : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  putHash (&st) (&mut inner)
  -- the outer hash: the padded key's block, then the inner hash
  fillPaddedKey (&key) opad (&mut head)
  copyBlockSuffix (&inner[0...<hashLen]) (&mut head)
  let none : Arr UInt8 1 := #v[0]
  hashInto hashParam (&head[0...<blockLen + hashLen]) (&none[0...<0]) (&mut st)
  putHash (&st) (&mut out)

/-- Postcondition evidence for `hmacInto`. This is mixed data and proof evidence. -/
private structure HmacPostEvidence (key : Vector UInt8 32) (msg tail : Slice UInt8)
    (out' : Vector UInt8 32) where
  /-- Inner padded-key buffer before suffix copy. -/
  head1 : Vector UInt8 128
  /-- Inner padded-key + message buffer after suffix copy. -/
  head2 : Vector UInt8 128
  /-- Message slice passed to `copyBlockSuffix`. -/
  smsg : Slice UInt8
  /-- Inner head slice passed to `hashInto`. -/
  shin : Slice UInt8
  /-- Tail slice passed to `hashInto`. -/
  stail : Slice UInt8
  /-- Inner 8-word hash state. -/
  st1 : Vector UInt64 8
  /-- Inner 32-byte digest. -/
  inner : Vector UInt8 32
  /-- Outer padded-key buffer before suffix copy. -/
  head3 : Vector UInt8 128
  /-- Outer padded-key + inner digest buffer after suffix copy. -/
  head4 : Vector UInt8 128
  /-- Inner digest slice passed to `copyBlockSuffix`. -/
  sinn : Slice UInt8
  /-- Outer head slice passed to `hashInto`. -/
  shout : Slice UInt8
  /-- Empty tail slice passed to outer `hashInto`. -/
  snil : Slice UInt8
  /-- Outer 8-word hash state. -/
  st2 : Vector UInt64 8
  /-- Inner `fillPaddedKey` contract. -/
  hpad1 :
    (head1.toList.take 64).map UInt8.toNat =
      (key.toList.map UInt8.toNat ++ List.replicate 32 0).map (· ^^^ ipad.toNat)
  /-- `smsg` matches `msg`. -/
  hsmsg : smsg.toList = msg.toList
  /-- Inner `copyBlockSuffix` preserves the 64-byte padded-key prefix. -/
  hcopy1_pre : head2.toList.take 64 = head1.toList.take 64
  /-- Inner `copyBlockSuffix` writes `smsg` at offset 64. -/
  hcopy1_suf : (head2.toList.drop 64).take smsg.toList.length = smsg.toList
  /-- `shin` is prefix `0..<64 + msg.len` of `head2`. -/
  hshin : shin.toList = head2.toList.take (64 + msg.toList.length)
  /-- `stail` matches `tail`. -/
  hstail : stail.toList = tail.toList
  /-- Inner `hashInto` contract. -/
  hhash1 :
    nats st1 =
      Rfc7693.blocks ((shin.toList ++ stail.toList).map UInt8.toNat).length
        (max 1 ((((shin.toList ++ stail.toList).map UInt8.toNat).length + 63) / 64)) 0
        ((shin.toList ++ stail.toList).map UInt8.toNat)
        ((word Rfc7693.iv 0 ^^^ hashParam.toNat) :: Rfc7693.iv.drop 1)
  /-- Inner `putHash` contract. -/
  hput1 : inner.toList.map UInt8.toNat = Rfc8439.serialize (nats st1)
  /-- Outer `fillPaddedKey` contract. -/
  hpad2 :
    (head3.toList.take 64).map UInt8.toNat =
      (key.toList.map UInt8.toNat ++ List.replicate 32 0).map (· ^^^ opad.toNat)
  /-- `sinn` matches `inner`. -/
  hsinn : sinn.toList = inner.toList
  /-- Outer `copyBlockSuffix` preserves the 64-byte padded-key prefix. -/
  hcopy2_pre : head4.toList.take 64 = head3.toList.take 64
  /-- Outer `copyBlockSuffix` writes `sinn` at offset 64. -/
  hcopy2_suf : (head4.toList.drop 64).take sinn.toList.length = sinn.toList
  /-- `shout` is prefix `0..<96` of `head4`. -/
  hshout : shout.toList = head4.toList.take 96
  /-- `snil` is empty. -/
  hsnil : snil.toList = []
  /-- Outer `hashInto` contract. -/
  hhash2 :
    nats st2 =
      Rfc7693.blocks ((shout.toList ++ snil.toList).map UInt8.toNat).length
        (max 1 ((((shout.toList ++ snil.toList).map UInt8.toNat).length + 63) / 64)) 0
        ((shout.toList ++ snil.toList).map UInt8.toNat)
        ((word Rfc7693.iv 0 ^^^ hashParam.toNat) :: Rfc7693.iv.drop 1)
  /-- Outer `putHash` contract. -/
  hput2 : out'.toList.map UInt8.toNat = Rfc8439.serialize (nats st2)

/-- Assemble the `hmacInto` postcondition from the inner and outer hash calls. -/
private theorem hmacInto_post {key : Vector UInt8 32} {msg tail : Slice UInt8}
    {out' : Vector UInt8 32} (ev : HmacPostEvidence key msg tail out') :
    out'.toList.map UInt8.toNat =
      Rfc7693.hmac (key.toList.map UInt8.toNat) ((msg.toList ++ tail.toList).map UInt8.toNat) := by
  have hinner := hashInto_putHash_eq ev.hhash1 ev.hput1
  have houter := hashInto_putHash_eq ev.hhash2 ev.hput2
  have hc1_suf := ev.hcopy1_suf
  rw [ev.hsmsg] at hc1_suf
  have hc2_suf := ev.hcopy2_suf
  rw [ev.hsinn] at hc2_suf
  have hhead_in :
    (ev.head2.toList.take (64 + msg.toList.length)).map UInt8.toNat =
      (key.toList.map UInt8.toNat ++ List.replicate 32 0).map (· ^^^ ipad.toNat) ++
        msg.toList.map UInt8.toNat := by
    rw [take_add_64_eq hc1_suf, List.map_append, ev.hcopy1_pre, ev.hpad1]
  have h96 : (96 : Nat) = 64 + ev.inner.toList.length := by simp
  have hhead_out :
    (ev.head4.toList.take 96).map UInt8.toNat =
      (key.toList.map UInt8.toNat ++ List.replicate 32 0).map (· ^^^ opad.toNat) ++
        ev.inner.toList.map UInt8.toNat := by
    rw [h96, take_add_64_eq hc2_suf, List.map_append, ev.hcopy2_pre, ev.hpad2]
  rw [ev.hshin, ev.hstail, List.map_append, hhead_in] at hinner
  rw [houter, ev.hshout, ev.hsnil, List.append_nil, List.map_append, hhead_out, hinner]
  simp only [Rfc7693.hmac, ipad, opad, UInt8.reduceToNat, List.length_map, Vector.length_toList,
    show 64 - 32 = 32 by decide, List.map_append, List.append_assoc]

mp prove hmacInto by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using msg.bounded⟩
  all_goals try exact ⟨by omega, by simpa [Slice.len] using tail.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case pre =>
    have := msg.bounded
    have := tail.bounded
    simp only [hmacInto.Pre, hashInto.Pre, copyBlockSuffix.Pre, putHash.Pre, fillPaddedKey.Pre,
      Slice.len, sizeMax, Scalar.toNat_usize] at *
    try
      have h1 :=
        span_slice_eq (by omega : 64 + msg.toList.length ≤ 128)
          ‹if True ∧ 64 + msg.toList.length - 0 = 128 then _ else _›
      have h2 := full_slice_eq ‹if True ∧ True then _ = Vector.toList tail.toVector else _›
      rw [h1, h2]
      simp only [List.length_take, Vector.length_toList, Slice.toList_toVector]
      omega
    try simp_all [Slice.toList_toVector]
    try omega
  mp_case
    post =>
    simp only [hmacInto.Pre, hmacInto.Post, fillPaddedKey.Post, copyBlockSuffix.Post, hashInto.Post,
      putHash.Post, Slice.len, Slice.toList_toVector] at *
    obtain ⟨hmsg_le, -⟩ := h_pre
    obtain ⟨-, hhash1⟩ := h_hashInto (by decide)
    obtain ⟨-, hhash2⟩ := h_hashInto_2 (by decide)
    have hshin :=
      span_slice_eq (by omega : 64 + msg.toList.length ≤ 128)
        ‹if True ∧ 64 + msg.toList.length - 0 = 128 then _ else _›
    have hsinn := span_slice_eq (by decide : 32 ≤ 32) ‹if True ∧ 32 - 0 = 32 then _ else _›
    rw [List.take_of_length_le (by simp)] at hsinn
    have hshout := span_slice_eq (by decide : 96 ≤ 128) ‹if True ∧ 96 - 0 = 128 then _ else _›
    have hsnil := span_slice_eq (by decide : 0 ≤ 1) ‹if True ∧ 0 - 0 = 1 then _ else _›
    rw [List.take_zero] at hsnil
    exact
      hmacInto_post
        { head1 := _, head2 := _, smsg := _, shin := _, stail := _, st1 := _, inner := _,
          head3 := _, head4 := _, sinn := _, shout := _, snil := _, st2 := _,
          hpad1 := h_fillPaddedKey,
          hsmsg := full_slice_eq ‹if True ∧ True then _ = msg.toList else _›,
          hcopy1_pre := h_copyBlockSuffix.1, hcopy1_suf := h_copyBlockSuffix.2, hshin := hshin,
          hstail := full_slice_eq ‹if True ∧ True then _ = tail.toList else _›, hhash1 := hhash1,
          hput1 := h_putHash, hpad2 := h_fillPaddedKey_2, hsinn := hsinn,
          hcopy2_pre := h_copyBlockSuffix_2.1, hcopy2_suf := h_copyBlockSuffix_2.2,
          hshout := hshout, hsnil := hsnil, hhash2 := hhash2, hput2 := h_putHash_2 }
  all_goals
    have := msg.bounded
    have := tail.bounded
    simp_all [hmacInto.Pre, hashInto.Pre, copyBlockSuffix.Pre, putHash.Pre, fillPaddedKey.Pre,
      Slice.len, sizeMax, Scalar.toNat_usize]
    try omega

-- HMAC-BLAKE2s of `data` under `key`, 32 bytes into `out`.
set_option mp.autoProve false in
public mp def hmac (key : &Arr (Labeled ℓ UInt8) hashLen) (data : &[Labeled ℓ UInt8])
  (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires data.len ≤ maxLen ensures
  out'.toList.map UInt8.toNat =
    Rfc7693.hmac (key.toList.map UInt8.toNat) (data.toList.map UInt8.toNat) :
  Unit := do
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&key) (&none[0...<0]) data (&mut out)

mp prove hmac by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using data.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case
    post =>
    simp only [hmac.Post, hmacInto.Post, Slice.toList_toVector, Nat.sub_zero, List.take_zero,
      and_self, show ¬(True ∧ 0 = 1) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.nil_append]
  all_goals
    have := data.bounded
    simp_all [hmac.Pre, hmacInto.Pre, Slice.len, sizeMax]
    try omega

-- The output after `prev` in the key derivation from `t0`: HMAC under `t0` of `prev` followed by
-- the byte `i`.
set_option mp.autoProve false in
mp def kdfNext (t0 : &Arr (Labeled ℓ UInt8) hashLen) (prev : &[Labeled ℓ UInt8]) (i : UInt8)
  (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires prev.len ≤ hashLen ensures
  out'.toList.map UInt8.toNat =
    Rfc7693.hmac (t0.toList.map UInt8.toNat) (prev.toList.map UInt8.toNat ++ [i]) :
  Unit := do
  let mut msg : Arr (Labeled ℓ UInt8) blockLen := .replicate _ 0
  for k in 0...<min prev.len hashLen
      invariant pref _ => ∀ j, j < prev.len → j < min pref.length prev.len → msg'[j]! = prev[j]! do
    msg[k] := prev[k]
  msg[prev.len] := i
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&t0) (&msg[0...<prev.len + 1]) (&none[0...<0]) (&mut out)

/-- Appending the single counter byte `i` after copying `prev` produces `prev.toList ++ [i]`. -/
private theorem take_prev_snoc {msg : Vector UInt8 64} {prev : Slice UInt8} {i : UInt8}
    (hlen : prev.toList.length ≤ 32) (hinv : ∀ j, j < prev.toList.length → msg[j]! = prev[j]!) :
    List.take (prev.toList.length + 1) (Vector.set msg prev.toList.length i (by omega)).toList =
      prev.toList ++ [i] := by
  apply List.ext_getElem
  · simp
    omega
  intro j hj1 _
  simp only [List.length_take, Vector.length_toList] at hj1
  rw [List.getElem_take, Vector.getElem_toList, Vector.getElem_set]
  split
  · subst_vars
    simp [List.getElem_append_right]
  · have hjp : j < prev.len := by
      simp only [Slice.len]
      omega
    rw [List.getElem_append_left (by omega), ← getElem!_pos _ j (by omega), hinv j (by omega),
      getElem!_pos prev j hjp]
    rfl

/-- Prefix-copy invariant for `kdfNext`: bytes below `k` match `prev`. -/
private def KdfCopyInv (prev : Slice UInt8) (msg : Vector UInt8 64) (k : Nat) : Prop :=
  ∀ j, j < prev.toList.length → j < min k prev.toList.length → msg[j]! = prev[j]!

/-- Index and length bounds for one byte step of `kdfNext`'s copy loop. This is proof-only
evidence. -/
private structure KdfCopyBounds (prev : Slice UInt8) (k : Nat) : Prop where
  /-- Current copy index lies within `prev`. -/
  kLt : k < prev.toList.length
  /-- Previous digest length fits in 32 bytes. -/
  lenLe : prev.toList.length ≤ 32

/-- Advance `kdfNext`'s prefix-copy loop invariant by one byte. -/
private theorem kdfNext_copy_step {prev : Slice UInt8} {msg : Vector UInt8 64} {k : Nat}
    (hb : KdfCopyBounds prev k) (hinv : KdfCopyInv prev msg k) :
    KdfCopyInv prev
      (msg.set k (prev.toVector[k]'(by simpa [Slice.len] using hb.kLt))
        (Nat.lt_of_lt_of_le hb.kLt (Nat.le_trans hb.lenLe (by decide))))
      (k + 1) := by
  have hk := hb.kLt
  have h32 := hb.lenLe
  intro j hj hl
  rw [Nat.min_eq_left (by omega)] at hl
  rw [getElem!_pos _ j (by omega), Vector.getElem_set]
  split
  · subst_vars
    have hlt : j < prev.len := by
      simp only [Slice.len]
      omega
    rw [getElem!_pos prev j hlt]
    rfl
  · rw [← getElem!_pos _ j (by omega)]
    have hjm : j < min k prev.toList.length := by
      rw [Nat.min_eq_left (by omega)]
      omega
    exact hinv j hj hjm

mp prove kdfNext by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using prev.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case obligation =>
    have := prev.bounded
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    simp_all [kdfNext.Pre, hmacInto.Pre, Slice.len, sizeMax]
    try omega
  mp_case loop_entry => exact absurd ‹_ < min [].length _› (by simp)
  mp_case pre =>
    have := prev.bounded
    simp only [kdfNext.Pre, hmacInto.Pre, Slice.len, sizeMax, Scalar.toNat_usize, true_and,
      Nat.sub_zero, List.drop_zero, List.take_zero, show ¬(0 = 1) by decide, ↓reduceIte] at *
    have hm := ‹if prev.toList.length + 1 = 64 then _ else _›
    rw [ite_eq_right (by omega)] at hm
    clear hinv h_pre
    rw [hm]
    simp_all only [List.length_take, Vector.length_toList, List.length_nil]
    omega
  mp_case loop_step.k.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, length_range_usize, kdfNext.Pre, Slice.len] at *
    intro j hj hl
    rw [show min 32 prev.toList.length = min pref.length prev.toList.length by omega] at hl
    exact hinv j hj hl
  mp_case loop_step.k.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, Nat.zero_add, List.length_append, List.length_singleton,
      kdfNext.Pre, Slice.len] at *
    exact kdfNext_copy_step ⟨by omega, h_pre⟩ hinv
  mp_case
    loop_exit.k =>
    simp only [kdfNext.Post, kdfNext.Pre, hmacInto.Post, Slice.len, length_range_usize, true_and,
      Nat.sub_zero, List.drop_zero, List.take_zero, show ¬(0 = 1) by decide, ↓reduceIte] at *
    have hm := ‹if prev.toList.length + 1 = 64 then _ else _›
    rw [ite_eq_right (by omega)] at hm
    have hprev_msg :=
      take_prev_snoc (i := i) h_pre fun j hj => by
        have hjm : j < min 32 prev.toList.length := by
          rw [Nat.min_eq_right h_pre]
          exact hj
        exact hinv j hj hjm
    rw [h_hmacInto, hm, hprev_msg]
    clear hinv h_hmacInto hm hprev_msg
    simp_all only [List.map_append, List.map_cons, List.map_nil, List.append_nil]

-- The key `τ₀` of the key derivation: HMAC under `key` of `input`.
set_option mp.autoProve false in
mp def kdfKey (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
  (t0 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen ensures
  t0'.toList.map UInt8.toNat =
    Rfc7693.hmac (key.toList.map UInt8.toNat) (input.toList.map UInt8.toNat) :
  Unit := do
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&key) input (&none[0...<0]) (&mut t0)

mp prove kdfKey by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using input.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case
    post =>
    simp only [kdfKey.Post, hmacInto.Post, Slice.toList_toVector, Nat.sub_zero, List.drop_zero,
      List.take_zero, and_self, show ¬(True ∧ 0 = 1) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.append_nil]
  all_goals
    have := input.bounded
    simp_all [kdfKey.Pre, hmacInto.Pre, Slice.len, sizeMax]
    try omega

-- The key derivation of WireGuard with one output: `t1` from the chaining key `key` and `input`.
set_option mp.autoProve false in
public mp def kdf1 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
  (t1 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen ensures
  [t1'.toList.map UInt8.toNat] =
    Rfc7693.kdf (key.toList.map UInt8.toNat) (input.toList.map UInt8.toNat) 1 :
  Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)

mp prove kdf1 by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using input.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case
    post =>
    simp only [kdf1.Post, kdfKey.Post, kdfNext.Post, Slice.toList_toVector, Nat.sub_zero,
      List.drop_zero, List.take_zero, and_self, show ¬(True ∧ 0 = 32) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.map_nil, List.nil_append, UInt8.reduceToNat]
    simp [Rfc7693.kdf, Rfc7693.kdf.go]
  all_goals
    have := input.bounded
    simp_all [kdf1.Pre, kdfKey.Pre, kdfNext.Pre, Slice.len, sizeMax]
    try omega

-- The key derivation of WireGuard with two outputs, `t1` and `t2`.
set_option mp.autoProve false in
public mp def kdf2 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
  (t1 t2 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen ensures
  [t1'.toList.map UInt8.toNat, t2'.toList.map UInt8.toNat] =
    Rfc7693.kdf (key.toList.map UInt8.toNat) (input.toList.map UInt8.toNat) 2 :
  Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)
  kdfNext (&t0) (&t1[0...<hashLen]) 2 (&mut t2)

mp prove kdf2 by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using input.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case
    post =>
    simp only [kdf2.Post, kdfKey.Post, kdfNext.Post, Slice.toList_toVector, Nat.sub_zero,
      List.drop_zero, List.take_zero, and_self, show ¬(True ∧ 0 = 32) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.map_nil, List.nil_append, UInt8.reduceToNat]
    simp [Rfc7693.kdf, Rfc7693.kdf.go]
  all_goals
    have := input.bounded
    simp_all [kdf2.Pre, kdfKey.Pre, kdfNext.Pre, Slice.len, sizeMax]
    try omega

-- The key derivation of WireGuard with three outputs, `t1`, `t2` and `t3`.
set_option mp.autoProve false in
public mp def kdf3 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
  (t1 t2 t3 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen ensures
  [t1'.toList.map UInt8.toNat, t2'.toList.map UInt8.toNat, t3'.toList.map UInt8.toNat] =
    Rfc7693.kdf (key.toList.map UInt8.toNat) (input.toList.map UInt8.toNat) 3 :
  Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)
  kdfNext (&t0) (&t1[0...<hashLen]) 2 (&mut t2)
  kdfNext (&t0) (&t2[0...<hashLen]) 3 (&mut t3)

mp prove kdf3 by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using input.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case
    post =>
    simp only [kdf3.Post, kdfKey.Post, kdfNext.Post, Slice.toList_toVector, Nat.sub_zero,
      List.drop_zero, List.take_zero, and_self, show ¬(True ∧ 0 = 32) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.map_nil, List.nil_append, UInt8.reduceToNat]
    simp [Rfc7693.kdf, Rfc7693.kdf.go]
  all_goals
    have := input.bounded
    simp_all [kdf3.Pre, kdfKey.Pre, kdfNext.Pre, Slice.len, sizeMax]
    try omega

end Millipede.Lib.Crypto.Blake2s

mp unit
