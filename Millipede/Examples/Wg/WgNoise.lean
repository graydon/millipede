module

public import Millipede.Lib.Crypto.AeadProof
public import Millipede.Lib.Crypto.Hkdf
public import Millipede.Lib.Crypto.X25519

/-!
# WireGuard's handshake as its initiator

This module computes the messages of WireGuard's handshake, the Noise pattern IKpsk2 over X25519,
BLAKE2s and ChaCha20-Poly1305, for the peer that starts it, in constant-time mode. `initiation`
writes the first message of 148 bytes, and `consume` checks the responder's message of 92 bytes and
derives the two keys of the transport from it. The primitives are those of `Examples/Crypto/Blake2s.lean`,
`Examples/Crypto/Hkdf.lean`, `Examples/Crypto/X25519.lean` and `Examples/Crypto/Aead.lean`.

A private key, a pre-shared key, a chaining key and the keys derived from them are secret inside
these functions. The transcript hash is public until the pre-shared key's output `τ` is mixed
into it, and its value after that is used only as the additional data of the response's empty
ciphertext, so `openEmpty` releases it. A release makes a function trusted, so each is a small
function: `openEmpty` releases the last hash, `X25519.publicKey` the public keys, and `X25519.isZero`
whether a shared secret is zero, which the handshake refuses.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead
  Millipede.Lib.Crypto.Blake2s Millipede.Lib.Crypto.X25519 Millipede.Lib.Crypto.Ct

/-- The public keys of the two peers. This is data. -/
public structure Statics where
  /-- the initiator's static public key -/
  pub : Arr UInt8 32
  /-- the responder's static public key -/
  peer : Arr UInt8 32
  deriving Data

/-! ## ChaCha20-Poly1305 with WireGuard's nonce -/

-- The low byte of `x`.
set_option mp.autoProve false in
public mp def lowByte (x : UInt64) ensures result = x % 256 : UInt8 := (x &&& 255).toUInt8

mp prove lowByte by
  mp_vcgen
  -- a word masked to its low byte is below 256, and is the word modulo 256
  all_goals
    try (
        exfalso
        rename_i h
        exact h (toNat_and_255_lt _))
  all_goals
    try (
        simp [lowByte.Post]
        exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_mod _ _))

-- Overwrite a 32-byte secret key with zeros.
set_option mp.autoProve false in
public mp def zeroizeKey (k : &mut Arr (Secret UInt8) 32) ensures ∀ j (h : j < 32), k'[j] = 0 :
  Unit := do
  for i in 0...<32
      invariant pref _ => ∀ j (h : j < 32), j < pref.length → k'[j] = 0 do
    k[i] := 0

mp prove zeroizeKey by
  mp_vcgen
  mp_case loop_entry =>
    exfalso
    simp only [List.length_nil] at *
    omega
  mp_case loop_step =>
    obtain ⟨heq, hlt⟩ := Range.split_eq hsplit
    simp only [Scalar.toNat, id, Nat.zero_add] at heq hlt
    all_goals try omega
    all_goals
      intro j hj hjp
      simp only [List.length_append, List.length_singleton] at hjp
      rw [Vector.getElem_set]
      split
      · rfl
      · exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [zeroizeKey.Post]
    intro j hj
    exact hinv j hj (by simp [Range.toList, Counter.ofNat, hj])
  all_goals try exact True.intro
  all_goals
    try (
        obtain ⟨heq, hlt⟩ := Range.split_eq hsplit
        simp only [Scalar.toNat, id, Nat.zero_add] at heq hlt
        omega)
  all_goals try omega

private theorem vector_toList_8 {α : Type} (v : Vector α 8) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp at hj1
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

private theorem vector_toList_32 {α : Type} (v : Vector α 32) :
    v.toList =
      [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13],
        v[14], v[15], v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23], v[24], v[25], v[26],
        v[27], v[28], v[29], v[30], v[31]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp at hj1
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
    21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

-- The key of the AEAD, eight little-endian fields of four bytes, from the 32 bytes of `k`.
set_option mp.autoProve false in
public mp def aeadKey (k : &Arr (Secret UInt8) 32) (out : &mut Arr (Secret LE4) 8) ensures
  Rfc8439.fieldBytes out' = k.toList.map UInt8.toNat : Unit := do
  for i in 0...<8
      invariant pref _ =>
      ∀ j (h : j < 8),
        j < pref.length →
          out'[j].bytes.toList.map UInt8.toNat =
            [k[4 * j].toNat, k[4 * j + 1].toNat, k[4 * j + 2].toNat, k[4 * j + 3].toNat] do
    out[i] := ⟨#v[k[4 * i], k[4 * i + 1], k[4 * i + 2], k[4 * i + 3]]⟩

mp prove aeadKey by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    intro j hj hl
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at hl
    rw [Vector.getElem_set]
    split
    · subst_vars
      simp
    · exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [aeadKey.Post, length_range_usize] at *
    have h8 :
      ∀ j (h : j < 8),
        out'[j].bytes.toList.map UInt8.toNat =
          [k[4 * j].toNat, k[4 * j + 1].toNat, k[4 * j + 2].toNat, k[4 * j + 3].toNat] :=
      fun j hj => hinv j hj hj
    simp only [Rfc8439.fieldBytes, vector_toList_8 out', vector_toList_32 k, List.map_cons,
      List.map_nil]
    simp only [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega), h8 4 (by omega),
      h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]
    rfl
  all_goals {
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [Scalar.toNat, Scalar.bound, id, sizeMax] at *
    omega
  }

/-- WireGuard's 12-byte ChaCha20-Poly1305 nonce for counter `c`: four zero bytes followed by
the 8-byte little-endian encoding of `c`. -/
@[expose]
public def wgNonceSpec (c : Nat) : List Nat :=
  [0, 0, 0, 0] ++ Rfc8439.leBytes 8 c

private theorem vector_toList_3 {α : Type} (v : Vector α 3) : v.toList = [v[0], v[1], v[2]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp at hj1
  match j with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

-- WireGuard's nonce for the counter `c`: four zero bytes and the counter's eight bytes,
-- little-endian.
set_option mp.autoProve false in
mp def nonceOf (c : UInt64) (out : &mut Arr LE4 3) ensures Rfc8439.fieldBytes out' = wgNonceSpec c :
  Unit := do
  out[0] := ⟨#v[0, 0, 0, 0]⟩
  out[1] := ⟨#v[lowByte c, lowByte (c >>> 8), lowByte (c >>> 16), lowByte (c >>> 24)]⟩
  out[2] := ⟨#v[lowByte (c >>> 32), lowByte (c >>> 40), lowByte (c >>> 48), lowByte (c >>> 56)]⟩

mp prove nonceOf by
  mp_vcgen
  mp_case
    post =>
    simp [nonceOf.Post, wgNonceSpec, Rfc8439.fieldBytes, Rfc8439.leBytes, vector_toList_3]
    simp [lowByte.Post, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at *
    refine
      ⟨h_lowByte, h_lowByte_2.trans (by omega), h_lowByte_3.trans (by omega),
        h_lowByte_4.trans (by omega), h_lowByte_5.trans (by omega), h_lowByte_6.trans (by omega),
        h_lowByte_7.trans (by omega), h_lowByte_8.trans (by omega)⟩
  all_goals try exact True.intro
  all_goals try simp_all

-- Seal `pt` with the additional data `aad` under `key` and the counter `c` into the front of
-- `out`, the plaintext's length and 16 bytes of tag: false when `out` has no room.
set_option mp.autoProve false in
public mp def sealMsg (key : &Arr (Secret UInt8) 32) (c : UInt64) (aad : &[UInt8])
  (pt : &[Secret UInt8]) (out : &mut [UInt8]) requires
  aad.len ≤ Aead.maxLen ∧ pt.len ≤ Aead.maxLen ∧ pt.len + 16 ≤ out.len ensures
  result = true →
    (out'.toList.take (pt.len + 16)).map UInt8.toNat =
      Rfc8439.aeadSeal (key.toList.map UInt8.toNat) (wgNonceSpec c) (aad.toList.map UInt8.toNat)
        (pt.toList.map UInt8.toNat) :
  Bool := do
  let mut kw : Arr (Secret LE4) 8 :=
    #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
      ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  nonceOf c (&mut nonce)
  match aeadSeal (&kw) (&nonce) aad pt out with
  | err _ =>
    return false
  | ok _ =>
    return true

mp prove sealMsg by
  mp_vcgen
  all_goals try have := aad.bounded
  all_goals try have := pt.bounded
  all_goals try have := out.bounded
  all_goals
    try
      simp only [sealMsg.Pre, sealMsg.Post, aeadKey.Post, nonceOf.Post, aeadSeal.Post, Slice.len,
        Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, List.drop_zero,
        Nat.sub_zero, Nat.add_zero, Nat.zero_add, and_self, ite_true, sizeMax] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
        intro h
        simp at h)
  all_goals
    try (
        intro _
        obtain ⟨hn, hseal⟩ := h_aeadSeal _ ‹_ = ok _›
        rw [h_aeadKey, h_nonceOf] at hseal
        simp_all [List.map_take])
  all_goals try simp_all

-- Open `ct` with the tag `tag` and the additional data `aad` under `key` and the counter `c` into
-- the front of `out`: false, with `out` as it was, when the tag does not hold or a length is
-- wrong.
set_option mp.autoProve false in
public mp def openMsg (key : &Arr (Secret UInt8) 32) (c : UInt64) (aad : &[UInt8]) (ct : &[UInt8])
  (tag : &[UInt8]) (out : &mut [Secret UInt8]) requires
  aad.len ≤ Aead.maxLen ∧ ct.len ≤ Aead.maxLen ∧ tag.len = 16 ∧ ct.len ≤ out.len ensures
  (result = true ↔
      (Rfc8439.aeadOpen (key.toList.map UInt8.toNat) (wgNonceSpec c) (aad.toList.map UInt8.toNat)
          (ct.toList.map UInt8.toNat) (tag.toList.map UInt8.toNat)).isSome) ∧
    (result = true →
      ∃ pt,
        Rfc8439.aeadOpen (key.toList.map UInt8.toNat) (wgNonceSpec c) (aad.toList.map UInt8.toNat)
              (ct.toList.map UInt8.toNat) (tag.toList.map UInt8.toNat) =
            some pt ∧
          (out'.toList.take ct.len).map UInt8.toNat = pt) ∧
    (result = false → out'.toList = out.toList) :
  Bool := do
  let mut kw : Arr (Secret LE4) 8 :=
    #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
      ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  nonceOf c (&mut nonce)
  match aeadOpen (&kw) (&nonce) aad ct tag out with
  | err _ =>
    return false
  | ok _ =>
    return true

mp prove openMsg by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        have := aad.bounded
        have := ct.bounded
        have := tag.bounded
        have := out.bounded
        simp only [sizeMax] at *
        omega)
  all_goals
    simp_all [openMsg.Pre, openMsg.Post, aeadKey.Post, nonceOf.Post, Aead.aeadOpen.Post, Slice.len]
  all_goals try omega
  all_goals
    try (
        refine ⟨_, rfl, ?_⟩
        simp_all [List.map_take])
  all_goals
    rcases h_aeadOpen.1 with h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact h

/-! ## The handshake -/

/-- Initial Noise chaining key for `Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s`. -/
@[expose]
public def chainStartCkSpec : List Nat :=
  Rfc7693.hash ("Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s".toList.map Char.toNat)

/-- Initial Noise transcript hash for responder static public key `peer`. -/
@[expose]
public def chainStartHSpec (peer : List Nat) : List Nat :=
  let h0 :=
    Rfc7693.hash (chainStartCkSpec ++ "WireGuard v1 zx2c4 Jason@zx2c4.com".toList.map Char.toNat)
  Rfc7693.hash (h0 ++ peer)

/-- Whether a key is all zeros. -/
@[expose]
public def isZeroBytes (k : List Nat) : Bool :=
  k.all (· == 0)

-- The chaining key and the hash every handshake starts from: the hash of the construction's name,
-- and the hash of that, the protocol's identifier and the responder's public key `peer`.
set_option mp.autoProve false in
public mp def chainStart (peer : &Arr UInt8 32) (ck : &mut Arr UInt8 32)
  (h : &mut Arr UInt8 32) ensures
  ck'.toList.map UInt8.toNat = chainStartCkSpec ∧
    h'.toList.map UInt8.toNat = chainStartHSpec (peer.toList.map UInt8.toNat) :
  Unit := do
  let construction : Arr UInt8 37 := "Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s"
  Blake2s.hash (&construction[0...<37]) (&mut ck)
  let ident : Arr UInt8 34 := "WireGuard v1 zx2c4 Jason@zx2c4.com"
  for i in 0...<32
      invariant pref _ => ∀ j (hj : j < 32), j < pref.length → h'[j] = ck[j] do
    h[i] := ck[i]
  Blake2s.mixHash (&mut h) (&ident[0...<34])
  Blake2s.mixHash (&mut h) (&peer[0...<32])

mp prove chainStart by
  mp_vcgen
  mp_case loop_entry =>
    exfalso
    try simp only [List.length_nil] at *
    omega
  mp_case loop_step =>
    have := Range.split_usize hsplit
    intro j hj hl
    try simp only [List.length_append, List.length_singleton] at hl
    rw [Vector.getElem_set]
    split
    · subst_vars
      rfl
    · exact hinv j hj (by omega)
  mp_case
    loop_exit =>
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      try simp only [chainStart.Post, chainStartCkSpec, chainStartHSpec, length_range_usize] at *
      have hvec : _ = _ := Vector.ext fun j hj => hinv j hj hj
      simp_all [Blake2s.hash.Post, Blake2s.mixHash.Post]
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try
      simp only [chainStart.Pre, Blake2s.hash.Pre, Blake2s.mixHash.Pre, Slice.len, Nat.zero_add,
        Nat.sub_zero, List.drop_zero, and_self, ite_true, sizeMax] at *
  all_goals try exact True.intro
  all_goals try decide
  all_goals try omega
  all_goals try simp_all [Vector.length_toList]

/-- The pure specification of `labelKey`: BLAKE2s of `label ++ pub`. -/
@[expose]
public def labelKeySpec (label : List Nat) (pub : List UInt8) : List Nat :=
  Rfc7693.hash (label ++ pub.map UInt8.toNat)

-- The key derived from an 8-byte domain label and a 32-byte public key.
set_option mp.autoProve false in
public mp def labelKey (label : &Arr UInt8 8) (pub : &Arr UInt8 32)
  (out : &mut Arr UInt8 32) ensures
  out'.toList.map UInt8.toNat = labelKeySpec (label.toList.map UInt8.toNat) pub.toList : Unit := do
  let mut buf : Arr UInt8 40 := .replicate _ 0
  for i in 0...<8
      invariant pref _ => ∀ j (h : j < 8), j < pref.length → buf'[j].toNat = label[j].toNat do
    buf[i] := label[i]
  for i in 0...<32
      invariant pref _ =>
      (∀ j (h : j < 8), buf'[j].toNat = label[j].toNat) ∧
        (∀ j (h : j < 32), j < pref.length → buf'[8 + j].toNat = pub[j].toNat) do
    buf[8 + i] := pub[i]
  Blake2s.hash (&buf[0...<40]) (&mut out)

/-- A 40-byte buffer holding `label` in bytes `0..8` and `pub` in bytes `8..40` maps to the
concatenation of their byte values. Proved by `List.ext_getElem` splitting on `j < 8`. -/
private theorem labelKey_buf_eq {label : Vector UInt8 8} {pub : Vector UInt8 32}
    {buf : Vector UInt8 40} (h1 : ∀ j (h : j < 8), buf[j].toNat = label[j].toNat)
    (h2 : ∀ j (h : j < 32), buf[8 + j].toNat = pub[j].toNat) :
    buf.toList.map UInt8.toNat = label.toList.map UInt8.toNat ++ pub.toList.map UInt8.toNat := by
  apply List.ext_getElem
  · simp
  · intro j hj1 _
    simp only [List.length_map, Vector.length_toList] at hj1
    simp only [List.getElem_map, Vector.getElem_toList]
    by_cases hj8 : j < 8
    · rw [List.getElem_append_left
          (by
            simp
            omega),
        List.getElem_map]
      exact h1 j hj8
    · rw [List.getElem_append_right
          (by
            simp
            omega),
        List.getElem_map]
      simpa [show 8 + (j - 8) = j by omega] using h2 (j - 8) (by omega)

mp prove labelKey by
  mp_vcgen
  mp_case
    loop_entry =>
    all_goals
      try (
          simp_all
          done)
    all_goals
      try simp only [length_range_usize, List.length_nil] at *
      exact ⟨fun j hj => hinv j hj (by omega), fun j _ hj => by omega⟩
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    all_goals
      try (
          intro j hj hl
          rw [Vector.getElem_set]
          split
          · subst_vars
            rfl
          · exact hinv j hj (by omega))
    all_goals
      refine ⟨fun j hj => ?_, fun j hj hl => ?_⟩
      · rw [Vector.getElem_set]
        split
        · omega
        · exact hinv.1 j hj
      · rw [Vector.getElem_set]
        split
        · have : j = pref.length := by omega
          subst this
          rfl
        · exact hinv.2 j hj (by omega)
  mp_case
    loop_exit =>
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      simp only [labelKey.Post, labelKeySpec, length_range_usize, Blake2s.hash.Post] at *
      obtain ⟨h1, h2⟩ := hinv
      rw [h_hash]
      congr 1
      rw [if_pos (by decide)] at *
      rw [‹x.toList = buf'.toList›]
      exact labelKey_buf_eq h1 fun j hj => h2 j hj hj
  all_goals try omega
  all_goals
    try (
        simp only [Blake2s.hash.Pre, Slice.len] at *
        rw [if_pos (by decide)] at *
        rw [‹x.toList = buf'.toList›]
        simp only [Vector.length_toList]
        omega)
  all_goals
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    try simp only [Scalar.toNat, Scalar.bound, id, sizeMax] at *
    omega

/-- The pure specification of `mac1Key`: BLAKE2s of `"mac1----" ++ pub`. -/
@[expose]
public def mac1KeySpec (pub : List UInt8) : List Nat :=
  labelKeySpec ("mac1----".toList.map Char.toNat) pub

/-- The pure specification of `mac1`: BLAKE2s-MAC of `msg` under `mac1Key pub`. -/
@[expose]
public def mac1Spec (pub : List UInt8) (msg : List UInt8) : List Nat :=
  Rfc7693.mac (mac1KeySpec pub) (msg.map UInt8.toNat)

-- The key of the first MAC of a handshake message to the peer whose public key is `pub`: the
-- hash of the label `mac1----` and the key.
set_option mp.autoProve false in
mp def mac1Key (pub : &Arr UInt8 32) (out : &mut Arr UInt8 32) ensures
  out'.toList.map UInt8.toNat = mac1KeySpec pub.toList : Unit := do
  let lbl : Arr UInt8 8 := "mac1----"
  labelKey (&lbl) (&pub) (&mut out)

mp prove mac1Key by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    simp only [mac1Key.Post, mac1KeySpec, labelKeySpec, labelKey.Post] at *
    rw [h_labelKey]
    congr 2

-- The first MAC of the handshake message `msg` to the peer whose public key is `pub`.
set_option mp.autoProve false in
public mp def mac1 (pub : &Arr UInt8 32) (msg : &[UInt8]) (out : &mut Arr UInt8 16) requires
  msg.len ≤ Blake2s.maxLen ensures out'.toList.map UInt8.toNat = mac1Spec pub.toList msg.toList :
  Unit := do
  let mut key : Arr UInt8 32 := .replicate _ 0
  mac1Key (&pub) (&mut key)
  mac (&key) msg (&mut out)

mp prove mac1 by
  mp_vcgen
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    simp_all [mac1.Pre, mac1.Post, mac1Spec, mac1Key.Post, Blake2s.mac.Pre, Blake2s.mac.Post,
      Slice.len, sizeMax]
  all_goals omega

/-- If every byte of a 32-byte key is zero, `isZeroBytes` returns `true`. Proved by unfolding
`List.all_eq_true` and indexing into `v`. -/
public theorem isZero_bytes_true {v : Vector UInt8 32} (h : ∀ i (hi : i < 32), v[i] = 0) :
    isZeroBytes (v.toList.map UInt8.toNat) = true := by
  simp only [isZeroBytes, List.all_eq_true, List.mem_map, beq_iff_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp [Vector.getElem_toList, h i (by simpa using hi)]

/-- If some byte of a 32-byte key is nonzero, `isZeroBytes` returns `false`. Proved by
contradicting `List.all_eq_true` at the nonzero witness index. -/
public theorem isZero_bytes_false {v : Vector UInt8 32} (h : ∃ i, ∃ (hi : i < 32), ¬v[i] = 0) :
    isZeroBytes (v.toList.map UInt8.toNat) = false := by
  simp only [isZeroBytes, List.all_eq_true, List.mem_map, beq_iff_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Bool.eq_false_iff, ne_eq]
  intro h_all
  obtain ⟨i, hi, hne⟩ := h
  have hmem : v[i] ∈ v.toList := by
    rw [← Vector.getElem_toList]
    exact List.getElem_mem (by simp [hi])
  exact hne (UInt8.toNat_inj.mp (by simpa using h_all v[i] hmem))

-- Mix the shared secret of `priv` and `pub` into the chaining key `ck`, and give the key of the
-- next AEAD in `k`: false, with `ck` and `k` as they were, when the shared secret is zero.
set_option mp.autoProve false in
public mp def mixDh (ck : &mut Arr (Secret UInt8) 32) (k : &mut Arr (Secret UInt8) 32)
  (priv : &Arr (Secret UInt8) 32) (pub : &Arr UInt8 32) ensures
  (result = true ↔
      isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) =
        false) ∧
    (result = true →
      [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
        Rfc7693.kdf (ck.toList.map UInt8.toNat)
          (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) 2) ∧
    (result = false → ck' = ck ∧ k' = k) :
  Bool := do
  let mut dh : Arr (Secret UInt8) 32 := .replicate _ 0
  x25519 (&mut dh) (&priv) (&pub)
  if isZero (&dh) then
    return false
  let prev : Arr (Secret UInt8) 32 := ck
  kdf2 (&prev) (&dh[0...<32]) (&mut ck) (&mut k)
  return true

private theorem mixDh_then_step {ck k priv pub dh : Vector UInt8 32}
    (hx :
      dh.toList.map UInt8.toNat =
        Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat))
    (hz : ∀ i (hi : i < 32), dh[i] = 0) : mixDh.Post ck k priv pub false ck k := by
  have htrue :
    isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) =
      true := by
    rw [← hx]
    exact isZero_bytes_true hz
  exact ⟨by simp [htrue], fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩

private theorem mixDh_else_step {ck k priv pub dh ck' k' : Vector UInt8 32}
    (hx :
      dh.toList.map UInt8.toNat =
        Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat))
    (hnz : ∃ i, ∃ (hi : i < 32), ¬dh[i] = 0)
    (hkdf :
      [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
        Rfc7693.kdf (ck.toList.map UInt8.toNat) (dh.toList.map UInt8.toNat) 2) :
    mixDh.Post ck k priv pub true ck' k' := by
  have hfalse :
    isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) =
      false := by
    rw [← hx]
    exact isZero_bytes_false hnz
  refine ⟨by simp [hfalse], fun _ => ?_, fun h => by simp at h⟩
  rw [← hx]
  exact hkdf

mp prove mixDh by
  mp_vcgen
  mp_case post.then =>
    simp only [x25519.Post, isZero.Post] at h_x25519 h_isZero
    exact
      mixDh_then_step h_x25519 fun i hi => by
        have h2 := (decide_eq_true_eq.mp (h_isZero.symm.trans h_then)) i hi
        rwa [getElem!_pos _ i hi] at h2
  mp_case
    post.else =>
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      simp only [x25519.Post, isZero.Post, kdf2.Post, Nat.sub_zero] at *
      refine mixDh_else_step h_x25519 ?_ ?_
      · have h2 := decide_eq_false_iff_not.mp (h_isZero.symm.trans (Bool.eq_false_iff.mpr h_else))
        exact
          Classical.byContradiction fun h_none =>
            h2 fun i hi => by
              rw [getElem!_pos _ i hi]
              exact Classical.byContradiction fun hne => h_none ⟨i, hi, hne⟩
      · rw [‹x.toList = _›] at h_kdf2
        exact h_kdf2
  all_goals try simp only [mixDh.Pre, x25519.Pre, isZero.Pre, kdf2.Pre, Slice.len] at *
  all_goals
    try (
        rw [‹x.toList = _›]
        simp)
  all_goals try exact True.intro
  all_goals try omega

/-! ## The lengths of the messages -/

/-- The length of a handshake initiation, the first message, in bytes. -/
public abbrev initiationLen : Nat :=
  148

/-- The length of a handshake response, the second message, in bytes. -/
public abbrev responseLen : Nat :=
  92

/-- The length of a cookie reply, which a responder under load sends instead, in bytes. -/
public abbrev cookieReplyLen : Nat :=
  64

/-! ## Shared byte-length lemmas -/

/-- Little-endian byte encoding produces `n` bytes. Proved by induction on `n`. -/
public theorem length_leBytes (n x : Nat) : (Rfc8439.leBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [Rfc8439.leBytes, ih]

/-- Serializing a list of 32-bit words yields four bytes per word. Proved by list induction. -/
public theorem length_serialize (ws : List Nat) :
    (Rfc8439.serialize ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws
    ih =>
    simp only [Rfc8439.serialize, List.flatMap_cons, List.length_append, length_leBytes,
      List.length_cons] at ih ⊢
    omega

/-- One BLAKE2s compression step produces an 8-word state. Proved by unfolding `Rfc7693.compress`. -/
public theorem length_compress {h m : List Nat} {t : Nat} {last : Bool} :
    (Rfc7693.compress h m t last).length = 8 := by simp [Rfc7693.compress]

/-- Iterating BLAKE2s block compression preserves the 8-word state length. Proved by induction on
the block count `n`. -/
public theorem length_blocks {total n t : Nat} {d h : List Nat} (hh : h.length = 8) :
    (Rfc7693.blocks total n t d h).length = 8 := by
  induction n generalizing t d h with
  | zero => exact hh
  | succ k ih =>
    apply ih
    exact length_compress

/-- The initial BLAKE2s chaining state has 8 words. Proved by unfolding `Rfc7693.initState`. -/
public theorem length_initState (kk nn : Nat) : (Rfc7693.initState kk nn).length = 8 := by
  simp [Rfc7693.initState, Rfc7693.iv]

/-- BLAKE2s outputs `outLen` bytes whenever `outLen ≤ 32`. Proved from the 32-byte serialized
state length and `List.length_take`. -/
public theorem length_blake2s (key input : List Nat) (outLen : Nat) (hout : outLen ≤ 32) :
    (Rfc7693.blake2s key input outLen).length = outLen := by
  simp only [Rfc7693.blake2s]
  rw [List.length_take, length_serialize, length_blocks (length_initState _ _)]
  omega

/-- BLAKE2s-MAC produces a 16-byte tag. Proved by instantiating `length_blake2s` at `16`. -/
public theorem length_mac (key input : List Nat) : (Rfc7693.mac key input).length = 16 :=
  length_blake2s key input 16 (by omega)

/-- BLAKE2s-HMAC produces a 32-byte output. Proved by instantiating `length_blake2s` at `32`. -/
public theorem length_hmac (key data : List Nat) : (Rfc7693.hmac key data).length = 32 :=
  length_blake2s _ _ 32 (by omega)

/-- Each of the `n` outputs of `Rfc7693.kdf` has length 32 bytes. Proved by induction on the
remaining output count in `Rfc7693.kdf.go`. -/
public theorem length_kdf_get (ck input : List Nat) (n j : Nat) (hj : j < n) :
    ((Rfc7693.kdf ck input n)[j]!).length = 32 := by
  simp only [Rfc7693.kdf]
  suffices h :
    ∀ (prk : List Nat) (m i : Nat) (prev : List Nat) (idx : Nat),
      idx < m → ((Rfc7693.kdf.go prk m i prev)[idx]!).length = 32
    by exact h _ n 1 [] j hj
  intro prk m i prev idx hidx
  induction m generalizing i prev idx with
  | zero => omega
  | succ k ih =>
    simp only [Rfc7693.kdf.go]
    cases idx with
    | zero => exact length_hmac _ _
    | succ idx' => exact ih (i + 1) _ idx' (by omega)

/-- A WireGuard ChaCha20-Poly1305 nonce has length 12 bytes. Proved by simplifying `wgNonceSpec`. -/
public theorem length_wgNonceSpec (n : Nat) : (wgNonceSpec n).length = 12 := by simp [wgNonceSpec]

/-! ## Shared `SliceFrame` and `NoiseStep` abstractions -/

/-- A negated boolean condition `¬(!b) = true` implies `b = true`. Proved by case split on `b`. -/
public theorem bool_not_bang {b : Bool} (h : ¬(!b) = true) : b = true := by cases b <;> simp_all

/-- Normalizes a slice-borrow equality to `x = (l.drop lo).take n`. Proved by case split on
whether the slice spans all of `l`. -/
public theorem slice_view_eq {α : Type} {lo n : Nat} {x l : List α} :
    (if lo = 0 ∧ n = l.length then x = l else x = List.take n (List.drop lo l)) ↔
      x = List.take n (List.drop lo l) := by
  by_cases h : lo = 0 ∧ n = l.length
  · simp [h]
  · simp [h]

/-- Normalizes a zero-offset slice-borrow equality to `x = l.take n`. Proved by case split on
whether the slice spans all of `l`. -/
public theorem slice_view_zero {α : Type} {n : Nat} {x l : List α} :
    (if n = l.length then x = l else x = List.take n l) ↔ x = List.take n l := by
  by_cases h : n = l.length
  · simp [h]
  · simp [h]

/-- The framing outcome of writing `bv` into `[lo, lo + bv.length)` of `out` to produce `a`:
prefix and suffix outside the window are preserved and the window equals `bv`.
This is proof-only evidence. -/
public structure SliceFrame {α : Type} {m : Nat} (out a : Vector α m) (lo : Nat) (bv : List α) :
    Prop where
  /-- bytes before `lo` are unchanged -/
  prefixEq : a.toList.take lo = out.toList.take lo
  /-- bytes in `[lo, lo + bv.length)` equal `bv` -/
  windowEq : (a.toList.drop lo).take bv.length = bv
  /-- bytes after `lo + bv.length` are unchanged -/
  suffixEq : a.toList.drop (lo + bv.length) = out.toList.drop (lo + bv.length)

/-- Derives `SliceFrame` from the conditional write-back equality produced by mutable slice
borrowing. Proved by splitting on full-buffer overwrite versus prefix-window-suffix splicing. -/
public theorem slice_write_frame {α : Type} {m lo n : Nat} {out a : Vector α m} {bv : List α}
    (hb : lo + n ≤ m ∧ bv.length = n)
    (ha :
      if lo = 0 ∧ n = m then a.toList = bv
      else a.toList = out.toList.take lo ++ bv ++ out.toList.drop (lo + n)) :
    SliceFrame out a lo bv := by
  rcases hb with ⟨hhi, hbv⟩
  by_cases hfull : lo = 0 ∧ n = m
  · simp only [hfull] at ha
    rcases hfull with ⟨rfl, rfl⟩
    refine ⟨by simp, ?_, ?_⟩
    · rw [ha, List.drop_zero, List.take_of_length_le (by omega)]
    · rw [ha, Nat.zero_add, hbv, List.drop_of_length_le (by omega),
        List.drop_of_length_le (by simp)]
  · simp only [hfull] at ha
    have htake : (out.toList.take lo).length = lo := by
      simp
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [ha, List.append_assoc, List.take_left' htake]
    · rw [ha, hbv, List.append_assoc, List.drop_left' htake, List.take_left' hbv]
    · rw [ha, hbv, List.drop_append_of_le_length (by simp [htake, hbv])]
      simp [htake, hbv]

/-- A byte vector whose elements were copied from `src[off + j]!` for `j < n` has `toList` equal
to `(src.drop off).take n`. Proved by `List.ext_getElem` using `getElem!_pos`. -/
public theorem vec_toList_of_copy {n off : Nat} {v : Vector UInt8 n} {src : List UInt8}
    (hlen : off + n ≤ src.length) (hcopy : ∀ j (hj : j < n), v[j] = src[off + j]!) :
    v.toList = (src.drop off).take n := by
  apply List.ext_getElem
  · simp
    omega
  · intro j hj _
    have hjn : j < n := by simpa using hj
    have h1 := hcopy j hjn
    rw [getElem!_pos src (off + j) (by omega)] at h1
    simpa [Vector.getElem_toList, List.getElem_take, List.getElem_drop] using h1

/-- Mapping `UInt8.toNat` over two byte lists is injective. Proved by list induction. -/
public theorem map_toNat_eq_iff (a b : List UInt8) :
    a.map UInt8.toNat = b.map UInt8.toNat ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys => simp [UInt8.toNat_inj, ih]

/-- Bitwise OR with a shifted upper part equals addition when the low part fits in `k` bits.
Proved by extensionality on `Nat.testBit`. -/
private theorem nat_or_mul_pow2 {x y k : Nat} (hx : x < 2 ^ k) :
    x ||| y * 2 ^ k = x + y * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.shiftLeft_eq y k, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq y k,
    Nat.add_comm x (y * 2 ^ k), Nat.mul_comm y (2 ^ k), Nat.testBit_two_pow_mul_add (b_lt := hx)]
  by_cases hi : i < k
  · simp [hi, show ¬(k ≤ i) by omega]
  · have hx0 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hx0, show k ≤ i by omega]

/-- Packing four bytes with little-endian shifts into a `UInt64` yields the base-256 sum. -/
public theorem u64_lor_le4_val (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.shiftLeft_eq,
    UInt64.reduceToNat, Nat.mod_eq_of_lt (show b1.toNat * 2 ^ 8 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b2.toNat * 2 ^ 16 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b3.toNat * 2 ^ 24 < 2 ^ 64 by omega)]
  rw [nat_or_mul_pow2 (k := 8) h0,
    nat_or_mul_pow2 (k := 16) (by omega : b0.toNat + b1.toNat * 2 ^ 8 < 2 ^ 16),
    nat_or_mul_pow2 (k := 24) (by omega : b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 < 2 ^ 24)]
  omega

/-- The first element of a 1-output KDF equals its `head!`. -/
public theorem kdf_head_eq_get0 (ck input : List Nat) :
    (Rfc7693.kdf ck input 1).head! = (Rfc7693.kdf ck input 1)[0]! :=
  rfl

/-- Sealing plaintext `pt` with a 32-byte key and 12-byte nonce produces `pt.length + 16` bytes. -/
public theorem length_aeadSeal {key nonce : List Nat} (aad pt : List Nat)
    (hkn : key.length = 32 ∧ nonce.length = 12) :
    (Rfc8439.aeadSeal key nonce aad pt).length = pt.length + 16 := by
  have hkw : (Rfc8439.leWords key).length = 8 := by rw [Rfc8439.length_leWords, hkn.1]
  have hnw : (Rfc8439.leWords nonce).length = 3 := by rw [Rfc8439.length_leWords, hkn.2]
  simp only [Rfc8439.aeadSeal, Rfc8439.encrypt, List.length_append,
    Rfc8439.length_encryptWords (Rfc8439.leWords key) 1 (Rfc8439.leWords nonce) pt hkw hnw,
    Rfc8439.tag, Rfc8439.mac, length_leBytes]

/-- Opening a `(m + 16)`-byte slice extracted from `msg` at `off` equals opening the mapped
ciphertext and tag slices of `msg`. -/
public theorem aeadOpenSlice_val {k n h0 : List Nat} {x msg : List UInt8} {off m : Nat}
    (hm : off + (m + 16) ≤ msg.length) (hx : x = (msg.drop off).take (m + 16)) :
    Rfc8439.aeadOpen k n h0 ((x.take m).map UInt8.toNat) (((x.drop m).take 16).map UInt8.toNat) =
      Rfc8439.aeadOpen k n h0 ((((msg.drop off).take (m + 16)).map UInt8.toNat).take m)
        ((((msg.drop off).take (m + 16)).map UInt8.toNat).drop m) := by
  subst hx
  have hlen : ((msg.drop off).take (m + 16)).length = m + 16 := by
    rw [List.length_take, List.length_drop]
    omega
  have hdrop :
    (((msg.drop off).take (m + 16)).drop m).take 16 = ((msg.drop off).take (m + 16)).drop m := by
    rw [List.take_of_length_le]
    rw [List.length_drop, hlen]
    omega
  rw [hdrop, List.map_take, List.map_drop]

/-- A failing boolean AEAD open verdict implies `Rfc8439.aeadOpen` returns `none`. -/
public theorem aeadOpen_none_of_false {a : Bool} {k n aad pt tag : List Nat}
    (hiff : a = true ↔ (Rfc8439.aeadOpen k n aad pt tag).isSome = true) (hnot : (!a) = true) :
    Rfc8439.aeadOpen k n aad pt tag = none := by
  cases heq : Rfc8439.aeadOpen k n aad pt tag with
  | none => rfl
  | some _ =>
    have ht := hiff.mpr (by simp [heq])
    simp [ht] at hnot

/-- A `Nat` range split `[0, n) = pref ++ i :: suff` gives `pref.length = i` and `i < n`. -/
public theorem range_split_eq {n : Nat} {pref suff : List Nat} {i : Nat}
    (h : ({ lo := 0, hi := n } : Range Nat).toList = pref ++ i :: suff) :
    pref.length = i ∧ i < n := by
  have hr : ({ lo := 0, hi := n } : Range Nat).toList = List.range n := by
    simp [Range.toList, Counter.ofNat, List.range_eq_range']
  have hi_mem : i ∈ List.range n := by
    rw [← hr, h]
    simp
  have hi_lt : i < n := List.mem_range.mp hi_mem
  have hmem : (List.range n)[pref.length]? = some i := by
    rw [← hr, h]
    simp
  have hlen : pref.length < n := by
    have := congrArg List.length h
    simp [hr] at this
    omega
  rw [List.getElem?_range hlen] at hmem
  injection hmem with h1
  exact ⟨h1, hi_lt⟩

/-- One step of a prefix-copy loop `v[i] := f i` extends the copy invariant from `pref` to
`pref ++ [i]`. -/
public theorem copy_loop_step {α : Type} {n k : Nat} {v : Vector α n} {f : (j : Nat) → j < n → α}
    (hk : k < n) (hinv : ∀ j (hj : j < n), j < k → v[j] = f j hj) :
    ∀ j (hj : j < n), j < k + 1 → (v.set k (f k hk))[j] = f j hj := by
  intro j hj hlt
  rw [Vector.getElem_set]
  split
  · subst_vars
    rfl
  · exact hinv j hj (by omega)

/-- A failing boolean DH-nonzero verdict implies `isZeroBytes dh = true`. -/
public theorem isZeroBytes_of_false {b : Bool} {dh : List Nat}
    (hiff : b = true ↔ isZeroBytes dh = false) (hnot : (!b) = true) : isZeroBytes dh = true := by
  cases hc : isZeroBytes dh with
  | true => rfl
  | false =>
    have ht := hiff.mpr hc
    simp [ht] at hnot

/-- Extracting component `0` and `1` from a 2-element list equality `[a, b] = xs`. -/
public theorem pair_eq_get01 {α : Type} [Inhabited α] {a b : α} {xs : List α} (h : [a, b] = xs) :
    a = xs[0]! ∧ b = xs[1]! := by exact ⟨congrArg (·[0]!) h, congrArg (·[1]!) h⟩

end Millipede.Examples.Wg

mp unit
