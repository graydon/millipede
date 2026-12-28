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

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead Millipede.Lib.Crypto.Blake2s
  Millipede.Lib.Crypto.X25519 Millipede.Lib.Crypto.Ct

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
  all_goals first
    | (exfalso; rename_i h; exact h (toNat_and_255_lt _))
    | (simp [lowByte.Post]; exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_mod _ _))

-- Overwrite a 32-byte secret key with zeros.
set_option mp.autoProve false in
public mp def zeroizeKey (k : &mut Arr (Secret UInt8) 32)
    ensures ∀ j (h : j < 32), k'[j] = 0 : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ j (h : j < 32), j < pref.length → k'[j] = 0 do
    k[i] := 0

mp prove zeroizeKey by
  mp_vcgen
  mp_case loop_entry =>
    exfalso
    simp only [List.length_nil] at *
    omega
  mp_case loop_step =>
    first
      | (obtain ⟨heq, hlt⟩ := Range.split_eq hsplit
         simp only [Scalar.toNat, id, Nat.zero_add] at heq hlt
         omega)
      | (obtain ⟨heq, hlt⟩ := Range.split_eq hsplit
         simp only [Scalar.toNat, id, Nat.zero_add] at heq hlt
         intro j hj hjp
         simp only [List.length_append, List.length_singleton] at hjp
         rw [Vector.getElem_set]
         split
         · rfl
         · exact hinv j hj (by omega))
  mp_case loop_exit =>
    simp only [zeroizeKey.Post]
    intro j hj
    exact hinv j hj (by simp [Range.toList, Counter.ofNat, hj])
  all_goals first
    | exact True.intro
    | (obtain ⟨heq, hlt⟩ := Range.split_eq hsplit
       simp only [Scalar.toNat, id, Nat.zero_add] at heq hlt
       omega)
    | omega

private theorem vector_toList_8 {α : Type} (v : Vector α 8) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp at hj1
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

private theorem vector_toList_32 {α : Type} (v : Vector α 32) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
      v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
      v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
      v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp at hj1
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

-- The key of the AEAD, eight little-endian fields of four bytes, from the 32 bytes of `k`.
set_option mp.autoProve false in
public mp def aeadKey (k : &Arr (Secret UInt8) 32) (out : &mut Arr (Secret LE4) 8)
    ensures Rfc8439.fieldBytes out' = k.toList.map UInt8.toNat : Unit := do
  for i in 0...<8 invariant pref _ =>
      ∀ j (h : j < 8), j < pref.length →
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
    · subst_vars; simp
    · exact hinv j hj (by omega)
  mp_case loop_exit =>
    simp only [aeadKey.Post, length_range_usize] at *
    have h8 : ∀ j (h : j < 8), out'[j].bytes.toList.map UInt8.toNat =
        [k[4 * j].toNat, k[4 * j + 1].toNat, k[4 * j + 2].toNat, k[4 * j + 3].toNat] :=
      fun j hj => hinv j hj hj
    simp only [Rfc8439.fieldBytes, vector_toList_8 out', vector_toList_32 k,
      List.map_cons, List.map_nil]
    simp only [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega),
      h8 4 (by omega), h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]
    rfl
  all_goals {
    have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [Scalar.toNat, Scalar.bound, id, sizeMax] at *
    omega
  }

/-- WireGuard's 12-byte ChaCha20-Poly1305 nonce for counter `c`: four zero bytes followed by
the 8-byte little-endian encoding of `c`. -/
@[expose] public def wgNonceSpec (c : Nat) : List Nat :=
  [0, 0, 0, 0] ++ Rfc8439.leBytes 8 c

private theorem vector_toList_3 {α : Type} (v : Vector α 3) :
    v.toList = [v[0], v[1], v[2]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp at hj1
  match j with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

-- WireGuard's nonce for the counter `c`: four zero bytes and the counter's eight bytes,
-- little-endian.
set_option mp.autoProve false in
mp def nonceOf (c : UInt64) (out : &mut Arr LE4 3)
    ensures Rfc8439.fieldBytes out' = wgNonceSpec c : Unit := do
  out[0] := ⟨#v[0, 0, 0, 0]⟩
  out[1] := ⟨#v[lowByte c, lowByte (c >>> 8), lowByte (c >>> 16), lowByte (c >>> 24)]⟩
  out[2] := ⟨#v[lowByte (c >>> 32), lowByte (c >>> 40), lowByte (c >>> 48), lowByte (c >>> 56)]⟩

mp prove nonceOf by
  mp_vcgen
  mp_case post =>
    simp [nonceOf.Post, wgNonceSpec, Rfc8439.fieldBytes, Rfc8439.leBytes, vector_toList_3]
    simp [lowByte.Post, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at *
    refine ⟨h_lowByte, h_lowByte_2.trans (by omega), h_lowByte_3.trans (by omega),
      h_lowByte_4.trans (by omega), h_lowByte_5.trans (by omega), h_lowByte_6.trans (by omega),
      h_lowByte_7.trans (by omega), h_lowByte_8.trans (by omega)⟩
  all_goals first | exact True.intro | simp_all

-- Seal `pt` with the additional data `aad` under `key` and the counter `c` into the front of
-- `out`, the plaintext's length and 16 bytes of tag: false when `out` has no room.
set_option mp.autoProve false in
public mp def sealMsg (key : &Arr (Secret UInt8) 32) (c : UInt64) (aad : &[UInt8])
    (pt : &[Secret UInt8]) (out : &mut [UInt8])
    requires aad.len ≤ Aead.maxLen ∧ pt.len ≤ Aead.maxLen ∧ pt.len + 16 ≤ out.len
    ensures result = true → (out'.toList.take (pt.len + 16)).map UInt8.toNat =
      Rfc8439.aeadSeal (key.toList.map UInt8.toNat) (wgNonceSpec c)
        (aad.toList.map UInt8.toNat) (pt.toList.map UInt8.toNat) : Bool := do
  let mut kw : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  nonceOf c (&mut nonce)
  match aeadSeal (&kw) (&nonce) aad pt out with
  | err _ => return false
  | ok _ => return true

mp prove sealMsg by
  mp_vcgen
  all_goals
    (try have := aad.bounded)
    (try have := pt.bounded)
    (try have := out.bounded)
    (try simp only [sealMsg.Pre, sealMsg.Post, aeadKey.Post, nonceOf.Post,
      aeadSeal.Post, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, List.drop_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      and_self, ite_true, sizeMax] at *)
    first | done | exact True.intro | omega | (simp_all; done) |
      (intro h; simp at h) |
      (intro _
       obtain ⟨hn, hseal⟩ := h_aeadSeal _ ‹_ = ok _›
       rw [h_aeadKey, h_nonceOf] at hseal
       simp_all [List.map_take])

-- Open `ct` with the tag `tag` and the additional data `aad` under `key` and the counter `c` into
-- the front of `out`: false, with `out` as it was, when the tag does not hold or a length is
-- wrong.
set_option mp.autoProve false in
public mp def openMsg (key : &Arr (Secret UInt8) 32) (c : UInt64) (aad : &[UInt8]) (ct : &[UInt8])
    (tag : &[UInt8]) (out : &mut [Secret UInt8])
    requires aad.len ≤ Aead.maxLen ∧ ct.len ≤ Aead.maxLen ∧ tag.len = 16 ∧ ct.len ≤ out.len
    ensures (result = true ↔
        (Rfc8439.aeadOpen (key.toList.map UInt8.toNat) (wgNonceSpec c)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (tag.toList.map UInt8.toNat)).isSome) ∧
      (result = true → ∃ pt,
        Rfc8439.aeadOpen (key.toList.map UInt8.toNat) (wgNonceSpec c)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (tag.toList.map UInt8.toNat) = some pt ∧
        (out'.toList.take ct.len).map UInt8.toNat = pt) ∧
      (result = false → out'.toList = out.toList) : Bool := do
  let mut kw : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  nonceOf c (&mut nonce)
  match aeadOpen (&kw) (&nonce) aad ct tag out with
  | err _ => return false
  | ok _ => return true

mp prove openMsg by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (have := aad.bounded; have := ct.bounded; have := tag.bounded; have := out.bounded;
       simp only [sizeMax] at *; omega)
    | {
        simp_all [openMsg.Pre, openMsg.Post, aeadKey.Post, nonceOf.Post, Aead.aeadOpen.Post,
          Slice.len]
        try omega
        try {
          refine ⟨_, rfl, ?_⟩
          simp_all [List.map_take]
        }
        try { rcases h_aeadOpen.1 with h | h | h | h <;> first | (exfalso; omega) | exact h }
      }

/-! ## The handshake -/

/-- Initial Noise chaining key for `Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s`. -/
@[expose] public def chainStartCkSpec : List Nat :=
  Rfc7693.hash ("Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s".toList.map Char.toNat)

/-- Initial Noise transcript hash for responder static public key `peer`. -/
@[expose] public def chainStartHSpec (peer : List Nat) : List Nat :=
  let h0 := Rfc7693.hash
    (chainStartCkSpec ++ "WireGuard v1 zx2c4 Jason@zx2c4.com".toList.map Char.toNat)
  Rfc7693.hash (h0 ++ peer)

/-- Whether a key is all zeros. -/
@[expose] public def isZeroBytes (k : List Nat) : Bool :=
  k.all (· == 0)

-- The chaining key and the hash every handshake starts from: the hash of the construction's name,
-- and the hash of that, the protocol's identifier and the responder's public key `peer`.
set_option mp.autoProve false in
public mp def chainStart (peer : &Arr UInt8 32) (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32)
    ensures ck'.toList.map UInt8.toNat = chainStartCkSpec ∧
      h'.toList.map UInt8.toNat = chainStartHSpec (peer.toList.map UInt8.toNat) : Unit := do
  let construction : Arr UInt8 37 := "Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s"
  Blake2s.hash (&construction[0...<37]) (&mut ck)
  let ident : Arr UInt8 34 := "WireGuard v1 zx2c4 Jason@zx2c4.com"
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → h'[j] = ck[j] do
    h[i] := ck[i]
  Blake2s.mixHash (&mut h) (&ident[0...<34])
  Blake2s.mixHash (&mut h) (&peer[0...<32])

mp prove chainStart by
  mp_vcgen
  mp_case loop_entry =>
    exfalso; (try simp only [List.length_nil] at *); omega
  mp_case loop_step =>
    have := Range.split_usize hsplit
    intro j hj hl
    (try simp only [List.length_append, List.length_singleton] at hl)
    rw [Vector.getElem_set]
    split
    · subst_vars; rfl
    · exact hinv j hj (by omega)
  mp_case loop_exit =>
    first
      | (simp only [sizeMax]; omega)
      | ((try simp only [chainStart.Post, chainStartCkSpec, chainStartHSpec, length_range_usize] at *)
         have hvec : _ = _ := Vector.ext fun j hj => hinv j hj hj
         simp_all [Blake2s.hash.Post, Blake2s.mixHash.Post])
  all_goals
    (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
    (try simp only [chainStart.Pre, Blake2s.hash.Pre, Blake2s.mixHash.Pre,
      Slice.len, Nat.zero_add, Nat.sub_zero, List.drop_zero, and_self, ite_true,
      sizeMax] at *)
    first | done | exact True.intro | decide | omega |
      simp_all [Vector.length_toList]

/-- The pure specification of `labelKey`: BLAKE2s of `label ++ pub`. -/
@[expose] public def labelKeySpec (label : List Nat) (pub : List UInt8) : List Nat :=
  Rfc7693.hash (label ++ pub.map UInt8.toNat)

-- The key derived from an 8-byte domain label and a 32-byte public key.
set_option mp.autoProve false in
public mp def labelKey (label : &Arr UInt8 8) (pub : &Arr UInt8 32) (out : &mut Arr UInt8 32)
    ensures out'.toList.map UInt8.toNat = labelKeySpec (label.toList.map UInt8.toNat) pub.toList :
    Unit := do
  let mut buf : Arr UInt8 40 := .replicate _ 0
  for i in 0...<8 invariant pref _ =>
      ∀ j (h : j < 8), j < pref.length → buf'[j].toNat = label[j].toNat do
    buf[i] := label[i]
  for i in 0...<32 invariant pref _ =>
      (∀ j (h : j < 8), buf'[j].toNat = label[j].toNat) ∧
      (∀ j (h : j < 32), j < pref.length → buf'[8 + j].toNat = pub[j].toNat) do
    buf[8 + i] := pub[i]
  Blake2s.hash (&buf[0...<40]) (&mut out)

mp prove labelKey by
  mp_vcgen
  mp_case loop_entry =>
    first
      | (simp_all; done)
      | (try simp only [length_range_usize, List.length_nil] at *
         exact ⟨fun j hj => hinv j hj (by omega), fun j _ hj => by omega⟩)
  mp_case loop_step =>
    first
      | (intro j hj hl
         obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         simp only [List.length_append, List.length_singleton] at hl
         rw [Vector.getElem_set]
         split
         · subst_vars; rfl
         · exact hinv j hj (by omega))
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         simp only [List.length_append, List.length_singleton] at *
         refine ⟨fun j hj => ?_, fun j hj hl => ?_⟩
         · rw [Vector.getElem_set]
           split
           · omega
           · exact hinv.1 j hj
         · rw [Vector.getElem_set]
           split
           · have : j = pref.length := by omega
             subst this; rfl
           · exact hinv.2 j hj (by omega))
  mp_case loop_exit =>
    first
      | (simp only [sizeMax]; omega)
      | (simp only [labelKey.Post, labelKeySpec, length_range_usize, Blake2s.hash.Post] at *
         obtain ⟨h1, h2⟩ := hinv
         rw [h_hash]
         congr 1
         rw [if_pos (by decide)] at *
         rw [‹x.toList = buf'.toList›]
         apply List.ext_getElem (by simp only [List.length_map, List.length_append, Vector.length_toList])
         intro j hj1 _
         try simp only [List.length_map, Vector.length_toList] at hj1
         try simp only [List.getElem_map, Vector.getElem_toList]
         by_cases hj8 : j < 8
         · rw [List.getElem_append_left (by simp only [List.length_map, Vector.length_toList]; omega),
             List.getElem_map]
           exact h1 j hj8
         · rw [List.getElem_append_right (by simp only [List.length_map, Vector.length_toList]; omega),
             List.getElem_map]
           have hj32 : j - 8 < 32 := by omega
           simpa [show 8 + (j - 8) = j by omega] using h2 (j - 8) hj32 (by omega))
  all_goals first
    | omega
    | {
        simp only [Blake2s.hash.Pre, Slice.len] at *
        rw [if_pos (by decide)] at *
        rw [‹x.toList = buf'.toList›]
        simp only [Vector.length_toList]
        omega
      }
    | {
        have := Range.split_usize ‹_ = _ ++ _ :: _›
        try simp only [Scalar.toNat, Scalar.bound, id, sizeMax] at *
        omega
      }

/-- The pure specification of `mac1Key`: BLAKE2s of `"mac1----" ++ pub`. -/
@[expose] public def mac1KeySpec (pub : List UInt8) : List Nat :=
  labelKeySpec ("mac1----".toList.map Char.toNat) pub

/-- The pure specification of `mac1`: BLAKE2s-MAC of `msg` under `mac1Key pub`. -/
@[expose] public def mac1Spec (pub : List UInt8) (msg : List UInt8) : List Nat :=
  Rfc7693.mac (mac1KeySpec pub) (msg.map UInt8.toNat)

-- The key of the first MAC of a handshake message to the peer whose public key is `pub`: the
-- hash of the label `mac1----` and the key.
set_option mp.autoProve false in
mp def mac1Key (pub : &Arr UInt8 32) (out : &mut Arr UInt8 32)
    ensures out'.toList.map UInt8.toNat = mac1KeySpec pub.toList : Unit := do
  let lbl : Arr UInt8 8 := "mac1----"
  labelKey (&lbl) (&pub) (&mut out)

mp prove mac1Key by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (simp only [mac1Key.Post, mac1KeySpec, labelKeySpec, labelKey.Post] at *
       rw [h_labelKey]
       congr 2)

-- The first MAC of the handshake message `msg` to the peer whose public key is `pub`.
set_option mp.autoProve false in
public mp def mac1 (pub : &Arr UInt8 32) (msg : &[UInt8]) (out : &mut Arr UInt8 16)
    requires msg.len ≤ Blake2s.maxLen
    ensures out'.toList.map UInt8.toNat = mac1Spec pub.toList msg.toList : Unit := do
  let mut key : Arr UInt8 32 := .replicate _ 0
  mac1Key (&pub) (&mut key)
  mac (&key) msg (&mut out)

mp prove mac1 by
  mp_vcgen
  all_goals first
    | exact True.intro
    | omega
    | (simp_all [mac1.Pre, mac1.Post, mac1Spec, mac1Key.Post, Blake2s.mac.Pre, Blake2s.mac.Post,
         Slice.len, sizeMax]; all_goals omega)

public theorem isZero_bytes_true {v : Vector UInt8 32} (h : ∀ i (hi : i < 32), v[i] = 0) :
    isZeroBytes (v.toList.map UInt8.toNat) = true := by
  simp only [isZeroBytes, List.all_eq_true, List.mem_map, beq_iff_eq, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp [Vector.getElem_toList, h i (by simpa using hi)]

public theorem isZero_bytes_false {v : Vector UInt8 32} (h : ∃ i, ∃ (hi : i < 32), ¬ v[i] = 0) :
    isZeroBytes (v.toList.map UInt8.toNat) = false := by
  simp only [isZeroBytes, List.all_eq_true, List.mem_map, beq_iff_eq, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Bool.eq_false_iff, ne_eq]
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
    (priv : &Arr (Secret UInt8) 32) (pub : &Arr UInt8 32)
    ensures (result = true ↔
        isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) =
          false) ∧
      (result = true →
        [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
          Rfc7693.kdf (ck.toList.map UInt8.toNat)
            (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) 2) ∧
      (result = false → ck' = ck ∧ k' = k) : Bool := do
  let mut dh : Arr (Secret UInt8) 32 := .replicate _ 0
  x25519 (&mut dh) (&priv) (&pub)
  if isZero (&dh) then
    return false
  let prev : Arr (Secret UInt8) 32 := ck
  kdf2 (&prev) (&dh[0...<32]) (&mut ck) (&mut k)
  return true

private theorem mixDh_then_helper {ck k priv pub dh : Vector UInt8 32}
    (hx : dh.toList.map UInt8.toNat =
      Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat))
    (hz : ∀ i (hi : i < 32), dh[i] = 0) :
    mixDh.Post ck k priv pub false ck k := by
  have htrue : isZeroBytes
      (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) = true := by
    rw [← hx]; exact isZero_bytes_true hz
  exact ⟨by simp [htrue], fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩

private theorem mixDh_else_helper {ck k priv pub dh ck' k' : Vector UInt8 32}
    (hx : dh.toList.map UInt8.toNat =
      Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat))
    (hnz : ∃ i, ∃ (hi : i < 32), ¬ dh[i] = 0)
    (hkdf : [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
      Rfc7693.kdf (ck.toList.map UInt8.toNat) (dh.toList.map UInt8.toNat) 2) :
    mixDh.Post ck k priv pub true ck' k' := by
  have hfalse : isZeroBytes
      (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) = false := by
    rw [← hx]; exact isZero_bytes_false hnz
  exact ⟨by simp [hfalse], fun _ => by rw [← hx]; exact hkdf, fun h => by simp at h⟩

mp prove mixDh by
  mp_vcgen
  mp_case post.then =>
    simp only [x25519.Post, isZero.Post] at h_x25519 h_isZero
    exact mixDh_then_helper h_x25519 fun i hi => by
      have h2 := (decide_eq_true_eq.mp (h_isZero.symm.trans h_then)) i hi
      rwa [getElem!_pos _ i hi] at h2
  mp_case post.else =>
    first
      | (simp only [sizeMax]; omega)
      | (simp only [x25519.Post, isZero.Post, kdf2.Post, Nat.sub_zero] at *
         refine mixDh_else_helper h_x25519 ?_ ?_
         · have h2 := decide_eq_false_iff_not.mp (h_isZero.symm.trans (Bool.eq_false_iff.mpr h_else))
           exact Classical.byContradiction fun h_none => h2 fun i hi => by
             rw [getElem!_pos _ i hi]
             exact Classical.byContradiction fun hne => h_none ⟨i, hi, hne⟩
         · rw [‹x.toList = _›] at h_kdf2
           exact h_kdf2)
  all_goals (
    (try simp only [mixDh.Pre, x25519.Pre, isZero.Pre, kdf2.Pre, Slice.len] at *)
    (try (rw [‹x.toList = _›]; simp))
    first | done | exact True.intro | omega)

/-! ## The lengths of the messages -/

/-- The length of a handshake initiation, the first message, in bytes. -/
public abbrev initiationLen : Nat := 148
/-- The length of a handshake response, the second message, in bytes. -/
public abbrev responseLen : Nat := 92
/-- The length of a cookie reply, which a responder under load sends instead, in bytes. -/
public abbrev cookieReplyLen : Nat := 64

/-! ## Shared byte-length lemmas -/

public theorem length_leBytes (n x : Nat) : (Rfc8439.leBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [Rfc8439.leBytes, ih]

public theorem length_serialize (ws : List Nat) :
    (Rfc8439.serialize ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [Rfc8439.serialize, List.flatMap_cons, List.length_append, length_leBytes,
      List.length_cons] at ih ⊢
    omega

public theorem length_compress (h m : List Nat) (t : Nat) (last : Bool) :
    (Rfc7693.compress h m t last).length = 8 := by
  simp [Rfc7693.compress]

public theorem length_blocks (total n t : Nat) (d h : List Nat) (hh : h.length = 8) :
    (Rfc7693.blocks total n t d h).length = 8 := by
  induction n generalizing t d h with
  | zero => exact hh
  | succ k ih => exact ih _ _ _ (length_compress _ _ _ _)

public theorem length_initState (kk nn : Nat) :
    (Rfc7693.initState kk nn).length = 8 := by
  simp [Rfc7693.initState, Rfc7693.iv]

public theorem length_blake2s (key input : List Nat) (outLen : Nat)
    (hout : outLen ≤ 32) : (Rfc7693.blake2s key input outLen).length = outLen := by
  simp only [Rfc7693.blake2s]
  rw [List.length_take, length_serialize, length_blocks _ _ _ _ _ (length_initState _ _)]
  omega

public theorem length_mac (key input : List Nat) : (Rfc7693.mac key input).length = 16 :=
  length_blake2s key input 16 (by omega)

public theorem length_hmac (key data : List Nat) : (Rfc7693.hmac key data).length = 32 :=
  length_blake2s _ _ 32 (by omega)

public theorem length_kdf_get (ck input : List Nat) (n j : Nat) (hj : j < n) :
    ((Rfc7693.kdf ck input n)[j]!).length = 32 := by
  simp only [Rfc7693.kdf]
  suffices h : ∀ (prk : List Nat) (m i : Nat) (prev : List Nat) (idx : Nat), idx < m →
      ((Rfc7693.kdf.go prk m i prev)[idx]!).length = 32 by
    exact h _ n 1 [] j hj
  intro prk m i prev idx hidx
  induction m generalizing i prev idx with
  | zero => omega
  | succ k ih =>
    simp only [Rfc7693.kdf.go]
    cases idx with
    | zero => exact length_hmac _ _
    | succ idx' => exact ih (i + 1) _ idx' (by omega)

public theorem length_wgNonceSpec (n : Nat) : (wgNonceSpec n).length = 12 := by
  simp [wgNonceSpec]

end Millipede.Examples.Wg

mp unit
