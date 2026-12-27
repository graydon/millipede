module

public import Millipede.Examples.Crypto.Aead
public import Millipede.Examples.Crypto.Hkdf
public import Millipede.Examples.Crypto.X25519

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

open Millipede Millipede.Lib Millipede.Examples.Aead Millipede.Examples.Blake2s
  Millipede.Examples.X25519 Millipede.Examples.Ct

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

-- WireGuard's nonce for the counter `c`: four zero bytes and the counter's eight bytes,
-- little-endian.
mp def nonceOf (c : UInt64) (out : &mut Arr LE4 3) : Unit := do
  out[0] := ⟨#v[0, 0, 0, 0]⟩
  out[1] := ⟨#v[lowByte c, lowByte (c >>> 8), lowByte (c >>> 16), lowByte (c >>> 24)]⟩
  out[2] := ⟨#v[lowByte (c >>> 32), lowByte (c >>> 40), lowByte (c >>> 48), lowByte (c >>> 56)]⟩


-- Seal `pt` with the additional data `aad` under `key` and the counter `c` into the front of
-- `out`, the plaintext's length and 16 bytes of tag: false when `out` has no room.
public mp def sealMsg (key : &Arr (Secret UInt8) 32) (c : UInt64) (aad : &[UInt8]) (pt : &[Secret UInt8])
    (out : &mut [UInt8]) : Bool := do
  let mut kw : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  nonceOf c (&mut nonce)
  match aeadSeal (&kw) (&nonce) aad pt out with
  | err _ => return false
  | ok _ => return true

-- Open `ct` with the tag `tag` and the additional data `aad` under `key` and the counter `c` into
-- the front of `out`: false, with `out` as it was, when the tag does not hold or a length is
-- wrong.
public mp def openMsg (key : &Arr (Secret UInt8) 32) (c : UInt64) (aad : &[UInt8]) (ct : &[UInt8])
    (tag : &[UInt8]) (out : &mut [Secret UInt8]) : Bool := do
  let mut kw : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  nonceOf c (&mut nonce)
  match aeadOpen (&kw) (&nonce) aad ct tag out with
  | err _ => return false
  | ok _ => return true

/-! ## The handshake -/

-- The chaining key and the hash every handshake starts from: the hash of the construction's name,
-- and the hash of that, the protocol's identifier and the responder's public key `peer`.
public mp def chainStart (peer : &Arr UInt8 32) (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32) :
    Unit := do
  let construction : Arr UInt8 37 := "Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s"
  Blake2s.hash (&construction[0...<37]) (&mut ck)
  let ident : Arr UInt8 34 := "WireGuard v1 zx2c4 Jason@zx2c4.com"
  for i in 0...<32 do
    h[i] := ck[i]
  Blake2s.mixHash (&mut h) (&ident[0...<34])
  Blake2s.mixHash (&mut h) (&peer[0...<32])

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

-- Mix the shared secret of `priv` and `pub` into the chaining key `ck`, and give the key of the
-- next AEAD in `k`: false, with `ck` and `k` as they were, when the shared secret is zero.
public mp def mixDh (ck : &mut Arr (Secret UInt8) 32) (k : &mut Arr (Secret UInt8) 32)
    (priv : &Arr (Secret UInt8) 32) (pub : &Arr UInt8 32) : Bool := do
  let mut dh : Arr (Secret UInt8) 32 := .replicate _ 0
  x25519 (&mut dh) (&priv) (&pub)
  if isZero (&dh) then
    return false
  let prev : Arr (Secret UInt8) 32 := ck
  kdf2 (&prev) (&dh[0...<32]) (&mut ck) (&mut k)
  return true

/-! ## The lengths of the messages -/

/-- The length of a handshake initiation, the first message, in bytes. -/
public abbrev initiationLen : Nat := 148
/-- The length of a handshake response, the second message, in bytes. -/
public abbrev responseLen : Nat := 92
/-- The length of a cookie reply, which a responder under load sends instead, in bytes. -/
public abbrev cookieReplyLen : Nat := 64

end Millipede.Examples.Wg

mp unit
