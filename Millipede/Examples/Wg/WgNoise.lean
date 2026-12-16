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
function: `storeKey` releases a key the peer keeps between steps, `openEmpty` the last hash,
`X25519.publicKey` the public keys, and `X25519.isZero` whether a shared secret is zero, which the
handshake refuses.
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

-- The bytes of the key `k` in `out`, released. A peer keeps the keys it derives in its root
-- between steps, and a variable has one label, so a root holding a secret key would make every
-- field of it secret, the datagrams and counters with them, and no step could branch on those.
public mp def storeKey (k : &Arr (Secret UInt8) 32) (out : &mut Arr UInt8 32) : Unit := do
  for i in 0...<32 do
    out[i] := declassify k[i]

-- The key of the AEAD, eight little-endian fields of four bytes, from the 32 bytes of `k`.
public mp def aeadKey (k : &Arr (Secret UInt8) 32) (out : &mut Arr (Secret LE4) 8) : Unit := do
  for i in 0...<8 do
    out[i] := ⟨#v[k[4 * i], k[4 * i + 1], k[4 * i + 2], k[4 * i + 3]]⟩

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

-- The key of the first MAC of a handshake message to the peer whose public key is `pub`: the
-- hash of the label `mac1----` and the key.
mp def mac1Key (pub : &Arr UInt8 32) (out : &mut Arr UInt8 32) : Unit := do
  let mut buf : Arr UInt8 40 := "mac1----" ++ .replicate _ 0
  for i in 0...<32 do
    buf[8 + i] := pub[i]
  Blake2s.hash (&buf[0...<40]) (&mut out)

-- The first MAC of the handshake message `msg` to the peer whose public key is `pub`.
public mp def mac1 (pub : &Arr UInt8 32) (msg : &[UInt8]) (out : &mut Arr UInt8 16)
    requires msg.len ≤ Blake2s.maxLen : Unit := do
  let mut key : Arr UInt8 32 := .replicate _ 0
  mac1Key (&pub) (&mut key)
  mac (&key) msg (&mut out)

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
