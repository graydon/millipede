module

public import Millipede.Examples.WgNoise

/-!
# WireGuard's cookies

A responder under load answers a handshake message with a cookie reply instead of doing the work of
the handshake, and asks for the cookie back in the second MAC of the next message, so that only a
sender that can receive at its address makes the responder compute. This module holds the
cryptography of that exchange, in constant-time mode. A cookie is the MAC of the sender's address
under a secret that the responder changes every two minutes, `makeCookie`. A cookie reply carries it
sealed with XChaCha20-Poly1305 under `cookieKey`, the hash of the label `cookie--` and the
responder's public key, with the first MAC of the message it answers as additional data, so only
the sender of that message can open it, which `sealCookie` and `openCookie` do. `mac2Of` computes
the second MAC of a message from a cookie, and `mac1Ok` and `mac2Ok` check the two MACs of a
message received.

XChaCha20-Poly1305 is the AEAD of `Examples/Aead.lean` under a key that HChaCha20 derives from the
key and the first 16 bytes of a nonce of 24, with the last 8 bytes of the nonce as the nonce of the
AEAD. `hchacha20` is built from the ChaCha20 state and rounds of `Examples/CtA.lean`: the state of
the key, with the nonce's first 16 bytes where the block counter and the nonce go, after its twenty
rounds and without the final sum, gives its first and last four words as the subkey.

Nothing here is proved; the corpus `cookie` of `scripts/test-examples.sh` checks HChaCha20 and
XChaCha20-Poly1305 against the vectors of draft-irtf-cfrg-xchacha-03 and against Python's hashlib
with OpenSSL's ChaCha20-Poly1305, and the MACs against hashlib. `openCookie` releases the cookie it
opens, because the peer keeps it in its root between steps.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Examples.Aead Millipede.Examples.Blake2s
  Millipede.Examples.Ct

/-! ## XChaCha20-Poly1305 -/

-- The subkey of HChaCha20 of the key `key` and the first 16 bytes of `nonce` into `out`.
mp def hchacha20 (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24)
    (out : &mut Arr (Secret UInt8) 32) : Unit := do
  let mut kf : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kf)
  let mut kw : Arr (Secret UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  keyWords (&kf) (&mut kw)
  let nf : Arr LE4 3 := #v[⟨#v[nonce[4], nonce[5], nonce[6], nonce[7]]⟩,
    ⟨#v[nonce[8], nonce[9], nonce[10], nonce[11]]⟩, ⟨#v[nonce[12], nonce[13], nonce[14], nonce[15]]⟩]
  let mut nw : Arr UInt64 3 := #v[0, 0, 0]
  nonceWords (&nf) (&mut nw)
  let counter := nonce[0].toUInt64 ||| (nonce[1].toUInt64 <<< 8) ||| (nonce[2].toUInt64 <<< 16) |||
    (nonce[3].toUInt64 <<< 24)
  let mut s : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  chachaState (&kw) counter (&nw) (&mut s)
  doubleRounds (&mut s)
  let words : Arr (Secret UInt64) 8 := #v[s[0], s[1], s[2], s[3], s[12], s[13], s[14], s[15]]
  putHash (&words) (&mut out)

-- The key of the AEAD and its nonce of 12 bytes for XChaCha20-Poly1305 under `key` and `nonce`:
-- the subkey of HChaCha20, and four zero bytes followed by the last 8 bytes of `nonce`.
mp def xParams (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24)
    (kf : &mut Arr (Secret LE4) 8) (nf : &mut Arr LE4 3) : Unit := do
  let mut sub : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  hchacha20 (&key) (&nonce) (&mut sub)
  aeadKey (&sub) (&mut kf)
  nf := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[nonce[16], nonce[17], nonce[18], nonce[19]]⟩,
    ⟨#v[nonce[20], nonce[21], nonce[22], nonce[23]]⟩]

-- Seal `pt` with the additional data `aad` under `key` and the nonce of 24 bytes `nonce` into the
-- front of `out`, the ciphertext and its tag of 16 bytes: false when `out` has no room or an input
-- is too long.
mp def xaeadSeal (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24) (aad : &[UInt8])
    (pt : &[Secret UInt8]) (out : &mut [UInt8]) : Bool := do
  let mut kf : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  let mut nf : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  xParams (&key) (&nonce) (&mut kf) (&mut nf)
  match aeadSeal (&kf) (&nf) aad pt out with
  | err _ => return false
  | ok _ => return true

-- Open `ct` with the tag `tag` and the additional data `aad` under `key` and the nonce of 24 bytes
-- `nonce` into the front of `out`: false, with `out` as it was, when the tag does not hold or a
-- length is wrong.
mp def xaeadOpen (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24) (aad : &[UInt8])
    (ct : &[UInt8]) (tag : &[UInt8]) (out : &mut [Secret UInt8]) : Bool := do
  let mut kf : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  let mut nf : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  xParams (&key) (&nonce) (&mut kf) (&mut nf)
  match aeadOpen (&kf) (&nf) aad ct tag out with
  | err _ => return false
  | ok _ => return true

/-! ## Cookies -/

-- The key that seals the cookies of the peer whose public key is `pub`: the hash of the label
-- `cookie--` and the key.
mp def cookieKey (pub : &Arr UInt8 32) (out : &mut Arr UInt8 32) : Unit := do
  let mut buf : Arr UInt8 40 := #v['c', 'o', 'o', 'k', 'i', 'e', '-', '-', 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<32 do
    buf[8 + i] := pub[i]
  Blake2s.hash (&buf[0...<40]) (&mut out)

-- The cookie of the sender whose `sockaddr_in` is `addr` under the responder's changing secret
-- `secret`: the MAC of its IPv4 address followed by its port.
mp def makeCookie (secret : &Arr UInt8 32) (addr : &Arr UInt8 16) (out : &mut Arr UInt8 16) :
    Unit := do
  let msg : Arr UInt8 6 := #v[addr[4], addr[5], addr[6], addr[7], addr[2], addr[3]]
  Blake2s.mac (&secret) (&msg[0...<6]) (&mut out)

-- Seal the cookie `cookie` under the cookie key `key` and the nonce `nonce`, with the first MAC
-- `mac1` of the message it answers as additional data, into `out`: false when it cannot be sealed.
mp def sealCookie (key : &Arr UInt8 32) (nonce : &Arr UInt8 24) (cookie : &Arr UInt8 16)
    (mac1 : &Arr UInt8 16) (out : &mut Arr UInt8 32) : Bool := do
  return xaeadSeal (&key) (&nonce) (&mac1[0...<16]) (&cookie[0...<16]) (&mut out[0...<32])

-- Open the cookie reply `reply` of 64 bytes under the cookie key `key`, with the first MAC `mac1`
-- of the message it answers as additional data, into `cookie`: false, with `cookie` as it was,
-- when its length is wrong or its tag does not hold. The cookie is released, since the peer keeps
-- it between steps to send its MAC back, and the cookie is opened into a local array, which only a
-- function that releases may lend.
mp def openCookie (key : &Arr UInt8 32) (reply : &[UInt8]) (mac1 : &Arr UInt8 16)
    (cookie : &mut Arr UInt8 16) : Bool := do
  if reply.len != 64 then
    return false
  let mut nonce : Arr UInt8 24 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]
  for i in 0...<24 do
    nonce[i] := reply[8 + i]
  let mut plain : Arr (Secret UInt8) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  if !xaeadOpen (&key) (&nonce) (&mac1[0...<16]) (&reply[32...<48]) (&reply[48...<64])
      (&mut plain[0...<16]) then
    return false
  for i in 0...<16 do
    cookie[i] := declassify plain[i]
  return true

/-! ## The two MACs of a handshake message -/

-- The second MAC of the message `msg` under the cookie `cookie`: BLAKE2s of `msg` with the cookie
-- of 16 bytes as its key and 16 bytes of output, or zeros when `msg` is too long.
mp def mac2Of (cookie : &Arr UInt8 16) (msg : &[UInt8]) (out : &mut Arr UInt8 16) : Unit := do
  out := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  match Blake2s.blake2s (&cookie[0...<16]) msg (&mut out[0...<16]) with
  | err _ => return
  | ok _ => return

-- Whether the 16 bytes of `msg` at `pos` are those of `m`.
mp def sameAt (m : &Arr UInt8 16) (msg : &[UInt8]) (pos : usize) requires pos + 16 ≤ msg.len :
    Bool := do
  let mut same := true
  for i in 0...<16 do
    if m[i] != msg[pos + i] then
      same := false
  return same

-- Whether the first MAC of the handshake message `msg`, the 16 bytes before its last 16, is the
-- one under the key of the public key `pub` of the peer it is sent to.
mp def mac1Ok (pub : &Arr UInt8 32) (msg : &[UInt8]) : Bool := do
  if msg.len < 32 || msg.len > 256 then
    return false
  let mut m : Arr UInt8 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  mac1 (&pub) (&msg[0...<msg.len - 32]) (&mut m)
  return sameAt (&m) msg (msg.len - 32)

-- Whether the second MAC of the handshake message `msg`, its last 16 bytes, is the one under the
-- cookie `cookie`.
mp def mac2Ok (cookie : &Arr UInt8 16) (msg : &[UInt8]) : Bool := do
  if msg.len < 32 || msg.len > 256 then
    return false
  let mut m : Arr UInt8 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  mac2Of (&cookie) (&msg[0...<msg.len - 16]) (&mut m)
  return sameAt (&m) msg (msg.len - 16)

end Millipede.Examples.Wg

mp unit
