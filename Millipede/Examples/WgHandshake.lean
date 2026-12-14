module

public import Millipede.Examples.WgNoise

/-!
# The two messages of WireGuard's handshake

This module writes the initiation, the first message of WireGuard's handshake, and checks the
response, the second, for the peer that starts the handshake, in constant-time mode, with the
functions of `Examples/WgNoise.lean`. The initiation is 148 bytes: its type 1, the sender's index,
the ephemeral public key, the static public key and a TAI64N timestamp each sealed under a key
that the chaining key gives, and two MACs, of which only the first is computed and the second is
zero. The response is 92 bytes, and `consume` checks its first MAC and its empty sealed message
and derives the keys of the transport from it.

A response that fails a check leaves the state of the handshake as it was, because `consume`
works on copies of the chaining key and the hash, so the peer goes on waiting for the true one.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Examples.Aead Millipede.Examples.Blake2s
  Millipede.Examples.X25519 Millipede.Examples.Ct

-- The four little-endian bytes of the low 32 bits of `v` at `pos` in `msg`.
mp def putLE4 (msg : &mut Arr UInt8 256) (pos : usize) (v : UInt64) requires pos + 4 ≤ 256 :
    Unit := do
  msg[pos] := lowByte v
  msg[pos + 1] := lowByte (v >>> 8)
  msg[pos + 2] := lowByte (v >>> 16)
  msg[pos + 3] := lowByte (v >>> 24)

-- The start of the initiation: its type, the sender's index `sender` and the public key of the
-- ephemeral private key `eph` in `msg`, and the chaining key `ck` and hash `h` after them, which
-- are still public.
mp def initHead (peer : &Arr UInt8 32) (eph : &Arr (Secret UInt8) 32) (sender : UInt64)
    (msg : &mut Arr UInt8 256) (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32) : Unit := do
  let mut start : Arr UInt8 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  chainStart (&peer) (&mut start) (&mut h)
  let mut epub : Arr UInt8 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  publicKey (&eph) (&mut epub)
  msg[0] := 1
  msg[1] := 0
  msg[2] := 0
  msg[3] := 0
  putLE4 (&mut msg) 4 sender
  for i in 0...<32 do
    msg[8 + i] := epub[i]
  kdf1 (&start) (&epub) 32 (&mut ck)
  Blake2s.mixHash (&mut h) (&epub[0...<32])

-- The sealed parts of the initiation: the initiator's static public key `pub` at bytes 40 to 88
-- of `msg` under the key from the shared secret of the ephemeral key `eph` and the responder's
-- key `peer`, and the timestamp `ts` at bytes 88 to 116 under the key from the shared secret of
-- the two static keys, with the chaining key `ck` and hash `h` after each. False when a shared
-- secret is zero.
mp def initSealed (pub peer : &Arr UInt8 32) (priv : &Arr (Secret UInt8) 32) (eph : &Arr (Secret UInt8) 32) (ts : &Arr UInt8 12)
    (msg : &mut Arr UInt8 256) (ck : &mut Arr (Secret UInt8) 32) (h : &mut Arr UInt8 32) :
    Bool := do
  let mut k : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  if !mixDh (&mut ck) (&mut k) (&eph) (&peer) then
    return false
  if !sealMsg (&k) 0 (&h[0...<32]) (&pub[0...<32]) (&mut msg[40...<88]) then
    return false
  Blake2s.mixHash (&mut h) (&msg[40...<88])
  if !mixDh (&mut ck) (&mut k) (&priv) (&peer) then
    return false
  if !sealMsg (&k) 0 (&h[0...<32]) (&ts[0...<12]) (&mut msg[88...<116]) then
    return false
  Blake2s.mixHash (&mut h) (&msg[88...<116])
  return true

-- Write the initiation of 148 bytes into `msg` with the sender's index `sender`, the ephemeral
-- private key `eph`, the static private key `priv` and the TAI64N timestamp `ts`, and keep the
-- chaining key in `ckOut` and the hash in `h` for the response. False when a shared secret is
-- zero.
mp def initiation (keys : &Statics) (priv eph : &Arr (Secret UInt8) 32) (sender : UInt64)
    (ts : &Arr UInt8 12) (ckOut : &mut Arr UInt8 32) (h : &mut Arr UInt8 32)
    (msg : &mut Arr UInt8 256) : Bool := do
  let mut ck0 : Arr UInt8 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  initHead (&keys.peer) (&eph) sender (&mut msg) (&mut ck0) (&mut h)
  let mut ck : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<32 do
    ck[i] := ck0[i]
  if !initSealed (&keys.pub) (&keys.peer) (&priv) (&eph) (&ts) (&mut msg) (&mut ck) (&mut h) then
    return false
  storeKey (&ck) (&mut ckOut)
  let mut m : Arr UInt8 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  mac1 (&keys.peer) (&msg[0...<116]) (&mut m)
  for i in 0...<16 do
    msg[116 + i] := m[i]
    msg[132 + i] := 0
  return true

-- Whether the first MAC of the response `resp` of 92 bytes, under the key of the initiator's
-- public key `pub`, is the one it carries at bytes 60 to 76.
mp def respMacOk (pub : &Arr UInt8 32) (resp : &[UInt8]) : Bool := do
  if resp.len != 92 then
    return false
  let mut m : Arr UInt8 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  mac1 (&pub) (&resp[0...<60]) (&mut m)
  let mut same := true
  for i in 0...<16 do
    if m[i] != resp[60 + i] then
      same := false
  return same

-- Open the empty message `tag` of the response under `k` with the additional data that is the
-- hash `h` with `τ` mixed into it: whether its tag holds. The hash is released, since the
-- responder computes it from the same values and it is only additional data, and the empty
-- plaintext is written into a slice of a local array, which only a function that releases may lend.
mp def openEmpty (h : &Arr UInt8 32) (tau : &Arr (Secret UInt8) 32) (k : &Arr (Secret UInt8) 32)
    (tag : &[UInt8]) : Bool := do
  let mut mixed : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<32 do
    mixed[i] := h[i]
  Blake2s.mixHash (&mut mixed) (&tau[0...<32])
  let mut aad : Arr UInt8 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<32 do
    aad[i] := declassify mixed[i]
  let mut none : Arr (Secret UInt8) 1 := #v[0]
  openMsg (&k) 0 (&aad[0...<32]) (&tag[0...<0]) tag (&mut none[0...<0])

-- Mix the shared secret of `priv` and `pub` into the chaining key `ck`: false, with `ck` as it
-- was, when it is zero.
mp def mixDh1 (ck : &mut Arr (Secret UInt8) 32) (priv : &Arr (Secret UInt8) 32)
    (pub : &Arr UInt8 32) : Bool := do
  let mut dh : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  x25519 (&mut dh) (&priv) (&pub)
  if isZero (&dh) then
    return false
  let prev : Arr (Secret UInt8) 32 := ck
  kdf1 (&prev) (&dh) 32 (&mut ck)
  return true

-- Check the response `resp` of 92 bytes to the initiation that left the chaining key `ck0` and the
-- hash `h0`, made with the static private key `priv` and the ephemeral private key `eph`, with
-- the pre-shared key `psk`, and keep the keys of the transport in `send` and `recv`: false, with
-- both as they were, when its MAC, a shared secret or its empty sealed message is wrong.
mp def consume (keys : &Statics) (priv psk eph ck0 : &Arr (Secret UInt8) 32) (h0 : &Arr UInt8 32)
    (resp : &[UInt8]) (send recv : &mut Arr UInt8 32) : Bool := do
  if !respMacOk (&keys.pub) resp then
    return false
  if resp.len != 92 then
    return false
  let mut epr : Arr UInt8 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<32 do
    epr[i] := resp[12 + i]
  let mut h : Arr UInt8 32 := h0
  Blake2s.mixHash (&mut h) (&epr[0...<32])
  let mut ck : Arr (Secret UInt8) 32 := ck0
  kdf1 (&ck0) (&epr) 32 (&mut ck)
  if !mixDh1 (&mut ck) (&eph) (&epr) then
    return false
  if !mixDh1 (&mut ck) (&priv) (&epr) then
    return false
  let mut tau : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut k : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let last : Arr (Secret UInt8) 32 := ck
  kdf3 (&last) (&psk) 32 (&mut ck) (&mut tau) (&mut k)
  if !openEmpty (&h) (&tau) (&k) (&resp[44...<60]) then
    return false
  let none : Arr UInt8 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut ks : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut kr : Arr (Secret UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  kdf2 (&ck) (&none) 0 (&mut ks) (&mut kr)
  storeKey (&ks) (&mut send)
  storeKey (&kr) (&mut recv)
  return true

end Millipede.Examples.Wg

mp unit
