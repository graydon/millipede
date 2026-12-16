module

public import Millipede.Examples.Crypto.Blake2s

/-!
# HMAC-BLAKE2s and the key derivation of WireGuard

This module computes HMAC of RFC 2104 over BLAKE2s and the key derivation that WireGuard's
handshake builds on it, in constant-time mode. A key of HMAC is 32 bytes, the size of every
chaining key and hash of WireGuard, and it is padded with zeros to a block of 64 bytes. The
functions are generic over a label of secrecy like those of `Examples/Crypto/Blake2s.lean`, so a chaining
key derived from a secret stays secret and a public input flows in where a secret one may.

Every variable-length input is passed as a slice `&[Labeled ℓ UInt8]`, whose length is public
even when the slice views an array of secret bytes.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Blake2s

open Millipede

variable {ℓ : Secrecy}

/-- The byte that pads HMAC's inner key, `ipad` of RFC 2104. -/
public abbrev ipad : UInt8 := 0x36

/-- The byte that pads HMAC's outer key, `opad` of RFC 2104. -/
public abbrev opad : UInt8 := 0x5c

-- HMAC-BLAKE2s under `key` of the message that is `msg` followed by `tail`, 32 bytes into `out`:
-- the hash of the key padded with `opad` and the inner hash, which is the hash of the key padded
-- with `ipad` and the message.
mp def hmacInto (key : &Arr (Labeled ℓ UInt8) hashLen) (msg : &[Labeled ℓ UInt8])
    (tail : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires msg.len ≤ blockLen ∧ tail.len ≤ maxLen : Unit := do
  -- the inner hash: the padded key's block, then the message
  let mut head : Arr (Labeled ℓ UInt8) headCap := .replicate _ 0
  for i in 0...<hashLen do
    head[i] := key[i] ^^^ ipad
  for i in hashLen...<blockLen do
    head[i] := ipad
  for i in 0...<min msg.len blockLen do
    head[blockLen + i] := msg[i]
  let mut st : Arr (Labeled ℓ UInt64) 8 := .replicate _ 0
  hashInto hashParam (&head[0...<blockLen + msg.len]) tail (&mut st)
  let mut inner : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  putHash (&st) (&mut inner)
  -- the outer hash: the padded key's block, then the inner hash
  for i in 0...<hashLen do
    head[i] := key[i] ^^^ opad
    head[blockLen + i] := inner[i]
  for i in hashLen...<blockLen do
    head[i] := opad
  let none : Arr UInt8 1 := #v[0]
  hashInto hashParam (&head[0...<blockLen + hashLen]) (&none[0...<0]) (&mut st)
  putHash (&st) (&mut out)

-- HMAC-BLAKE2s of `data` under `key`, 32 bytes into `out`.
public mp def hmac (key : &Arr (Labeled ℓ UInt8) hashLen) (data : &[Labeled ℓ UInt8])
    (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires data.len ≤ maxLen : Unit := do
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&key) (&none[0...<0]) data (&mut out)

-- The output after `prev` in the key derivation from `t0`: HMAC under `t0` of `prev` followed by
-- the byte `i`.
mp def kdfNext (t0 : &Arr (Labeled ℓ UInt8) hashLen) (prev : &[Labeled ℓ UInt8])
    (i : UInt8) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires prev.len ≤ hashLen : Unit := do
  let mut msg : Arr (Labeled ℓ UInt8) blockLen := .replicate _ 0
  for k in 0...<min prev.len hashLen do
    msg[k] := prev[k]
  msg[prev.len] := i
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&t0) (&msg[0...<prev.len + 1]) (&none[0...<0]) (&mut out)

-- The key `τ₀` of the key derivation: HMAC under `key` of `input`.
mp def kdfKey (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
    (t0 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen :
    Unit := do
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&key) input (&none[0...<0]) (&mut t0)

-- The key derivation of WireGuard with one output: `t1` from the chaining key `key` and `input`.
public mp def kdf1 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
    (t1 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen :
    Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)

-- The key derivation of WireGuard with two outputs, `t1` and `t2`.
public mp def kdf2 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
    (t1 t2 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen :
    Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)
  kdfNext (&t0) (&t1[0...<hashLen]) 2 (&mut t2)

-- The key derivation of WireGuard with three outputs, `t1`, `t2` and `t3`.
public mp def kdf3 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
    (t1 t2 t3 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen :
    Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)
  kdfNext (&t0) (&t1[0...<hashLen]) 2 (&mut t2)
  kdfNext (&t0) (&t2[0...<hashLen]) 3 (&mut t3)

end Millipede.Examples.Blake2s

mp unit
