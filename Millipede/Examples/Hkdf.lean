module

public import Millipede.Examples.Blake2s

/-!
# HMAC-BLAKE2s and the key derivation of WireGuard

This module computes HMAC of RFC 2104 over BLAKE2s and the key derivation that WireGuard's
handshake builds on it, in constant-time mode. A key of HMAC is 32 bytes, the size of every
chaining key and hash of WireGuard, and it is padded with zeros to a block of 64 bytes. The
functions are generic over a label of secrecy like those of `Examples/Blake2s.lean`, so a chaining
key derived from a secret stays secret and a public input flows in where a secret one may.

A secret value that the program computes lives in an array, so the input of `kdf1`, `kdf2` and
`kdf3` is an array of 32 bytes with a count of the bytes used, 32 for a public key or a shared
secret and 0 for the empty input. A slice of a secret array has a secret length for the label
check over Core, which a slice parameter refuses, so only data the caller holds as a slice is
passed as one.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Blake2s

open Millipede

variable {ℓ : Secrecy}

-- HMAC-BLAKE2s under `key` of the message that is the first `msgLen` bytes of `msg` followed by
-- `tail`, 32 bytes into `out`: the hash of the key padded with `0x5c` and the inner hash, which is
-- the hash of the key padded with `0x36` and the message.
mp def hmacInto (key : &Arr (Labeled ℓ UInt8) 32) (msg : &Arr (Labeled ℓ UInt8) 64)
    (msgLen : usize) (tail : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) 32)
    requires msgLen ≤ 64 ∧ tail.len ≤ maxLen : Unit := do
  let mut head : Arr (Labeled ℓ UInt8) 128 := zeroHead.make ()
  for i in 0...<32 do
    head[i] := key[i] ^^^ 0x36
  for i in 32...<64 do
    head[i] := 0x36
  for i in 0...<min msgLen 64 do
    head[64 + i] := msg[i]
  let mut st : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  hashInto 0x01010020 (&head) (64 + msgLen) tail (&mut st)
  let mut inner : Arr (Labeled ℓ UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  putHash (&st) (&mut inner)
  for i in 0...<32 do
    head[i] := key[i] ^^^ 0x5c
    head[64 + i] := inner[i]
  for i in 32...<64 do
    head[i] := 0x5c
  let none : Arr UInt8 1 := #v[0]
  hashInto 0x01010020 (&head) 96 (&none[0...<0]) (&mut st)
  putHash (&st) (&mut out)

-- HMAC-BLAKE2s of `data` under `key`, 32 bytes into `out`.
mp def hmac (key : &Arr (Labeled ℓ UInt8) 32) (data : &[Labeled ℓ UInt8])
    (out : &mut Arr (Labeled ℓ UInt8) 32) requires data.len ≤ maxLen : Unit := do
  let msg : Arr (Labeled ℓ UInt8) 64 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  hmacInto (&key) (&msg) 0 data (&mut out)

-- The output after `prev` in the key derivation from `t0`: HMAC under `t0` of the first `prevLen`
-- bytes of `prev` followed by the byte `i`.
mp def kdfNext (t0 : &Arr (Labeled ℓ UInt8) 32) (prev : &Arr (Labeled ℓ UInt8) 32)
    (prevLen : usize) (i : UInt8) (out : &mut Arr (Labeled ℓ UInt8) 32) requires prevLen ≤ 32 :
    Unit := do
  let mut msg : Arr (Labeled ℓ UInt8) 64 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for k in 0...<min prevLen 32 do
    msg[k] := prev[k]
  msg[prevLen] := i
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&t0) (&msg) (prevLen + 1) (&none[0...<0]) (&mut out)

-- The key `τ₀` of the key derivation: HMAC under `key` of the first `inLen` bytes of `input`.
mp def kdfKey (key : &Arr (Labeled ℓ UInt8) 32) (input : &Arr (Labeled ℓ UInt8) 32)
    (inLen : usize) (t0 : &mut Arr (Labeled ℓ UInt8) 32) requires inLen ≤ 32 : Unit := do
  let mut msg : Arr (Labeled ℓ UInt8) 64 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for k in 0...<min inLen 32 do
    msg[k] := input[k]
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&key) (&msg) inLen (&none[0...<0]) (&mut t0)

-- The key derivation of WireGuard with one output: `t1` from the chaining key `key` and the first
-- `inLen` bytes of `input`.
mp def kdf1 (key : &Arr (Labeled ℓ UInt8) 32) (input : &Arr (Labeled ℓ UInt8) 32) (inLen : usize)
    (t1 : &mut Arr (Labeled ℓ UInt8) 32) requires inLen ≤ 32 : Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  kdfKey (&key) (&input) inLen (&mut t0)
  kdfNext (&t0) (&t0) 0 1 (&mut t1)

-- The key derivation of WireGuard with two outputs, `t1` and `t2`.
mp def kdf2 (key : &Arr (Labeled ℓ UInt8) 32) (input : &Arr (Labeled ℓ UInt8) 32) (inLen : usize)
    (t1 t2 : &mut Arr (Labeled ℓ UInt8) 32) requires inLen ≤ 32 : Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  kdfKey (&key) (&input) inLen (&mut t0)
  kdfNext (&t0) (&t0) 0 1 (&mut t1)
  kdfNext (&t0) (&t1) 32 2 (&mut t2)

-- The key derivation of WireGuard with three outputs, `t1`, `t2` and `t3`.
mp def kdf3 (key : &Arr (Labeled ℓ UInt8) 32) (input : &Arr (Labeled ℓ UInt8) 32) (inLen : usize)
    (t1 t2 t3 : &mut Arr (Labeled ℓ UInt8) 32) requires inLen ≤ 32 : Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  kdfKey (&key) (&input) inLen (&mut t0)
  kdfNext (&t0) (&t0) 0 1 (&mut t1)
  kdfNext (&t0) (&t1) 32 2 (&mut t2)
  kdfNext (&t0) (&t2) 32 3 (&mut t3)

end Millipede.Examples.Blake2s

mp unit
