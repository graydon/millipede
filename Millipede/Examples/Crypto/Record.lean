module

public import Millipede.Examples.Crypto.Aead

/-!
# A record layer over ChaCha20-Poly1305

A record layer reads sealed records from a connection and appends their plaintexts to a receive
buffer, which the application reads afterwards. A record here is a type byte, a big-endian length
of two bytes and that many bytes of ciphertext, followed by the tag of 16 bytes, and its header is
the additional data of the AEAD of `Millipede/Examples/Crypto/Aead.lean`.

`openRecord` lends the free part of the buffer, cut at the end of what it holds, to `aeadOpen`, so
the plaintext is written in place with no copy. The buffer is the caller's slice, whose length is
public, so the part lent, cut from it at public bounds, has a public length too, as `aeadOpen`'s
parameter needs. Both functions are `atomic`, so a record that fails
to open, whether it is short, too long for the buffer or forged, leaves the buffer and its count
of bytes as they were, and the next record is read as if the bad one had not arrived.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Record

open Millipede Millipede.Lib Millipede.Examples.Aead

/-- The bytes of a record's header: its type and the big-endian length of its ciphertext. -/
public abbrev headerLen : Nat := 3

/-- The bytes of a record's tag, which follows its ciphertext. -/
public abbrev tagLen : Nat := 16

-- Open the record `rec` under `key` and `nonce` and append its plaintext to the `used` bytes that
-- `buf` holds: give the plaintext's length and count it in `used`, or give `err` and leave both as
-- they were.
public mp def atomic openRecord (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (rec : &[UInt8])
    (buf : &mut [Secret UInt8]) (used : &mut usize) requires used ≤ buf.len
    ensures used' ≤ buf.len : Result Unit usize := do
  if rec.len < headerLen + tagLen then return err ()
  let len := rec[1].toUsize * 256 + rec[2].toUsize
  if rec.len - (headerLen + tagLen) != len then return err ()
  if buf.len - used < len then return err ()
  let start := used
  match aeadOpen (&key) (&nonce) (&rec[0...<headerLen]) (&rec[headerLen...<headerLen + len])
      (&rec[headerLen + len...<rec.len]) (&mut buf[start...<start + len]) with
  | err e => return err e
  | ok n =>
    used := start + len
    return ok n

end Millipede.Examples.Record

mp unit
