module

public import Millipede.Meta

/-!
# FNV-1a

The 64-bit FNV-1a hash: from the offset basis, each byte is added by exclusive or and the hash
multiplied by the FNV prime, modulo `2^64`. `fnvUpdate` hashes the bytes of a slice from a hash
so far. It is one of the modules of the program `sums` of `Millipede/Examples/Sums/Sums.lean`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Sums

/-- The prime of 64-bit FNV-1a, which each step multiplies the hash by. -/
public abbrev fnvPrime : UInt64 := 0x100000001b3

/-- The offset basis of 64-bit FNV-1a, the hash of no bytes. -/
public abbrev fnvBasis : UInt64 := 0xcbf29ce484222325

/- The hash after the bytes of `s`, from `h`. -/
public mp def fnvUpdate (h : UInt64) (s : &[UInt8]) : UInt64 := do
  let mut acc := h
  for x in s do
    acc := (acc ^^^ x.toUInt64) *% fnvPrime
  return acc

end Millipede.Examples.Sums

mp unit
