module

public import Millipede.Meta

/-!
# FNV-1a

The 64-bit FNV-1a hash: from the offset basis, each byte is added by exclusive or and the hash
multiplied by the FNV prime, modulo `2^64`. `fnvUpdate` hashes the bytes of a slice from a hash
so far. It is one of the modules of the program `sums` of `Millipede/Examples/Sums.lean`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Sums

/- The hash after the bytes of `s`, from `h`. -/
mp def fnvUpdate (h : UInt64) (s : &[UInt8]) : UInt64 := do
  let mut acc := h
  for x in s do
    acc := (acc ^^^ x.toUInt64) *% 0x100000001b3
  return acc

end Millipede.Examples.Sums

mp unit
