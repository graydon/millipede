module

public import Millipede.Meta

/-!
# Adler-32

The checksum of zlib: two sums modulo 65521, `a` of the bytes plus one and `b` of the successive
values of `a`, with `b` in the high half of the result. `adlerUpdate` adds the bytes of a slice
to the sums, so a program that reads its input a block at a time checksums it block by block.
It is one of the modules of the program `sums` of `Millipede/Examples/Sums/Sums.lean`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Sums

/-- The modulus of Adler-32's sums, the largest prime below `2^16`. -/
public abbrev adlerMod : UInt64 := 65521

/-- The two sums of Adler-32, each below `adlerMod`. This is data. -/
public structure Adler where
  /-- one plus the sum of the bytes -/
  a : UInt64
  /-- the sum of the values of `a` -/
  b : UInt64
  deriving Data

/- The sums of no bytes. -/
public mp def adlerStart (st : &mut Adler) : Unit := do
  st.a := 1
  st.b := 0

/- The sums after the bytes of `s`. -/
public mp def adlerUpdate (st : &mut Adler) (s : &[UInt8]) : Unit := do
  let mut a := st.a % adlerMod
  let mut b := st.b % adlerMod
  for x in s invariant _ _ => a' < adlerMod ∧ b' < adlerMod do
    a := (a + x.toUInt64) % adlerMod
    b := (b + a) % adlerMod
  st.a := a
  st.b := b

/- The checksum: `b` in the high 16 bits and `a` in the low. -/
public mp def adlerValue (st : &Adler) : UInt64 := do
  return ((st.b % adlerMod) <<< 16) ||| (st.a % adlerMod)

end Millipede.Examples.Sums

mp unit
