module

public import Millipede.Examples.Lz4.Lz4

/-!
# Tests of the LZ4 block decoder

The decoder `decodeBlock` of `Examples/Lz4/Lz4Decode.lean` is safe on every input: its precondition
bounds the lengths it is given and says nothing of the bytes. The last test lends an instance of
a generic function a slice of an array, as a decoder that wrote a slice would be lent one.
-/

namespace Millipede.Tests.Programs.Lz4
open Millipede Millipede.Examples.Lz4

-- the precondition bounds the lengths and says nothing of the bytes of the input, and it ends
-- with the bound that every size passed by value gets
example {n m : Nat} (src : Arr UInt8 n) (srcLen : usize) (dst : Arr UInt8 m) :
    decodeBlock.Pre src srcLen dst ↔ srcLen ≤ n ∧ n ≤ sizeMax ∧ m ≤ sizeMax ∧ srcLen < 2 ^ 32 := by
  simp [decodeBlock.Pre]

-- the decoder meets every obligation whenever its precondition holds
#check (decodeBlock.safe : decodeBlock.SafeGoal)

variable {n : Nat}

-- a generic function with an exclusive slice for a parameter, as a decoder's output may be
mp def zeroAll (_src : &(Arr UInt8 n)) (dst : &mut [UInt8]) : Unit := do
  for i in 0...<min dst.len 16 do
    dst[i] := 0

-- a caller lends the instance a slice of an array
#guard_msgs in
mp def zeroSome (src : &(Arr UInt8 4)) (raw : &mut (Arr UInt8 16)) : Unit := do
  zeroAll (&src) (&mut raw[0...<8])

end Millipede.Tests.Programs.Lz4
