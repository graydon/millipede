module

public import Millipede.Examples.Lz4.Lz4
public import Millipede.Examples.Lz4.Lz4RoundTrip

/-!
# Tests of the LZ4 block decoder and frame round-trip

The decoder `decodeBlock` of `Examples/Lz4/Lz4Decode.lean` is safe on every input: its precondition
bounds the lengths it is given and says nothing of the bytes. The frame functions of
`Examples/Lz4/Lz4Frame.lean` are safe as well, and `Examples/Lz4/Lz4RoundTrip.lean` proves
whole-frame encode/decode round-trip theorems against `Spec.EncodesFrame`, `Spec.decodeFrame`, and
the runtime encoder/decoder contracts.
-/

namespace Millipede.Tests.Programs.Lz4
open Millipede Millipede.Examples.Lz4

-- the precondition bounds the lengths and says nothing of the bytes of the input, and it ends
-- with the bound that every size passed by value gets
example {n m : Nat} (src : Arr UInt8 n) (srcLen : usize) (dst : Arr UInt8 m) :
    decodeBlock.Pre src srcLen dst ↔ srcLen ≤ n ∧ n ≤ sizeMax ∧ m ≤ sizeMax ∧ srcLen < 2 ^ 32 := by
  simp [decodeBlock.Pre]

-- the decoder and frame functions meet every obligation whenever their preconditions hold
#check (decodeBlock.safe : decodeBlock.SafeGoal)
#check (putHeader.safe : putHeader.SafeGoal)
#check (packBlock.safe : packBlock.SafeGoal)
#check (putTrailer.safe : putTrailer.SafeGoal)
#check (checkHeader.safe : checkHeader.SafeGoal)
#check (blockLength.safe : blockLength.SafeGoal)
#check (unpackBlock.safe : unpackBlock.SafeGoal)
#check (checkTrailer.safe : checkTrailer.SafeGoal)

-- whole-frame specification and runtime round-trip theorems
#check @Spec.decodeFrame_of_encodesFrame
#check @Spec.decodeFrame_badCrc
#check @Spec.decodeFrame_badHeader
#check @putHeader_checkHeader
#check @pack_unpack_block
#check @putTrailer_checkTrailer
#check @pack_unpack_frame
#check @pack_unpack_frame_runtime

-- an empty frame round-trips through `Spec.EncodesFrame` and `Spec.decodeFrame`, and a corrupted
-- trailer checksum is rejected
example : Spec.decodeFrame (Spec.frameBytes [] []) = some [] := by
  have henc : Spec.EncodesFrame [] (Spec.frameBytes [] []) :=
    ⟨[], rfl, (fun _ h => by cases h), rfl⟩
  exact Spec.decodeFrame_of_encodesFrame henc

example :
    Spec.decodeFrame (Spec.headerBytes ++ Spec.trailerBytes ((Spec.crc32 [] + 1) % fieldRange)) =
      none := by
  have hne : (Spec.crc32 [] + 1) % fieldRange ≠ Spec.crc32 [] := by
    have hlt : Spec.crc32 [] < 0x1_0000_0000 := Spec.crc32_lt []
    change (Spec.crc32 [] + 1) % 0x1_0000_0000 ≠ Spec.crc32 []
    omega
  simpa using Spec.decodeFrame_badCrc (pairs := []) (fun _ h => by cases h)
    (Nat.mod_lt _ (by decide)) hne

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
