module

public import Millipede.Examples.Net.Udp

/-!
# Tests of the byte-order fields and the CRC of the network examples

A field's byte order is part of its type, so a little-endian field is refused where a big-endian
one is expected, and the CRC-32 of `Examples/Net/Udp.lean` gives the standard's check value.
-/

namespace Millipede.Tests.Programs.Network
open Millipede.Lib Millipede.Examples.Udp

-- a little-endian field is not read as a big-endian one
/-- error: this expression has type Bytes2 Order.little, but Bytes2 Order.big is expected -/
#guard_msgs in
mp def wrongOrder (x : LE2) : UInt64 := BE2.get x

/-- The CRC-32 of the ASCII digits one to nine, from the initial value and with the final
complement the standard fixes, is the standard's check value. -/
example : crcFold 0xFFFFFFFF [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] ^^^ 0xFFFFFFFF =
    0xCBF43926 := by
  decide +kernel

end Millipede.Tests.Programs.Network
