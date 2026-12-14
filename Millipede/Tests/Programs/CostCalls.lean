module

public import Millipede.Examples.CrcRecords

@[expose] public section

namespace Millipede.Tests.Programs.CostCalls
open Millipede Millipede.Core

mp def crcOf (buf : &(Arr UInt8 65536)) : UInt64 := do
  let tab := Examples.Udp.crcTab.make ()
  Examples.Udp.crc32 (&tab) (&buf[0...<64]) 0xFFFFFFFF


end Millipede.Tests.Programs.CostCalls

end
#reduce (proofs := false) (types := false) Millipede.Tests.Programs.CostCalls.crcOf.core.body
