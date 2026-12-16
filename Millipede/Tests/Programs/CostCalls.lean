module

public import Millipede.Examples.Net.CrcRecords

/-!
# Tests of the charge of a callee in the sizes a call passes

A caller charges a callee that declares a cost in the sizes of its arguments,
`Core.Decl.sizeCost`, that cost at the static bounds of what its calls pass, `Core.Fn.allowed`,
when it is less than the callee's declared cost, as `Driver.sizedCharge` finds. The CRC-32 of
`Examples/Net/Udp.lean` declares 2^30 instructions for a slice of up to 65536 bytes, and 32768 more
than 16384 for each byte of its slice; a call on a slice that ends at the literal 64 is charged
16384 · 66.

A slice that ends at a variable the caller does not bound passes no static bound, and neither does
a slice when a call passed an exclusive reference comes between it and the call, since that call
may write the slice's variable back; each of them is charged the declared cost.
-/

namespace Millipede.Tests.Programs.CostCalls
open Millipede Millipede.Core

/-- The symbol of the CRC-32 of `Examples/Net/Udp.lean`. -/
@[expose] public def crcSym : String := "Millipede.Examples.Udp.crc32"

/-- The declarations `Examples/Net/Udp.lean` publishes. -/
@[expose] public def udp : List Decl := Millipede.Examples.Net.Udp.interface.exports

-- the CRC-32 of a record of 64 bytes, as `Examples/Net/CrcRecords.lean` computes it
mp def crcOf (buf : &(Arr UInt8 65536)) : UInt64 := do
  let tab := Examples.Udp.crcTab.make ()
  Examples.Udp.crc32 (&tab) (&buf[0...<64]) 0xFFFFFFFF

-- the CRC-32 of a prefix whose length the caller does not bound by a literal
mp def crcPrefix (buf : &(Arr UInt8 65536)) (n : usize) requires n ≤ 64 : UInt64 := do
  let tab := Examples.Udp.crcTab.make ()
  Examples.Udp.crc32 (&tab) (&buf[0...<n]) 0xFFFFFFFF

-- the call passes the table by reference, which has no bound, a slice of at most 64 bytes and a
-- literal
example : crcOf.core.allowed crcSym = [[none, some 64, some 0xFFFFFFFF]] := by decide +kernel

-- it is charged the CRC-32's cost at 64 bytes, far below its declared cost
example : Driver.sizedCharge udp crcOf.core crcSym = some (16384 * 66) := by decide +kernel
example : (Decl.find? udp crcSym).map (·.cost.const) = some (2 ^ 30) := by decide +kernel

-- a slice to a parameter passes no static bound, and is charged the declared cost
example : crcPrefix.core.allowed crcSym = [[none, none, some 0xFFFFFFFF]] := by decide +kernel
example : Driver.sizedCharge udp crcPrefix.core crcSym = none := by decide +kernel

/-- A slice of 64 bytes, then a call of `touch` passed a reference of the kind `exclusive`, then
the CRC-32 of the slice. -/
@[expose] public def touchThenCrc (exclusive : Bool) : Exp :=
  .letIn (.slice false (.scalar .u8))
    (.slice false (Place.var 1).deref (.lit .usize 0) (.lit .usize 64))
    (.seq (.call (.fn "touch") ⟨[.ref exclusive (.scalar .u64)], .unit⟩ [.var 2])
      (.call (.fn crcSym) ⟨[.ref false ((Ty.scalar .u64).arr 256), .slice false (.scalar .u8),
        .scalar .u64], .scalar .u64⟩ [.var 2, .var 0, .lit .u64 0]))

-- a call passed a shared reference keeps the slice's bound, and one passed an exclusive reference
-- drops it
example : ((touchThenCrc false).sites [none, none]).getLast? =
    some (crcSym, [none, some 64, some 0]) := by decide +kernel
example : ((touchThenCrc true).sites [none, none]).getLast? =
    some (crcSym, [none, none, some 0]) := by decide +kernel

-- the reactor's CRC of a record declares no more than the CRC-32's declared cost alone, to
-- which its own cost rounds up
example : ((Decl.find? Examples.Net.CrcRecords.interface.exports
    "Millipede.Examples.CrcRecords.recordCrc").map fun d => decide (d.cost.const ≤ 2 ^ 30)) =
    some true := by decide +kernel

end Millipede.Tests.Programs.CostCalls

