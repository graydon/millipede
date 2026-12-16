module

public import Millipede.Meta
public import Millipede.Examples.Net.Udp

/-!
# A reactor that appends the CRC-32 of each record

`crcRecords` reads its input in records of 64 bytes and writes each record's CRC-32 as four bytes,
the low byte first, as a framing layer appends a frame check sequence. At the end of its input it
ends with status 0, and a last record shorter than 64 bytes has no CRC.

Each step reads one record into the buffer of its root, which holds 65536 bytes, and `recordCrc`
calls the CRC-32 of `Examples/Net/Udp.lean` on the slice of the buffer that holds the record. The
CRC-32 declares a cost for a slice of any length up to 65536 and a cost in the length of the
slice, `Core.Decl.sizeCost`. The slice ends at a literal, so `Driver.chargedCost` charges the call
the CRC-32's cost at a slice of 64 bytes, and the declared costs of `recordCrc` and of the step,
and the program's step bound, are far below what the CRC-32's declared cost would give.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.CrcRecords

open Millipede

/-- The root of `crcRecords`: the buffer a record is read into. This is data. -/
public structure CrcRoot where
  /-- the bytes of the record being read -/
  buf : Arr UInt8 65536
  deriving Data

mp extern c "mp_readbyte" readByte (fd : UInt64) stack 32 cost 64 : UInt64
mp extern c "mp_writebyte" writeByte (fd : UInt64) (b : UInt64) stack 32 cost 64 : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

public mp def recordCrc (buf : &(Arr UInt8 65536)) : UInt64 := do
  let tab := Udp.crcTab.make ()
  Udp.crc32 (&tab) (&buf[0...<64]) 0xFFFFFFFF

public mp def recordsInit (_r : &mut CrcRoot) : Unit := do
  ()

public mp def recordsStep (r : &mut CrcRoot) : Unit := do
  let mut ended := false
  for i in 0...<64 do
    let c := readByte 0
    if c > 255 then
      ended := true
      break
    r.buf[i] := c.toUInt8
  if ended then
    let _ := exit 0
  else
    let fcs := recordCrc (&r.buf) ^^^ 0xFFFFFFFF
    let _ := writeByte 1 (fcs &&& 255)
    let _ := writeByte 1 ((fcs >>> 8) &&& 255)
    let _ := writeByte 1 ((fcs >>> 16) &&& 255)
    let _ := writeByte 1 ((fcs >>> 24) &&& 255)

mp program crcRecords units [Millipede.Examples.Net.Ipv4, Millipede.Examples.Net.Udp]
  (root : CrcRoot) init recordsInit step recordsStep invariant fun _ => True

end Millipede.Examples.CrcRecords

mp unit
