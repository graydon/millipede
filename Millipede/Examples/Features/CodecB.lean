module

public import Millipede.Examples.Features.CodecA

/-!
# A codec of arrays generic in the element type: a batch of samples

The functions of this module pack a batch of samples and a tag of bytes into buffers and read
them back, with the generic functions of `Millipede.Examples.Features.CodecA`, which they see only through
their declarations. They call `putArr` and `getArr` at `Sample` and 4, and `putAll` and `getAll`
at `UInt8`, so the driver compiles those instances in `CodecA`'s unit at the link.

- `packSamples` writes a batch of four samples twice into a buffer of eight, and its contract is
  that the buffer holds the batch twice, which follows from the contract of `putArr`.
- `packTag` writes a tag of bytes into a buffer of sixteen bytes, and its contract reads the
  bytes as numbers, as a contract does, from the contract of `putAll`, which reads them as bytes.
- `unpackSamples` reads the second batch of a buffer of eight samples back into an array.

`codec` is a program whose root holds a batch, a tag and their buffers. `step` packs and unpacks
them and exits with the sum of the values read back and of the tag's bytes, wrapped to a byte, so
an instance that wrote or read the wrong elements would change the exit status.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Examples.Codec

open Millipede

/-- A sample of a sensor: when it was taken and what it read. This is data. -/
public structure Sample where
  /-- the time of the sample -/
  time : UInt64
  /-- the value read -/
  value : UInt64
  deriving Data

mp def packSamples (out : &mut (Arr Sample 8)) (batch : &(Arr Sample 4))
    ensures written out'.toList 8 = batch.toList ++ batch.toList : Unit := do
  let mut w := out.writer
  putArr (&mut w) (&batch)
  putArr (&mut w) (&batch)

mp def packTag (out : &mut (Arr UInt8 16)) (tag : &(Arr UInt8 3))
    ensures written (out'.toList.map UInt8.toNat) 3 = tag.toList.map UInt8.toNat : Unit := do
  let mut w := out.writer
  putAll (&mut w) (&tag)

mp def unpackSamples (packed : &(Arr Sample 8)) (back : &mut (Arr Sample 4)) : usize := do
  let mut c := packed.reader
  c.advance 4
  getArr (&mut c) (&mut back)

/-- The root of `codec`: a batch of samples and a tag, the buffers they are packed into, and the
batch read back. This is data. -/
public structure CodecRoot where
  /-- the batch of samples -/
  batch : Arr Sample 4
  /-- the tag -/
  tag : Arr UInt8 3
  /-- the batch, packed twice -/
  packed : Arr Sample 8
  /-- the tag, packed -/
  tagOut : Arr UInt8 16
  /-- the second batch, read back -/
  back : Arr Sample 4
  deriving Data

mp extern syscall 60 codecExit (status : UInt64) : UInt64

public mp def codecInit (r : &mut CodecRoot) : Unit := do
  for i in 0...<4 do
    r.batch[i] := Sample.mk i.toUInt64 (10 * i.toUInt64 + 1)
  r.tag[0] := 7
  r.tag[1] := 8
  r.tag[2] := 9

mp def sumBack (back : &(Arr Sample 4)) (tag : &(Arr UInt8 16)) : UInt64 := do
  let mut s : UInt64 := 0
  for i in 0...<4 do
    s := s +% back[i].value
  for i in 0...<16 do
    s := s +% tag[i].toUInt64
  s

public mp def codecStep (r : &mut CodecRoot) ensures Trace.Always (Trace.Calls (.syscall 60)) events :
    Unit := do
  packSamples (&mut r.packed) (&r.batch)
  packTag (&mut r.tagOut) (&r.tag)
  let _ := unpackSamples (&r.packed) (&mut r.back)
  let _ := codecExit (sumBack (&r.back) (&r.tagOut) % 256)

mp program codec units [Millipede.Examples.Features.CodecA]
  (root : CodecRoot) init codecInit step codecStep invariant fun _ => True

end Millipede.Examples.Codec

mp unit
