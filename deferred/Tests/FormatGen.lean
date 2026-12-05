module

public import Millipede.Meta.FormatGen
meta import Millipede.Meta.FormatGen
-- The static cost of a generated parser reads the bodies of the library's parsers.
import all Millipede.Format.Leaves
import all Millipede.Format.Seq
import all Millipede.Format.Code
import all Millipede.Format.Nested
import all Millipede.Format.Field

@[expose] public section

/-!
# A generated format with every form

A batch message: a constant, a header (a version, a skipped byte, four bytes), a note nested with
a length prefix (a mood and a text of at most four bytes), then an array of up to three items,
each a union of three arms followed by a length-prefixed name. `mp format` generates the parsers,
writers and validators of the four structures, with their contracts proved.
-/

namespace Millipede.Tests.FormatGen

open Millipede Millipede.Format Std.WP

/-- An item: a one-byte kind (0 nothing, 1 a four-byte little-endian number, 2 a two-byte code),
then a name of at most 8 bytes. -/
structure Item where
  kind : UInt64
  num : UInt64
  code : UInt64
  name : LBytes 8
deriving Data, Inhabited

mp format itemFmt for Item :=
  (kind : union 1 big
     | 0 => ()
     | 1 => (num : uint 4 little)
     | 2 => (code : uint 2 big),
   name : lbytes 1 big 8)

/-- A header: a one-byte version, a byte of padding and a four-byte sender id. -/
structure Hdr where
  ver : UInt64
  sender : Arr UInt8 4
deriving Data

mp format hdrFmt for Hdr :=
  (ver : uint 1 big,
   _ : skip 1,
   sender : bytes 4)

/-- A note: a one-byte mood and a text of at most 4 bytes. -/
structure Note where
  mood : UInt64
  text : LBytes 4
deriving Data

mp format noteFmt for Note :=
  (mood : uint 1 big,
   text : lbytes 1 big 4)

/-- A batch: the magic bytes `MP`, a header, a note of at most 6 bytes nested with a one-byte
length, then at most three items with a one-byte count. -/
structure Batch where
  hdr : Hdr
  note : Note
  items : Seq Item 3
deriving Data

mp format batchFmt for Batch :=
  (_ : const [0x4d, 0x50],
   hdr : Hdr,
   note : sized 1 big 6 Note,
   items : array 1 big 3 Item)

/-! ## The generated descriptions and abstractions

The descriptions and abstractions are those written out by hand from the text above, so the
generator put each part of the message in the field the text names. -/

example : itemFmt = .pair
    (.union 1 .big (.arm 0 .unit (.arm 1 (.uint 4 .little) (.arm 2 (.uint 2 .big) .noArm))))
    (.lbytes 1 .big 8) := rfl
example : hdrFmt = .pair (.uint 1 .big) (.pair (.skip 1) (.bytes 4)) := rfl
example : noteFmt = .pair (.uint 1 .big) (.lbytes 1 .big 4) := rfl
example : batchFmt = .pair (.const [0x4d, 0x50])
    (.pair hdrFmt (.pair (.sized 1 .big 6 noteFmt) (.array 1 .big 3 itemFmt))) := rfl
example : Item.toVal = fun r => .pair
    (.tag r.kind.toNat (if r.kind.toNat = 0 then .unit else if r.kind.toNat = 1 then .num r.num.toNat
      else if r.kind.toNat = 2 then .num r.code.toNat else .unit))
    r.name.toVal := rfl
example : Hdr.toVal = fun r => .pair (.num r.ver.toNat) (.pair .unit (.bytes (r.sender.toList.take 4))) :=
  rfl
example : Batch.toVal = fun r =>
    .pair .unit (.pair r.hdr.toVal (.pair r.note.toVal (Seq.toValWith Item.toVal r.items))) := rfl

/-! ## Round trips by evaluation -/

/-- A batch of three items, with the padding byte 7 and the note of mood 5 and text `ok`. -/
def sample : List UInt8 :=
  [0x4d, 0x50, 2, 7, 0, 1, 2, 3, 4, 5, 2, 0x6f, 0x6b, 3,
   0, 1, 0x61,
   1, 0x78, 0x56, 0x34, 0x12, 0,
   2, 0x01, 0x02, 2, 0x68, 0x69]

/-- The same batch with the padding written as zero. -/
def sampleCanon : List UInt8 := sample.set 3 0

#guard (batchFmt.parse (sample ++ [9])).map (fun (v, r) => (batchFmt.write v, r)) ==
  some (sampleCanon, [9])
#guard (batchFmt.parse sampleCanon).map (fun (v, r) => (batchFmt.write v, r)) ==
  some (sampleCanon, [])
#guard batchFmt.check sample == some []
-- A count of four is above the bound, and a kind of 3 has no arm.
#guard batchFmt.parse (sample.set 13 4) == none
#guard batchFmt.parse (sample.set 14 3) == none
-- A note length that ends inside the note's value, or after it.
#guard batchFmt.parse (sample.set 8 3) == none
#guard batchFmt.parse (sample.set 8 5) == none
#guard batchFmt.check (sample.set 8 3) == none

/-! ## Step bounds

The static cost of the code of every structure, under the cost model that charges one for each
construct, is within the bounds of its description, checked by the kernel. -/

mp format steps Item
mp format steps Hdr
mp format steps Note
mp format steps Batch

example := @Batch.parseAt.steps

end Millipede.Tests.FormatGen
