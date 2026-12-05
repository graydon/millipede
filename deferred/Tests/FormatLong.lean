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
# Constants and ignored runs of any length

A file header that begins with a magic string of sixteen bytes, then a two-byte version, a run of
twelve reserved bytes and a two-byte tag. `mp format` generates its parser, writer and validator,
which compare the magic and write the reserved run by loops over their bytes. The checks run the
model on samples: the magic must be present byte for byte, the reserved bytes may hold anything
when read and are written as zeros, and a short input is rejected.
-/

namespace Millipede.Tests.FormatLong

open Millipede Millipede.Format Std.WP

/-- A file header: a version and a two-byte tag. -/
structure Hd where
  ver : UInt64
  tag : Arr UInt8 2
deriving Data

/-- The magic `\x89MILLIPEDE\r\n\x1a\n\0\0`, a version, twelve reserved bytes and a tag. -/
mp format hdFmt for Hd :=
  (_ : const [0x89, 0x4d, 0x49, 0x4c, 0x4c, 0x49, 0x50, 0x45, 0x44, 0x45, 0x0d, 0x0a, 0x1a, 0x0a, 0, 0],
   ver : uint 2 big,
   _ : skip 12,
   tag : bytes 2)

/-- The magic. -/
def magic : List UInt8 :=
  [0x89, 0x4d, 0x49, 0x4c, 0x4c, 0x49, 0x50, 0x45, 0x44, 0x45, 0x0d, 0x0a, 0x1a, 0x0a, 0, 0]

/-- The description is the one written out by hand. -/
example : hdFmt = .pair (.const magic) (.pair (.uint 2 .big) (.pair (.skip 12) (.bytes 2))) := rfl
example : hdFmt.maxSize = 32 := rfl
example : hdFmt.fixedSize = some 32 := rfl

/-- A header of version 3 and tag `ok`, with reserved bytes that are not zero. -/
def sample : List UInt8 := magic ++ [0, 3] ++ List.replicate 12 7 ++ [0x6f, 0x6b]

/-- The same header with the reserved bytes written as zeros. -/
def sampleCanon : List UInt8 := magic ++ [0, 3] ++ List.replicate 12 0 ++ [0x6f, 0x6b]

#guard (hdFmt.parse (sample ++ [9])).map (fun (v, r) => (hdFmt.write v, r)) ==
  some (sampleCanon, [9])
#guard hdFmt.check sample == some []
-- The last byte of the magic, or its first, changed.
#guard hdFmt.parse (sample.set 15 1) == none
#guard hdFmt.parse (sample.set 0 0x88) == none
-- A header cut inside the reserved run.
#guard hdFmt.parse (sample.take 25) == none
example : hdFmt.parse sample = some (.pair .unit (.pair (.num 3) (.pair .unit (.bytes [0x6f, 0x6b]))), []) := by
  decide

/-- The generated functions have their contracts for every buffer. -/
example := @Hd.parseAt.spec
example := @Hd.writeAt.spec
example := @Hd.validAt.spec

-- The step bounds of the code, from the description.
mp format steps Hd

end Millipede.Tests.FormatLong
