module

public import Millipede.Object.Obj

/-!
# Executable images

An image is what the linker gives and the executable writer turns into a file: segments of bytes
placed at addresses with the permissions of their kind, and the address where execution starts.
The loader model reads the same segments back from the file's program headers.
-/

@[expose] public section

namespace Millipede.Obj

/-- A segment of an image: bytes placed at an address, with the permissions of its kind. Its
memory size may exceed its file bytes, and the rest of it is zero, which is how `bss` is
loaded. This is data. -/
structure Segment where
  /-- the kind whose permissions the segment is mapped with -/
  kind : SectionKind
  /-- the address of the segment's first byte, relative to the image's load address when the
  image is position independent -/
  vaddr : Nat
  /-- the bytes the file holds for the segment -/
  bytes : List UInt8
  /-- the number of bytes the segment occupies in memory, at least `bytes.length` -/
  memSize : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A linked image. This is data. -/
structure Image where
  /-- the segments, in increasing order of address -/
  segments : List Segment
  /-- the address where execution starts -/
  entry : Nat
  /-- whether the image may be loaded at any page-aligned address, which makes it an `ET_DYN`
  executable; otherwise it is loaded where its addresses say, as an `ET_EXEC` -/
  positionIndependent : Bool
  /-- the machine the code is for -/
  machine : Machine := .x86_64
  deriving DecidableEq, Repr, Inhabited

end Millipede.Obj
