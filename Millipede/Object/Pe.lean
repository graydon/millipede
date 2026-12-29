module

public import Millipede.Object.Coff

/-!
# PE writer

The writer gives the bytes of a PE32+ executable for Windows on x86-64 from an `Obj.Image` by
`executableBytes`.

The first page holds the headers: a DOS header whose only use is to point at the PE signature,
the COFF file header of an executable image, the PE32+ optional header and a section header per
section. Each segment of the image is a section, named for its kind, at its address relative to
the image's base and at a file offset congruent to that address, as `placeSegments` places it. A
last section, `.idata`, holds the import directory, which the loader reads to fill the image's
import address table.

The image is position independent and has no absolute relocations, so the executable is marked
relocatable with `DYNAMIC_BASE` and carries no base relocations: Windows may load it at any base
without patching it. The whole stack is committed, so a frame needs no stack probes.

Each import has an import descriptor of its own, whose lookup table names the function by a
hint/name entry and whose import address table is the import's word, `ImageImport.slot`, in the
image's data. Windows names each function from the lookup table and writes its address into the
word, so the word's bytes in the file are the image's own.
-/

namespace Millipede.Pe

open Millipede.Obj Millipede.Bytes Millipede.Coff

/-! ## Constants -/

/-- The base address the image prefers, `ImageBase`. -/
@[expose]
public def imageBase : Nat :=
  0x140000000

/-- The page size, which is both the alignment of sections in memory and in the file. -/
@[expose]
public def pageSize : Nat :=
  0x1000

/-- The file offset of the PE signature, which the DOS header gives as `e_lfanew`. -/
@[expose]
public def peOffset : Nat :=
  0x40

/-- The size of the PE32+ optional header with its 16 data directories. -/
@[expose]
public def optionalSize : Nat :=
  240

/-- The file offset of the section table, after the signature, the file header and the optional
header. -/
@[expose]
public def sectionTable : Nat :=
  peOffset + 24 + optionalSize

/-- The bytes of stack the executable reserves and commits, 1 MiB. -/
@[expose]
public def stackSize : Nat :=
  0x100000

/-- The DLL characteristics: `HIGH_ENTROPY_VA`, `DYNAMIC_BASE`, `NX_COMPAT` and
`TERMINAL_SERVER_AWARE`. -/
@[expose]
public def dllCharacteristics : Nat :=
  0x8160

/-- The size of the thunk of an import on x86-64, `Linker.thunkOf .x86_64`. -/
@[expose]
public def thunkSize : Nat :=
  8

/-- The characteristics of the import section, initialized data that is read. -/
@[expose]
public def importFlags : Nat :=
  0x40000040

/-! ## Sections -/

/-- The segments of an image placed in the file after the first page. -/
@[expose]
public def placedImage (image : Image) : List PlacedSegment :=
  placeSegments pageSize pageSize image.segments

/-- The section header of a placed segment: its bytes padded to a whole page in the file, and
no bytes in the file for uninitialized data. -/
@[expose]
public def segmentHeader (placed : PlacedSegment) : SectionHeader :=
  let segment : Segment := placed.segment
  { name := field8 (sectName segment.kind).toUTF8.toList, virtualSize := segment.memSize,
    virtualAddress := segment.vaddr,
    rawSize := if segment.kind = .bss then 0 else alignUp segment.bytes.length pageSize,
    rawPointer := if segment.kind = .bss then 0 else placed.offset, relocPointer := 0,
    relocCount := 0, flags := kindFlags segment.kind }

/-- The address of the import section relative to the image's: the first page after the
segments. -/
@[expose]
public def importRva (image : Image) : Nat :=
  alignUp ((image.segments.map fun segment => segment.vaddr + segment.memSize).foldl max 0) pageSize

/-- The file offset of the import section: the first page after the segments' bytes. -/
@[expose]
public def importOffset (image : Image) : Nat :=
  alignUp (pageSize + (segmentBodies pageSize (placedImage image)).length) pageSize

/-- The names the import section holds: for each import its function, its library and an empty
name, after two zero bytes, so that two zero bytes, the hint, come before each function's name. -/
@[expose]
public def importNames (image : Image) : StringTable :=
  StringTable.buildFrom [0, 0] (image.imports.flatMap fun imp => [imp.symbol, imp.library, ""])

/-- The offset of the lookup tables in the import section, after the descriptors and the null
descriptor that ends them. -/
@[expose]
public def lookupStart (image : Image) : Nat :=
  20 * (image.imports.length + 1)

/-- The offset of the names in the import section, after the lookup tables. -/
@[expose]
public def namesStart (image : Image) : Nat :=
  lookupStart image + 16 * image.imports.length

/-- The address of the hint/name entry of the `index`-th import: two bytes before its name. -/
@[expose]
public def hintName (image : Image) (index : Nat) : Nat :=
  importRva image + namesStart image + (importNames image).offset (3 * index) - 2

/-- The import descriptor of an import with its index: its lookup table, its library's name and
its word as its import address table. -/
@[expose]
public def descriptorBytes (image : Image) (entry : ImageImport × Nat) : List UInt8 :=
  le 4 (importRva image + lookupStart image + 16 * entry.2) ++ le 4 0 ++ le 4 0 ++
    le 4 (importRva image + namesStart image + (importNames image).offset (3 * entry.2 + 1)) ++
    le 4 entry.1.slot

/-- The lookup table of the `index`-th import: its hint/name entry and the zero that ends it. -/
@[expose]
public def lookupBytes (image : Image) (index : Nat) : List UInt8 :=
  le 8 (hintName image index) ++ le 8 0

/-- The import section: the descriptors and a null one, the lookup tables and the names. -/
@[expose]
public def importBytes (image : Image) : List UInt8 :=
  (image.imports.zipIdx.map (descriptorBytes image)).flatten ++ le 20 0 ++
    (((List.range image.imports.length).map (lookupBytes image)).flatten ++
      (importNames image).bytes)

/-- The header of the import section. -/
@[expose]
public def importHeader (image : Image) : SectionHeader :=
  { name := field8 ".idata".toUTF8.toList, virtualSize := (importBytes image).length,
    virtualAddress := importRva image, rawSize := alignUp (importBytes image).length pageSize,
    rawPointer := importOffset image, relocPointer := 0, relocCount := 0, flags := importFlags }

/-- The section headers of an image's executable: its segments' and the import section's. -/
@[expose]
public def sectionHeaders (image : Image) : List SectionHeader :=
  (placedImage image).map segmentHeader ++ [importHeader image]

/-! ## Headers -/

/-- The numbers of an executable's headers that depend on its image. This is data. -/
public structure Header where
  /-- the number of sections -/
  sections : Nat
  /-- the size of the code -/
  codeSize : Nat
  /-- the size of the initialized data -/
  dataSize : Nat
  /-- the size of the uninitialized data -/
  bssSize : Nat
  /-- the entry's address relative to the image's -/
  entry : Nat
  /-- the address of the code relative to the image's -/
  codeBase : Nat
  /-- the size of the image in memory -/
  imageSize : Nat
  /-- the address of the import directory -/
  importRva : Nat
  /-- the size of the import directory -/
  importSize : Nat
  /-- the address of the import address table -/
  iatRva : Nat
  /-- the size of the import address table -/
  iatSize : Nat

/-- The headers before the section table: a DOS header with `e_lfanew`, the PE signature, the
COFF file header of an executable image that handles addresses above 2 GiB, and the PE32+
optional header of a console program with its data directories. -/
@[expose]
public def Header.bytes (header : Header) : List UInt8 :=
  le 2 0x5A4D ++ le 58 0 ++ le 4 peOffset ++ le 4 0x4550 ++ le 2 machineAmd64 ++
    le 2 header.sections ++
    le 4 0 ++
    le 4 0 ++
    le 4 0 ++
    le 2 optionalSize ++
    le 2 0x22 ++
    le 2 0x20B ++
    le 1 14 ++
    le 1 0 ++
    le 4 header.codeSize ++
    le 4 header.dataSize ++
    le 4 header.bssSize ++
    le 4 header.entry ++
    le 4 header.codeBase ++
    le 8 imageBase ++
    le 4 pageSize ++
    le 4 pageSize ++
    le 2 6 ++
    le 2 0 ++
    le 2 0 ++
    le 2 0 ++
    le 2 6 ++
    le 2 0 ++
    le 4 0 ++
    le 4 header.imageSize ++
    le 4 pageSize ++
    le 4 0 ++
    le 2 3 ++
    le 2 dllCharacteristics ++
    le 8 stackSize ++
    le 8 stackSize ++
    le 8 0x100000 ++
    le 8 0x1000 ++
    le 4 0 ++
    le 4 16 ++
    le 8 0 ++
    le 4 header.importRva ++
    le 4 header.importSize ++
    le 80 0 ++
    le 4 header.iatRva ++
    le 4 header.iatSize ++
    le 24 0

/-- Whether the numbers of a header that the loader reads fit their fields. -/
@[expose]
public def Header.fits (header : Header) : Bool :=
  header.sections < 2 ^ 16 &&
    [header.entry, header.codeBase, header.importRva, header.iatRva].all (· < 2 ^ 32)

/-- Whether the numbers of a section header fit their fields and its name takes 8 bytes. -/
@[expose]
public def sectionFits (header : SectionHeader) : Bool :=
  header.name.length == 8 && header.relocCount < 2 ^ 16 &&
    [header.virtualSize, header.virtualAddress, header.rawSize, header.rawPointer,
          header.relocPointer, header.flags].all
      (· < 2 ^ 32)

/-- The total size in memory of an image's segments of some kinds. -/
@[expose]
public def kindSize (image : Image) (kinds : List SectionKind) : Nat :=
  ((image.segments.filter fun segment => kinds.contains segment.kind).map fun segment =>
      alignUp segment.memSize pageSize).sum

/-- The headers of an image's executable. The import address table is the run of the imports'
words, which starts the first segment of data. -/
@[expose]
public def header (image : Image) : Header :=
  { sections := image.segments.length + 1, codeSize := kindSize image [.text],
    dataSize := kindSize image [.rodata, .data], bssSize := kindSize image [.bss],
    entry := image.entry, codeBase := (image.segments.headD default).vaddr,
    imageSize := alignUp (importRva image + (importBytes image).length) pageSize,
    importRva := importRva image, importSize := 20 * (image.imports.length + 1),
    iatRva := (image.imports.headD default).slot, iatSize := 8 * image.imports.length }

/-- The first page of an image's executable: the headers and the section table, padded with
zeros. -/
@[expose]
public def headerPage (image : Image) : List UInt8 :=
  let table : List UInt8 := ((sectionHeaders image).map SectionHeader.bytes).flatten
  (header image).bytes ++ (table ++ zeros (pageSize - sectionTable - table.length))

/-- The bytes of the PE executable of an image: the headers on the first page, the segments each
at a file offset congruent to its address, and the import section from the next page boundary,
padded to a whole page. -/
@[expose]
public def executableBytes (image : Image) : List UInt8 :=
  let bodies : List UInt8 := segmentBodies pageSize (placedImage image)
  headerPage image ++
    (bodies ++
      (zeros (importOffset image - (pageSize + bodies.length)) ++
        (importBytes image ++
          zeros (alignUp (importBytes image).length pageSize - (importBytes image).length))))

end Millipede.Pe
