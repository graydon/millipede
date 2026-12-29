module

public import Millipede.Object.MachO

/-!
# COFF writer

The writer gives the bytes of a COFF relocatable object for x86-64, the object file of Windows,
from an `Obj.Object` by `relocatableBytes`.

A file is a 20-byte header, a 40-byte header per section, the sections' contents, the
relocations of each section in turn, a symbol table of 18-byte records and a string table. Each
section is named for its kind, `.text`, `.rdata`, `.data` or `.bss`, and its header holds the
kind's characteristics and the section's alignment. The symbols keep the object's order, which
COFF does not constrain, and each names its section by a number from 1, with 0 for an undefined
symbol. Every symbol's name is in the string table, which starts with its own size, and its
record names it by offset.

COFF keeps the addend of a relocation in the field it patches, so the writer leaves the
sections' bytes as they are and `WellFormed`, in `CoffRead`, asks that each field hold its
addend. A `pc32` is `IMAGE_REL_AMD64_REL32`, which measures from the end of its field, or one of
`REL32_1` to `REL32_5` for the addends `-5` to `-9`, which measure from 1 to 5 bytes further.
-/

namespace Millipede.Coff

open Millipede.Obj Millipede.Bytes

/-! ## Constants -/

/-- The machine number of x86-64, `IMAGE_FILE_MACHINE_AMD64`. -/
@[expose]
public def machineAmd64 : Nat :=
  0x8664

/-- The size of the file header, of one section header, of one symbol and of one relocation. -/
@[expose]
public def fileHeaderSize : Nat :=
  20

@[inherit_doc fileHeaderSize, expose]
public def sectionHeaderSize : Nat :=
  40

@[inherit_doc fileHeaderSize, expose]
public def symbolSize : Nat :=
  18

@[inherit_doc fileHeaderSize, expose]
public def relocSize : Nat :=
  10

/-- The storage classes of a symbol: `IMAGE_SYM_CLASS_EXTERNAL` for a global or undefined symbol
and `IMAGE_SYM_CLASS_STATIC` for a local one. -/
@[expose]
public def classExternal : Nat :=
  2

@[inherit_doc classExternal, expose]
public def classStatic : Nat :=
  3

/-- The relocation type `IMAGE_REL_AMD64_ADDR64`. -/
@[expose]
public def relAddr64 : Nat :=
  1

/-- The relocation type of a `pc32` with an addend: `IMAGE_REL_AMD64_REL32_1` to `REL32_5`, the
numbers 5 to 9, for the addends `-5` to `-9`, and otherwise `IMAGE_REL_AMD64_REL32`, the number
4. The field holds the addend plus the type, which is zero for the addends `-4` to `-9`. -/
@[expose]
public def rel32Type (addend : Int) : Nat :=
  if -9 ≤ addend ∧ addend ≤ -5 then (-addend).toNat else 4

/-- The characteristics of a section of a kind: code that is read and run, constant data that is
read, data that is read and written, and uninitialized data that is read and written. -/
@[expose]
public def kindFlags : SectionKind → Nat
  | .text => 0x60000020
  | .rodata => 0x40000040
  | .data => 0xC0000040
  | .bss => 0xC0000080

/-- The name of the section of a kind. -/
@[expose]
public def sectName : SectionKind → String
  | .text => ".text"
  | .rodata => ".rdata"
  | .data => ".data"
  | .bss => ".bss"

/-- The 8-byte field of some bytes: the bytes padded with zeros and cut at 8. -/
@[expose]
public def field8 (bytes : List UInt8) : List UInt8 :=
  (bytes ++ zeros 8).take 8

/-! ## Section headers -/

/-- A section header, as the writers give it and the readers read it, in objects and executables
alike. This is data. -/
public structure SectionHeader where
  /-- the section's name, an 8-byte field -/
  name : List UInt8
  /-- the size of the section in memory, zero in an object -/
  virtualSize : Nat
  /-- the section's address relative to the image's, zero in an object -/
  virtualAddress : Nat
  /-- the size of its contents in the file -/
  rawSize : Nat
  /-- the file offset of its contents, zero when it has none -/
  rawPointer : Nat
  /-- the file offset of its relocations -/
  relocPointer : Nat
  /-- the number of its relocations -/
  relocCount : Nat
  /-- its characteristics -/
  flags : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The 40 bytes of a section header. -/
@[expose]
public def SectionHeader.bytes (header : SectionHeader) : List UInt8 :=
  field8 header.name ++ le 4 header.virtualSize ++ le 4 header.virtualAddress ++
    le 4 header.rawSize ++
    le 4 header.rawPointer ++
    le 4 header.relocPointer ++
    le 4 0 ++
    le 2 header.relocCount ++
    le 2 0 ++
    le 4 header.flags

/-- The section header at `offset` of a file. -/
@[expose]
public def readSectionHeader (file : List UInt8) (offset : Nat) : SectionHeader :=
  { name := (file.drop offset).take 8, virtualSize := readLe file (offset + 8) 4,
    virtualAddress := readLe file (offset + 12) 4, rawSize := readLe file (offset + 16) 4,
    rawPointer := readLe file (offset + 20) 4, relocPointer := readLe file (offset + 24) 4,
    relocCount := readLe file (offset + 32) 2, flags := readLe file (offset + 36) 4 }

/-! ## Relocatable objects -/

/-- The relocation type of a relocation's kind and addend; a kind x86-64 lacks gives zero. -/
@[expose]
public def relocType (reloc : Reloc) : Nat :=
  match reloc.kind with
  | .pc32 => rel32Type reloc.addend
  | .abs64 => relAddr64
  | .call26 | .jal | .abs32 => 0

/-- The 10 bytes of one relocation. -/
@[expose]
public def relocBytes (reloc : Reloc) : List UInt8 :=
  le 4 reloc.offset ++ le 4 reloc.symbol ++ le 2 (relocType reloc)

/-- The 18 bytes of one symbol, whose name is at `nameOffset` of the string table. -/
@[expose]
public def symbolBytes (nameOffset : Nat) (sym : Symbol) : List UInt8 :=
  let fields : Nat × Nat × Nat :=
    match sym.def? with
    | none => (0, 0, classExternal)
    | some place => (place.2, place.1 + 1, if sym.global then classExternal else classStatic)
  le 4 0 ++ le 4 nameOffset ++ le 4 fields.1 ++ le 2 fields.2.1 ++ le 2 0 ++ le 1 fields.2.2 ++
    le 1 0

/-- The string table of an object's symbol names, which starts with its size. -/
@[expose]
public def symbolNames (obj : Object) : StringTable :=
  let names : List String := obj.symbols.map Symbol.name
  StringTable.buildFrom (le 4 (4 + ((names.map cString).flatten).length)) names

/-- Where the parts of an object's file start. This is data. -/
public structure Layout where
  /-- the file offset of the sections' contents, after the headers -/
  dataStart : Nat
  /-- the file offset of the relocations, after the contents -/
  relStart : Nat
  /-- the file offset of the symbol table -/
  symStart : Nat
  /-- the file offset of the string table -/
  strStart : Nat

/-- The contents of an object's sections, one after the other. -/
@[expose]
public def bodies (obj : Object) : List UInt8 :=
  (obj.sections.map Section.bytes).flatten

/-- The layout of an object's file. -/
@[expose]
public def layout (obj : Object) : Layout :=
  let dataStart : Nat := fileHeaderSize + sectionHeaderSize * obj.sections.length
  let relStart : Nat := dataStart + (bodies obj).length
  let symStart : Nat := relStart + relocSize * (MachO.groupedRelocs obj).length
  { dataStart, relStart, symStart, strStart := symStart + symbolSize * obj.symbols.length }

/-- The offset of the `k`-th section's contents from the first's. -/
@[expose]
public def bodyOffset (obj : Object) (k : Nat) : Nat :=
  ((obj.sections.take k).map Section.bytes).flatten.length

/-- The header of the `k`-th section of an object's file. -/
@[expose]
public def objectSectionHeader (obj : Object) (k : Nat) : SectionHeader :=
  let sec : Section := obj.sections.getD k default
  { name := field8 (sectName sec.kind).toUTF8.toList, virtualSize := 0, virtualAddress := 0,
    rawSize := sec.bytes.length,
    rawPointer := if sec.kind = .bss then 0 else (layout obj).dataStart + bodyOffset obj k,
    relocPointer :=
      (layout obj).relStart + relocSize * ((List.range k).flatMap (MachO.sectionRelocs obj)).length,
    relocCount := (MachO.sectionRelocs obj k).length,
    flags := kindFlags sec.kind + (Nat.log2 sec.align + 1) * 2 ^ 20 }

/-- The file header of an object, for x86-64. -/
@[expose]
public def fileHeader (obj : Object) : List UInt8 :=
  le 2 machineAmd64 ++ le 2 obj.sections.length ++ le 4 0 ++ le 4 (layout obj).symStart ++
    le 4 obj.symbols.length ++
    le 2 0 ++
    le 2 0

/-- The symbol table of an object's file. -/
@[expose]
public def symbolTable (obj : Object) : List UInt8 :=
  ((List.range obj.symbols.length).zip obj.symbols |>.map fun entry =>
      symbolBytes ((symbolNames obj).offset entry.1) entry.2).flatten

/-- The bytes of the COFF relocatable object of an object. -/
@[expose]
public def relocatableBytes (obj : Object) : List UInt8 :=
  fileHeader obj ++
    (((List.range obj.sections.length).map (objectSectionHeader obj)).map
        SectionHeader.bytes).flatten ++
    (bodies obj ++
      (((MachO.groupedRelocs obj).map relocBytes).flatten ++
        (symbolTable obj ++ (symbolNames obj).bytes)))

end Millipede.Coff
