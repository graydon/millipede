module

public import Millipede.Object.Image

/-!
# Mach-O writer

The writer gives the bytes of a 64-bit Mach-O file for macOS on arm64, a relocatable object
(`MH_OBJECT`) from an `Obj.Object` by `relocatableBytes` or an executable (`MH_EXECUTE`) from an
`Obj.Image` by `executableBytes`.

A file is a header, a run of load commands and the data the commands point into. A relocatable
object has one segment command holding a section per section of the object, at addresses from
zero, then the commands of the build version, the symbol table and its index. The section
contents follow the commands, each at the file offset of its address, and the relocations, the
symbols and their names follow the contents. Mach-O wants the local symbols first, then the
defined external ones and last the undefined ones, so the writer renumbers the symbols and their
relocations.

An executable maps the page below 4 GiB as `__PAGEZERO` and holds each segment of the image in a
segment command of its own, the code's segment, `__TEXT`, also covering the header and the
commands. The image's thunks are the section `__stubs` and the words they read the section
`__got`, which dyld fills in from the bind opcodes of `__LINKEDIT`, and the symbol table names the
imported functions of libSystem.
-/

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes

/-! ## Constants -/

/-- The magic number of a 64-bit Mach-O file. -/
@[expose]
public def magic64 : Nat :=
  0xfeedfacf

/-- The CPU type of arm64, `CPU_TYPE_ARM64`. -/
@[expose]
public def cpuArm64 : Nat :=
  0x0100000c

/-- File types: `MH_OBJECT` and `MH_EXECUTE`. -/
@[expose]
public def mhObject : Nat :=
  1

@[inherit_doc mhObject, expose]
public def mhExecute : Nat :=
  2

/-- The flags of an executable: `MH_NOUNDEFS`, `MH_DYLDLINK`, `MH_TWOLEVEL` and `MH_PIE`. -/
@[expose]
public def executableFlags : Nat :=
  0x200085

/-- Load commands: `LC_SEGMENT_64`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER`,
`LC_LOAD_DYLIB`, `LC_UUID`, `LC_BUILD_VERSION`, `LC_MAIN` and `LC_DYLD_INFO_ONLY`. -/
@[expose]
public def lcSegment64 : Nat :=
  0x19

@[inherit_doc lcSegment64, expose]
public def lcSymtab : Nat :=
  0x2

@[inherit_doc lcSegment64, expose]
public def lcDysymtab : Nat :=
  0xb

@[inherit_doc lcSegment64, expose]
public def lcLoadDylinker : Nat :=
  0xe

@[inherit_doc lcSegment64, expose]
public def lcLoadDylib : Nat :=
  0xc

@[inherit_doc lcSegment64, expose]
public def lcUuid : Nat :=
  0x1b

@[inherit_doc lcSegment64, expose]
public def lcBuildVersion : Nat :=
  0x32

@[inherit_doc lcSegment64, expose]
public def lcMain : Nat :=
  0x80000028

@[inherit_doc lcSegment64, expose]
public def lcDyldInfoOnly : Nat :=
  0x80000022

/-- Section types: `S_ZEROFILL`, `S_NON_LAZY_SYMBOL_POINTERS` and `S_SYMBOL_STUBS`. -/
@[expose]
public def sZerofill : Nat :=
  1

@[inherit_doc sZerofill, expose]
public def sNonLazyPointers : Nat :=
  6

@[inherit_doc sZerofill, expose]
public def sSymbolStubs : Nat :=
  8

/-- The attributes of a section of code, `S_ATTR_PURE_INSTRUCTIONS` and
`S_ATTR_SOME_INSTRUCTIONS`. -/
@[expose]
public def codeAttributes : Nat :=
  0x80000400

/-- The relocation types `ARM64_RELOC_UNSIGNED` and `ARM64_RELOC_BRANCH26`, each with the bits
for its length, whether it is relative and whether it names a symbol, as the top byte of a
relocation's second word. -/
@[expose]
public def relocUnsignedTop : Nat :=
  0x0E

@[inherit_doc relocUnsignedTop, expose]
public def relocBranch26Top : Nat :=
  0x2D

/-- The size of the file header, of a segment command before its sections, of one section header,
of one symbol and of one relocation. -/
@[expose]
public def headerSize : Nat :=
  32

@[inherit_doc headerSize, expose]
public def segmentHeaderSize : Nat :=
  72

@[inherit_doc headerSize, expose]
public def sectionHeaderSize : Nat :=
  80

@[inherit_doc headerSize, expose]
public def nlistSize : Nat :=
  16

@[inherit_doc headerSize, expose]
public def relocSize : Nat :=
  8

/-- The page size of macOS on arm64, 16 KiB, which segments are aligned to. -/
@[expose]
public def pageSize : Nat :=
  16384

/-- The size of the thunk of an import on AArch64, `Linker.thunkOf .aarch64`. -/
@[expose]
public def stubSize : Nat :=
  24

/-! ## Headers and load commands -/

/-- The 16-byte field of some bytes: the bytes padded with zeros and cut at 16. -/
@[expose]
public def field16 (bytes : List UInt8) : List UInt8 :=
  (bytes ++ zeros 16).take 16

/-- The ASCII bytes of a name, which the writer spells out so that proofs can compare names. -/
@[expose]
public def ascii (codes : List Nat) : List UInt8 :=
  codes.map UInt8.ofNat

/-- The names of segments: `__TEXT`, `__DATA`, `__RODATA`, `__BSS`, `__PAGEZERO` and
`__LINKEDIT`. -/
@[expose]
public def textSegment : List UInt8 :=
  ascii [95, 95, 84, 69, 88, 84]

@[inherit_doc textSegment, expose]
public def dataSegment : List UInt8 :=
  ascii [95, 95, 68, 65, 84, 65]

@[inherit_doc textSegment, expose]
public def rodataSegment : List UInt8 :=
  ascii [95, 95, 82, 79, 68, 65, 84, 65]

@[inherit_doc textSegment, expose]
public def bssSegment : List UInt8 :=
  ascii [95, 95, 66, 83, 83]

@[inherit_doc textSegment, expose]
public def pageZeroSegment : List UInt8 :=
  ascii [95, 95, 80, 65, 71, 69, 90, 69, 82, 79]

@[inherit_doc textSegment, expose]
public def linkEditSegment : List UInt8 :=
  ascii [95, 95, 76, 73, 78, 75, 69, 68, 73, 84]

/-- The paths of dyld, `/usr/lib/dyld`, and of libSystem, `/usr/lib/libSystem.B.dylib`, each
ended by a zero. -/
@[expose]
public def dyldPath : List UInt8 :=
  ascii [47, 117, 115, 114, 47, 108, 105, 98, 47, 100, 121, 108, 100, 0]

@[inherit_doc dyldPath, expose]
public def libSystemPath : List UInt8 :=
  ascii
    [47, 117, 115, 114, 47, 108, 105, 98, 47, 108, 105, 98, 83, 121, 115, 116, 101, 109, 46, 66, 46,
      100, 121, 108, 105, 98, 0]

/-- The names of sections: `__stubs` and `__got`. -/
@[expose]
public def stubsSection : List UInt8 :=
  ascii [95, 95, 115, 116, 117, 98, 115]

@[inherit_doc stubsSection, expose]
public def gotSection : List UInt8 :=
  ascii [95, 95, 103, 111, 116]

/-- The 32 bytes of a file header for arm64 with a file type, a number of load commands, their
total size and flags. -/
@[expose]
public def headerBytes (fileType ncmds sizeofcmds flags : Nat) : List UInt8 :=
  le 4 magic64 ++ le 4 cpuArm64 ++ le 4 0 ++ le 4 fileType ++ le 4 ncmds ++ le 4 sizeofcmds ++
    le 4 flags ++
    le 4 0

/-- A load command of a type with the bytes that follow its size, padded with zeros to a multiple
of 8 bytes. -/
@[expose]
public def command (cmd : Nat) (fields : List UInt8) : List UInt8 :=
  let size : Nat := alignUp (8 + fields.length) 8
  le 4 cmd ++ le 4 size ++ fields ++ zeros (size - 8 - fields.length)

/-- A section header, as the writer gives it and the reader reads it. This is data. -/
public structure SectionHeader where
  /-- the section's name, a 16-byte field -/
  sectname : List UInt8
  /-- the name of the section's segment, a 16-byte field -/
  segname : List UInt8
  /-- the address of the section -/
  addr : Nat
  /-- the size of the section in bytes -/
  size : Nat
  /-- the file offset of its contents, zero when it is zero-filled -/
  offset : Nat
  /-- the base-2 logarithm of its alignment -/
  align : Nat
  /-- the file offset of its relocations -/
  reloff : Nat
  /-- the number of its relocations -/
  nreloc : Nat
  /-- its type in the low byte and its attributes in the others -/
  flags : Nat
  /-- the first index of its entries in the indirect symbol table -/
  reserved1 : Nat
  /-- the size of one stub, for a section of stubs -/
  reserved2 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The 80 bytes of a section header. -/
@[expose]
public def SectionHeader.bytes (header : SectionHeader) : List UInt8 :=
  field16 header.sectname ++ field16 header.segname ++ le 8 header.addr ++ le 8 header.size ++
    le 4 header.offset ++
    le 4 header.align ++
    le 4 header.reloff ++
    le 4 header.nreloc ++
    le 4 header.flags ++
    le 4 header.reserved1 ++
    le 4 header.reserved2 ++
    le 4 0

/-- A segment command with its sections. This is data. -/
public structure SegmentCommand where
  /-- the segment's name, a 16-byte field -/
  segname : List UInt8
  /-- the address of the segment -/
  vmaddr : Nat
  /-- the bytes of memory it occupies -/
  vmsize : Nat
  /-- the file offset of the bytes it maps -/
  fileoff : Nat
  /-- the number of bytes it maps from the file -/
  filesize : Nat
  /-- its permissions, `VM_PROT_READ`, `VM_PROT_WRITE` and `VM_PROT_EXECUTE` as bits 0, 1, 2 -/
  prot : Nat
  /-- its sections -/
  sections : List SectionHeader

/-- The bytes of a segment command, its sections' headers after it. -/
@[expose]
public def SegmentCommand.bytes (seg : SegmentCommand) : List UInt8 :=
  command lcSegment64
    (field16 seg.segname ++ le 8 seg.vmaddr ++ le 8 seg.vmsize ++ le 8 seg.fileoff ++
      le 8 seg.filesize ++
      le 4 seg.prot ++
      le 4 seg.prot ++
      le 4 seg.sections.length ++
      le 4 0 ++
      (seg.sections.map SectionHeader.bytes).flatten)

/-- The command of the platform, macOS 11.0, for which the file is built. -/
@[expose]
public def buildVersionCommand : List UInt8 :=
  command lcBuildVersion (le 4 1 ++ le 4 0xb0000 ++ le 4 0xb0000 ++ le 4 0)

/-- The command of the symbol table: its offset and count and the string table's offset and
size. -/
@[expose]
public def symtabCommand (symoff nsyms stroff strsize : Nat) : List UInt8 :=
  command lcSymtab (le 4 symoff ++ le 4 nsyms ++ le 4 stroff ++ le 4 strsize)

/-- The index of the symbol table. This is data. -/
public structure Dysymtab where
  /-- the number of local symbols, which come first -/
  nlocal : Nat
  /-- the number of defined external symbols, which follow -/
  nextdef : Nat
  /-- the number of undefined symbols, which come last -/
  nundef : Nat
  /-- the file offset of the indirect symbol table -/
  indirectOff : Nat := 0
  /-- the number of its entries -/
  nindirect : Nat := 0

/-- The command of the symbol table's index. -/
@[expose]
public def Dysymtab.bytes (index : Dysymtab) : List UInt8 :=
  command lcDysymtab
    (le 4 0 ++ le 4 index.nlocal ++ le 4 index.nlocal ++ le 4 index.nextdef ++
      le 4 (index.nlocal + index.nextdef) ++
      le 4 index.nundef ++
      zeros 24 ++
      le 4 index.indirectOff ++
      le 4 index.nindirect ++
      zeros 16)

/-- A string table padded with zeros to a multiple of 8 bytes. -/
@[expose]
public def paddedTable (table : StringTable) : List UInt8 :=
  table.bytes ++ zeros (alignUp table.bytes.length 8 - table.bytes.length)

/-! ## Relocatable objects -/

/-- The name of the section of a kind. -/
@[expose]
public def sectName : SectionKind → String
  | .text => "__text"
  | .rodata => "__const"
  | .data => "__data"
  | .bss => "__bss"

/-- The bytes of the name of the section of a kind, `sectName`. -/
@[expose]
public def sectNameBytes : SectionKind → List UInt8
  | .text => ascii [95, 95, 116, 101, 120, 116]
  | .rodata => ascii [95, 95, 99, 111, 110, 115, 116]
  | .data => ascii [95, 95, 100, 97, 116, 97]
  | .bss => ascii [95, 95, 98, 115, 115]

/-- The name of the segment of a kind in a relocatable object. -/
@[expose]
public def segName : SectionKind → List UInt8
  | .text | .rodata => textSegment
  | .data | .bss => dataSegment

/-- The type and attributes of the section of a kind. -/
@[expose]
public def sectionFlags : SectionKind → Nat
  | .text => codeAttributes
  | .bss => sZerofill
  | .rodata | .data => 0

/-- A section of an object at its address in the object's one segment. This is data. -/
public structure PlacedSection where
  /-- the section -/
  sec : Section
  /-- its address, which is also its offset from the first section's contents in the file -/
  addr : Nat
  deriving Inhabited

/-- Place sections one after another from `pos`, each at its alignment. -/
@[expose]
public def placeSections (pos : Nat) : List Section → List PlacedSection
  | [] => []
  | sec :: rest =>
    let addr : Nat := alignUp pos sec.align
    { sec, addr } :: placeSections (addr + sec.bytes.length) rest

/-- The contents of placed sections from `pos`, with zeros before each. -/
@[expose]
public def sectionBodies (pos : Nat) : List PlacedSection → List UInt8
  | [] => []
  | placed :: rest =>
    zeros (placed.addr - pos) ++ placed.sec.bytes ++
      sectionBodies (placed.addr + placed.sec.bytes.length) rest

/-- The rank of a symbol in the symbol table: locals, then defined external symbols, then
undefined ones. -/
@[expose]
public def symbolRank (sym : Symbol) : Nat :=
  if sym.def?.isNone then 2 else if sym.global then 1 else 0

/-- Whether a symbol is external in the Mach-O file, as an undefined symbol always is. -/
@[expose]
public def machoGlobal (sym : Symbol) : Bool :=
  sym.global || sym.def?.isNone

/-- The indices of an object's symbols in symbol table order: sorted by rank, keeping the order
within a rank. -/
@[expose]
public def symbolOrder (obj : Object) : List Nat :=
  (List.range obj.symbols.length).mergeSort fun i j =>
    symbolRank (obj.symbols.getD i default) ≤ symbolRank (obj.symbols.getD j default)

/-- The symbols of an object in the order of its symbol table. -/
@[expose]
public def orderedSymbols (obj : Object) : List Symbol :=
  (symbolOrder obj).map fun index => obj.symbols.getD index default

/-- The number of an object's symbols of a rank. -/
@[expose]
public def rankCount (obj : Object) (rank : Nat) : Nat :=
  (obj.symbols.filter fun sym => symbolRank sym = rank).length

/-- The string table of an object's symbol names. -/
@[expose]
public def symbolNames (obj : Object) : StringTable :=
  StringTable.build ((orderedSymbols obj).map Symbol.name)

/-- The relocations of an object that patch section `sectionIdx`. -/
@[expose]
public def sectionRelocs (obj : Object) (sectionIdx : Nat) : List Reloc :=
  obj.relocs.filter fun reloc => reloc.sectionIdx = sectionIdx

/-- The relocations of an object grouped by the section they patch, in the order of the file. -/
@[expose]
public def groupedRelocs (obj : Object) : List Reloc :=
  (List.range obj.sections.length).flatMap (sectionRelocs obj)

/-- The top byte of a relocation's second word: its type, length, and that it is relative and
names a symbol. A kind arm64 Mach-O lacks gives zero. -/
@[expose]
public def relocTop : RelocKind → Nat
  | .call26 => relocBranch26Top
  | .abs64 => relocUnsignedTop
  | .pc32 | .jal | .abs32 => 0

/-- The 8 bytes of one relocation, against the symbol table's order. -/
@[expose]
public def relocBytes (obj : Object) (reloc : Reloc) : List UInt8 :=
  le 4 reloc.offset ++ le 4 ((symbolOrder obj).idxOf reloc.symbol + relocTop reloc.kind * 2 ^ 24)

/-- The 16 bytes of one symbol, given the offset of its name and the addresses of the sections. -/
@[expose]
public def symbolBytes (placed : List PlacedSection) (nameOffset : Nat) (sym : Symbol) :
    List UInt8 :=
  match sym.def? with
  | none => le 4 nameOffset ++ le 1 1 ++ le 1 0 ++ le 2 0 ++ le 8 0
  | some place =>
    le 4 nameOffset ++ le 1 (if sym.global then 0x0f else 0x0e) ++ le 1 (place.1 + 1) ++ le 2 0 ++
      le 8 ((placed.getD place.1 default).addr + place.2)

/-- What the writer computes of an object's file: where each part lies. This is data. -/
public structure Layout where
  /-- the sections at their addresses -/
  placed : List PlacedSection
  /-- the file offset of the first section's contents, after the load commands -/
  dataStart : Nat
  /-- the bytes of the sections' contents -/
  bodies : List UInt8
  /-- the file offset of the relocations -/
  relStart : Nat
  /-- the file offset of the symbol table -/
  symStart : Nat
  /-- the file offset of the string table -/
  strStart : Nat

/-- The size of an object's load commands. -/
@[expose]
public def commandsSize (obj : Object) : Nat :=
  segmentHeaderSize + sectionHeaderSize * obj.sections.length + 24 + 24 + 80

/-- The layout of an object's file. -/
@[expose]
public def layout (obj : Object) : Layout :=
  let placed : List PlacedSection := placeSections 0 obj.sections
  let dataStart : Nat := headerSize + commandsSize obj
  let bodies : List UInt8 := sectionBodies 0 placed
  let relStart : Nat := alignUp (dataStart + bodies.length) 8
  let symStart : Nat := relStart + relocSize * (groupedRelocs obj).length
  { placed, dataStart, bodies, relStart, symStart,
    strStart := symStart + nlistSize * obj.symbols.length }

/-- The header of the `k`-th section of an object's file. -/
@[expose]
public def objectSectionHeader (obj : Object) (k : Nat) : SectionHeader :=
  let placed : PlacedSection := (layout obj).placed.getD k default
  { sectname := field16 (sectNameBytes placed.sec.kind),
    segname := field16 (segName placed.sec.kind), addr := placed.addr,
    size := placed.sec.bytes.length,
    offset := if placed.sec.kind = .bss then 0 else (layout obj).dataStart + placed.addr,
    align := Nat.log2 placed.sec.align,
    reloff :=
      (layout obj).relStart + relocSize * ((List.range k).flatMap (sectionRelocs obj)).length,
    nreloc := (sectionRelocs obj k).length, flags := sectionFlags placed.sec.kind, reserved1 := 0,
    reserved2 := 0 }

/-- The one segment command of an object's file, holding its sections. -/
@[expose]
public def objectSegment (obj : Object) : SegmentCommand :=
  { segname := field16 [], vmaddr := 0, vmsize := (layout obj).bodies.length,
    fileoff := (layout obj).dataStart, filesize := (layout obj).bodies.length, prot := 7,
    sections := (List.range obj.sections.length).map (objectSectionHeader obj) }

/-- The load commands of an object's file: its one segment, the build version, the symbol table
and the symbol table's index. -/
@[expose]
public def objectCommands (obj : Object) : List (List UInt8) :=
  [(objectSegment obj).bytes, buildVersionCommand,
    symtabCommand (layout obj).symStart obj.symbols.length (layout obj).strStart
      (paddedTable (symbolNames obj)).length,
    Dysymtab.bytes
      { nlocal := rankCount obj 0, nextdef := rankCount obj 1, nundef := rankCount obj 2 }]

/-- The symbol table of an object's file. -/
@[expose]
public def symbolTable (obj : Object) : List UInt8 :=
  ((List.range (orderedSymbols obj).length).zip (orderedSymbols obj) |>.map fun entry =>
      symbolBytes (layout obj).placed ((symbolNames obj).offset entry.1) entry.2).flatten

/-- What follows an object's load commands: the sections' contents, the relocations, the symbol
table and the string table. -/
@[expose]
public def objectData (obj : Object) : List UInt8 :=
  let fileLayout : Layout := layout obj
  fileLayout.bodies ++
    (zeros (fileLayout.relStart - (fileLayout.dataStart + fileLayout.bodies.length)) ++
      (((groupedRelocs obj).map (relocBytes obj)).flatten ++
        (symbolTable obj ++ paddedTable (symbolNames obj))))

/-- The bytes of the Mach-O relocatable object of an object. -/
@[expose]
public def relocatableBytes (obj : Object) : List UInt8 :=
  headerBytes mhObject 4 (commandsSize obj) 0 ++ ((objectCommands obj).flatten ++ objectData obj)

/-! ## Executables -/

/-- The name of the segment of an executable that holds a kind. -/
@[expose]
public def executableSegName : SectionKind → List UInt8
  | .text => textSegment
  | .rodata => rodataSegment
  | .data => dataSegment
  | .bss => bssSegment

/-- The permissions of the segment of a kind: read and execute code, read constant data, read and
write data. -/
@[expose]
public def segmentProt : SectionKind → Nat
  | .text => 5
  | .rodata => 1
  | .data | .bss => 3

/-- A section of an executable, at an address with a size and a file offset. This is data. -/
public structure SectionSpot where
  /-- the section's address -/
  addr : Nat
  /-- its size -/
  size : Nat
  /-- the file offset of its contents -/
  offset : Nat

/-- A section of an executable segment with its name, place, type and indirect symbols. -/
@[expose]
public def executableSection (kind : SectionKind) (sectname : List UInt8) (spot : SectionSpot)
    (flags : Nat) : SectionHeader :=
  { sectname := field16 sectname, segname := field16 (executableSegName kind), addr := spot.addr,
    size := spot.size, offset := spot.offset, align := 3, reloff := 0, nreloc := 0, flags,
    reserved1 := 0, reserved2 := 0 }

/-- The section of stubs of a segment of an image with `count` imports, at its start. -/
@[expose]
public def stubsHeader (count : Nat) (placed : PlacedSegment) : SectionHeader :=
  {
    executableSection .text stubsSection
      { addr := placed.segment.vaddr, size := stubSize * count, offset := placed.offset }
      (codeAttributes + sSymbolStubs) with
    align := 2, reserved2 := stubSize }

/-- The section of the words of the imports of a segment of an image with `count` imports, at
its start. -/
@[expose]
public def gotHeader (count : Nat) (placed : PlacedSegment) : SectionHeader :=
  {
    executableSection .data gotSection
      { addr := placed.segment.vaddr, size := 8 * count, offset := placed.offset }
      sNonLazyPointers with
    reserved1 := count }

/-- The section after the first `part` bytes of a segment, with a name, a kind and flags. -/
@[expose]
public def restSection (kind : SectionKind) (part : Nat) (placed : PlacedSegment) (flags : Nat) :
    SectionHeader :=
  executableSection kind (sectNameBytes kind)
    { addr := placed.segment.vaddr + part, size := placed.segment.memSize - part,
      offset := placed.offset + part }
    flags

/-- The sections of a placed segment of an image with `count` imports: the stubs and then the
code in the code's segment, the words of the imports and then the data in the data's segment, and
otherwise one section for the whole segment. -/
@[expose]
public def segmentSections (count : Nat) (placed : PlacedSegment) : List SectionHeader :=
  let segment : Segment := placed.segment
  let whole : SectionSpot :=
    { addr := segment.vaddr, size := segment.memSize,
      offset := if segment.kind = .bss then 0 else placed.offset }
  if count = 0 then
    [executableSection segment.kind (sectNameBytes segment.kind) whole (sectionFlags segment.kind)]
  else
    match segment.kind with
    | .text =>
      [stubsHeader count placed,
        { restSection .text (stubSize * count) placed codeAttributes with align := 2 }]
    | .data => [gotHeader count placed, restSection .data (8 * count) placed 0]
    | kind => [executableSection kind (sectNameBytes kind) whole (sectionFlags kind)]

/-- The segments of an image as the executable places them, after the first page, which holds
the header and the load commands. -/
@[expose]
public def placedImage (image : Image) : List PlacedSegment :=
  placeSegments pageSize pageSize image.segments

/-- The address of the executable's header, which the code's segment maps from the file's start:
the first segment's address less its offset in the file. -/
@[expose]
public def textBase (image : Image) : Nat :=
  match placedImage image with
  | [] => 0
  | first :: _ => first.segment.vaddr - first.offset

/-- The segment command of a placed segment of an image with `count` imports. The first segment,
which holds code, also maps the file from its start. -/
@[expose]
public def imageSegmentCommand (image : Image) (index : Nat) (placed : PlacedSegment) :
    SegmentCommand :=
  let segment : Segment := placed.segment
  let start : Nat := if index = 0 then placed.offset else 0
  { segname := field16 (executableSegName segment.kind), vmaddr := segment.vaddr - start,
    vmsize := alignUp (start + segment.memSize) pageSize,
    fileoff := if segment.kind = .bss then 0 else placed.offset - start,
    filesize := if segment.kind = .bss then 0 else start + segment.bytes.length,
    prot := segmentProt segment.kind, sections := segmentSections image.imports.length placed }

/-- The bytes of a number as an unsigned LEB128, of at most `fuel` bytes. -/
@[expose]
public def uleb : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, value =>
    if value < 128 then [UInt8.ofNat value]
    else UInt8.ofNat (value % 128 + 128) :: uleb fuel (value / 128)

/-- The bind opcodes that ask dyld to write the address of each import, a function of the first
library, into its word, the `index`-th of the segment `segment`, and the opcode that ends them. -/
@[expose]
public def bindOpcodes (segment : Nat) (imports : List ImageImport) : List UInt8 :=
  (imports.zipIdx.map fun (imp, index) =>
        [0x11, 0x40] ++ cString imp.symbol ++ [0x51, UInt8.ofNat (0x70 + segment)] ++
          uleb 10 (8 * index) ++
          [0x90]).flatten ++
    [0]

/-- The 16 bytes of the symbol of an import, undefined and bound to the first library. -/
@[expose]
public def importSymbolBytes (nameOffset : Nat) : List UInt8 :=
  le 4 nameOffset ++ le 1 1 ++ le 1 0 ++ le 2 0x100 ++ le 8 0

/-- The string table of an image's imports. -/
@[expose]
public def importNames (image : Image) : StringTable :=
  StringTable.build (image.imports.map ImageImport.symbol)

/-- The pieces of an executable's `__LINKEDIT`, as the writer lays them out. This is data. -/
public structure LinkEdit where
  /-- the bind opcodes, padded to a multiple of 8 -/
  bind : List UInt8
  /-- the symbol table -/
  symbols : List UInt8
  /-- the string table, padded to a multiple of 8 -/
  strings : List UInt8
  /-- the indirect symbol table -/
  indirect : List UInt8

/-- The `__LINKEDIT` of an image. -/
@[expose]
public def linkEdit (image : Image) : LinkEdit :=
  let count : Nat := image.imports.length
  let dataIndex : Nat := image.segments.findIdx (·.kind = .data)
  let bind : List UInt8 := bindOpcodes (dataIndex + 1) image.imports
  { bind := bind ++ zeros (alignUp bind.length 8 - bind.length),
    symbols :=
      ((List.range count).map fun i => importSymbolBytes ((importNames image).offset i)).flatten,
    strings := paddedTable (importNames image),
    indirect := ((List.range count ++ List.range count).map (le 4)).flatten }

/-- The file offset of an image's `__LINKEDIT`, the first page boundary after the segments. -/
@[expose]
public def linkEditOffset (image : Image) : Nat :=
  alignUp (pageSize + (segmentBodies pageSize (placedImage image)).length) pageSize

/-- The library every executable imports its functions from. -/
@[expose]
public def libSystem : String :=
  "/usr/lib/libSystem.B.dylib"

/-- The segment command of `__PAGEZERO`, the unmapped 4 GiB below the header. -/
@[expose]
public def pageZeroCommand (image : Image) : SegmentCommand :=
  { segname := field16 pageZeroSegment, vmaddr := 0, vmsize := textBase image, fileoff := 0,
    filesize := 0, prot := 0, sections := [] }

/-- The segment commands of an image's segments. -/
@[expose]
public def imageCommands (image : Image) : List (List UInt8) :=
  ((List.range image.segments.length).zip (placedImage image)).map fun (index, placed) =>
    (imageSegmentCommand image index placed).bytes

/-- The size of an image's `__LINKEDIT`. -/
@[expose]
public def linkEditSize (image : Image) : Nat :=
  (linkEdit image).bind.length + (linkEdit image).symbols.length + (linkEdit image).strings.length +
    (linkEdit image).indirect.length

/-- The segment command of `__LINKEDIT`, read-only after the image's segments. -/
@[expose]
public def linkEditCommand (image : Image) : SegmentCommand :=
  let lastEnd : Nat :=
    (image.segments.map fun segment => segment.vaddr + segment.memSize).foldl max 0
  { segname := field16 linkEditSegment, vmaddr := alignUp lastEnd pageSize,
    vmsize := alignUp (linkEditSize image) pageSize, fileoff := linkEditOffset image,
    filesize := linkEditSize image, prot := 1, sections := [] }

/-- The load commands of an executable after its image's segments: `__LINKEDIT`, the bind
opcodes, the symbol table and its index, dyld, a UUID, the platform, the entry and libSystem. -/
@[expose]
public def linkEditCommands (image : Image) : List (List UInt8) :=
  let edit : LinkEdit := linkEdit image
  let editOff : Nat := linkEditOffset image
  let symoff : Nat := editOff + edit.bind.length
  let stroff : Nat := symoff + edit.symbols.length
  let count : Nat := image.imports.length
  [(linkEditCommand image).bytes,
    command lcDyldInfoOnly (le 4 0 ++ le 4 0 ++ le 4 editOff ++ le 4 edit.bind.length ++ zeros 24),
    symtabCommand symoff count stroff edit.strings.length,
    Dysymtab.bytes
      { nlocal := 0, nextdef := 0, nundef := count, indirectOff := stroff + edit.strings.length,
        nindirect := 2 * count },
    command lcLoadDylinker (le 4 12 ++ dyldPath),
    command lcUuid
      [0x6d, 0x69, 0x6c, 0x6c, 0x69, 0x70, 0x65, 0x64, 0x40, 0x00, 0x40, 0x00, 0x80, 0x00, 0x00,
        0x01],
    buildVersionCommand, command lcMain (le 8 (image.entry - textBase image) ++ le 8 0),
    command lcLoadDylib (le 4 24 ++ le 4 2 ++ le 4 0x05416402 ++ le 4 0x10000 ++ libSystemPath)]

/-- The load commands of an image's executable. -/
@[expose]
public def executableCommands (image : Image) : List (List UInt8) :=
  (pageZeroCommand image).bytes :: (imageCommands image ++ linkEditCommands image)

/-- The first page of an image's executable: the header and the load commands, padded with
zeros. -/
@[expose]
public def executablePrefix (image : Image) : List UInt8 :=
  let commands : List UInt8 := (executableCommands image).flatten
  headerBytes mhExecute (executableCommands image).length commands.length executableFlags ++
    commands ++
    zeros (pageSize - headerSize - commands.length)

/-- The bytes of the Mach-O executable of an image: the header and commands on the first page,
the segments each at a file offset congruent to its address, and `__LINKEDIT` from the next page
boundary. -/
@[expose]
public def executableBytes (image : Image) : List UInt8 :=
  let bodies : List UInt8 := segmentBodies pageSize (placedImage image)
  let edit : LinkEdit := linkEdit image
  executablePrefix image ++
    (bodies ++
      (zeros (linkEditOffset image - (pageSize + bodies.length)) ++
        (edit.bind ++ edit.symbols ++ edit.strings ++ edit.indirect)))

end Millipede.MachO
