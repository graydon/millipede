module

public import Millipede.Object.Image
public import Millipede.Core.Memory

/-!
# ELF writer

The writer gives the bytes of an ELF64 file for Linux on the object's machine, x86-64, AArch64 or RISC-V 64,
either a relocatable object (`ET_REL`) from an `Obj.Object` or an executable from a linked
`Obj.Image`. The model of each
file is a list of bytes, built by `relocatableBytes` and `executableBytes`, and `writeRelocatable`
and `writeExecutable` give the same bytes as a `ByteArray`, which `writeRelocatable_data` and
`writeExecutable_data` state.

A relocatable object holds its sections in order, then one `.rela` section for each section with
relocations, an empty `.note.GNU-stack` that asks for a stack that is not executable, the symbol
table, the string tables and last the section header table. A local symbol always comes before a
global one in the symbol table, as ELF requires, so the writer renumbers the symbols and their
relocations.

An executable holds the file header, the program headers and the segments, each at a file offset
congruent to its address modulo the page size so that the kernel can map it. A position
independent image is an `ET_DYN` file without an interpreter or dynamic section, which the kernel
loads at a page-aligned address of its choice, so every relocation in it must have been relative.
-/

@[expose] public section

namespace Millipede.Elf

open Millipede.Obj

/-! ## Bytes -/

/-- The little-endian bytes of the low `count` bytes of a number. -/
def le (count value : Nat) : List UInt8 :=
  Memory.natBytes value count

/-- A signed number as 8 little-endian bytes in two's complement. -/
def leInt64 (value : Int) : List UInt8 :=
  le 8 (value % (2 ^ 64 : Int)).toNat

/-- The smallest multiple of `align` at or above `pos`, where an alignment of zero means one. -/
def alignUp (pos align : Nat) : Nat :=
  if align ≤ 1 then pos else (pos + align - 1) / align * align

/-- `count` zero bytes. -/
def zeros (count : Nat) : List UInt8 :=
  List.replicate count 0

/-- The bytes of a name followed by the zero that ends it in a string table. -/
def cString (name : String) : List UInt8 :=
  name.toUTF8.toList ++ [0]

/-- A string table and where each of its names starts. This is data. -/
structure StringTable where
  /-- the table's bytes, starting with the empty name -/
  bytes : List UInt8
  /-- the offset of each name in `bytes`, in the order the names were given -/
  offsets : List Nat

/-- The string table of a list of names, starting with the empty name as ELF requires. -/
def StringTable.build (names : List String) : StringTable :=
  names.foldl (fun (table : StringTable) (name : String) =>
      { bytes := table.bytes ++ cString name, offsets := table.offsets ++ [table.bytes.length] })
    { bytes := [0], offsets := [] }

/-- The offset of the `index`-th name of a string table. -/
def StringTable.offset (table : StringTable) (index : Nat) : Nat :=
  table.offsets.getD index 0

/-! ## ELF constants -/

/-- The size of the ELF64 file header. -/
def fileHeaderSize : Nat := 64

/-- The size of one ELF64 section header. -/
def sectionHeaderSize : Nat := 64

/-- The size of one ELF64 program header. -/
def programHeaderSize : Nat := 56

/-- The size of one ELF64 symbol and of one relocation with addend. -/
def entrySize : Nat := 24

/-- The page size the executable's segments are aligned to. -/
def pageSize : Nat := 4096

/-- Section types: `SHT_PROGBITS`, `SHT_SYMTAB`, `SHT_STRTAB`, `SHT_RELA`, `SHT_NOBITS`. -/
def shtProgbits : Nat := 1
@[inherit_doc shtProgbits] def shtSymtab : Nat := 2
@[inherit_doc shtProgbits] def shtStrtab : Nat := 3
@[inherit_doc shtProgbits] def shtRela : Nat := 4
@[inherit_doc shtProgbits] def shtNobits : Nat := 8

/-- Relocation types: `R_X86_64_64`, `R_X86_64_PC32` and `R_X86_64_PLT32`. -/
def rX86_64_64 : Nat := 1
@[inherit_doc rX86_64_64] def rX86_64_PC32 : Nat := 2
@[inherit_doc rX86_64_64] def rX86_64_PLT32 : Nat := 4

/-- Relocation types: `R_AARCH64_ABS64`, `R_AARCH64_PREL32` and `R_AARCH64_CALL26`. -/
def rAArch64_ABS64 : Nat := 257
@[inherit_doc rAArch64_ABS64] def rAArch64_PREL32 : Nat := 261
@[inherit_doc rAArch64_ABS64] def rAArch64_CALL26 : Nat := 283

/-- Relocation types: `R_RISCV_64`, `R_RISCV_32_PCREL` and `R_RISCV_JAL`. -/
def rRiscv_64 : Nat := 2
@[inherit_doc rRiscv_64] def rRiscv_32_PCREL : Nat := 57
@[inherit_doc rRiscv_64] def rRiscv_JAL : Nat := 17

/-- The section flags of a section kind: `SHF_ALLOC` with `SHF_EXECINSTR` for code and
`SHF_WRITE` for data. -/
def sectionFlags : SectionKind → Nat
  | .text => 6
  | .rodata => 2
  | .data => 3
  | .bss => 3

/-- The segment flags of a section kind: `PF_R` with `PF_X` for code and `PF_W` for data. -/
def segmentFlags : SectionKind → Nat
  | .text => 5
  | .rodata => 4
  | .data => 6
  | .bss => 6

/-- The ELF identification bytes: magic, 64-bit class, little-endian, version 1, System V ABI. -/
def ident : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ zeros 8

/-- The fields of a file header that differ between files. This is data. -/
structure FileHeader where
  /-- `ET_REL`, `ET_EXEC` or `ET_DYN` -/
  fileType : Nat
  /-- the machine -/
  machine : Machine
  /-- the entry address -/
  entry : Nat
  /-- the file offset of the program headers, or zero -/
  phoff : Nat
  /-- the number of program headers -/
  phnum : Nat
  /-- the file offset of the section headers, or zero -/
  shoff : Nat
  /-- the number of section headers -/
  shnum : Nat
  /-- the index of the section names' string table -/
  shstrndx : Nat

/-- The 64 bytes of a file header. -/
def FileHeader.bytes (header : FileHeader) : List UInt8 :=
  ident ++ le 2 header.fileType ++ le 2 header.machine.number ++ le 4 1 ++ le 8 header.entry ++
    le 8 header.phoff ++ le 8 header.shoff ++ le 4 0 ++ le 2 fileHeaderSize ++
    le 2 (if header.phnum = 0 then 0 else programHeaderSize) ++ le 2 header.phnum ++
    le 2 (if header.shnum = 0 then 0 else sectionHeaderSize) ++ le 2 header.shnum ++
    le 2 header.shstrndx

/-! ## Relocatable objects -/

/-- One section of an ELF file being written, with its contents. This is data. -/
structure SectionEntry where
  /-- the section's name -/
  name : String
  /-- the section type -/
  type : Nat
  /-- the section flags -/
  flags : Nat
  /-- the index of a related section -/
  link : Nat := 0
  /-- extra information whose meaning depends on the type -/
  info : Nat := 0
  /-- the alignment of the section's contents -/
  align : Nat
  /-- the size of one entry, for a table -/
  entsize : Nat := 0
  /-- the bytes the file holds, empty for `SHT_NOBITS` -/
  body : List UInt8
  /-- the section's size, which is `body.length` except for `SHT_NOBITS` -/
  size : Nat

/-- A section of an object as an ELF section. -/
def objectSection (sec : Section) : SectionEntry :=
  if sec.kind = .bss then
    { name := sec.name, type := shtNobits, flags := sectionFlags sec.kind, align := sec.align,
      body := [], size := sec.bytes.length }
  else
    { name := sec.name, type := shtProgbits, flags := sectionFlags sec.kind, align := sec.align,
      body := sec.bytes, size := sec.bytes.length }

/-- Whether a symbol is global in the ELF file. An import is always global, because a local
symbol cannot be resolved by another object. -/
def elfGlobal (sym : Symbol) : Bool :=
  sym.global || sym.def?.isNone

/-- The indices of an object's symbols in the order the ELF symbol table holds them, locals
first. -/
def symbolOrder (obj : Object) : List Nat :=
  let indexed : List (Nat × Symbol) := (List.range obj.symbols.length).zip obj.symbols
  (indexed.filter (fun entry => !elfGlobal entry.2)).map Prod.fst ++
    (indexed.filter (fun entry => elfGlobal entry.2)).map Prod.fst

/-- The number of local symbols of an object. -/
def localCount (obj : Object) : Nat :=
  (obj.symbols.filter fun sym => !elfGlobal sym).length

/-- The ELF symbol index of an object's symbol, after the null symbol. -/
def elfSymbolIndex (obj : Object) (index : Nat) : Nat :=
  1 + (symbolOrder obj).idxOf index

/-- Whether a section of an object holds code. -/
def isTextSection (obj : Object) (index : Nat) : Bool :=
  match obj.sections[index]? with
  | some sec => sec.kind = .text
  | none => false

/-- The ELF relocation type of a relocation. On x86-64 a relative relocation to a function, which
is an import or a symbol defined in code, is `R_X86_64_PLT32` as for a `call`, and any other
relative relocation is `R_X86_64_PC32`. A kind the machine does not have is type 0, `R_*_NONE`,
which no well-formed object holds. -/
def relocType (obj : Object) (reloc : Reloc) : Nat :=
  match obj.machine, reloc.kind with
  | .x86_64, .abs64 => rX86_64_64
  | .x86_64, .pc32 =>
    match (obj.symbols[reloc.symbol]?).bind Symbol.def? with
    | none => rX86_64_PLT32
    | some place => if isTextSection obj place.1 then rX86_64_PLT32 else rX86_64_PC32
  | .x86_64, .call26 | .x86_64, .jal => 0
  | .aarch64, .abs64 => rAArch64_ABS64
  | .aarch64, .pc32 => rAArch64_PREL32
  | .aarch64, .call26 => rAArch64_CALL26
  | .aarch64, .jal => 0
  | .riscv64, .abs64 => rRiscv_64
  | .riscv64, .pc32 => rRiscv_32_PCREL
  | .riscv64, .jal => rRiscv_JAL
  | .riscv64, .call26 => 0

/-- The 24 bytes of one relocation with addend. -/
def relocBytes (obj : Object) (reloc : Reloc) : List UInt8 :=
  le 8 reloc.offset ++ le 8 (elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc) ++
    leInt64 reloc.addend

/-- The ELF symbol type and binding of a symbol, packed as `st_info`. -/
def symbolInfo (obj : Object) (sym : Symbol) : Nat :=
  let binding : Nat := if elfGlobal sym then 1 else 0
  let type : Nat :=
    match sym.def? with
    | none => 0
    | some place => if isTextSection obj place.1 then 2 else 1
  binding * 16 + type

/-- The 24 bytes of one symbol, given the offset of its name. -/
def symbolBytes (obj : Object) (nameOffset : Nat) (sym : Symbol) : List UInt8 :=
  let place : Nat × Nat := sym.def?.getD (0, 0)
  let shndx : Nat := if sym.def?.isSome then place.1 + 1 else 0
  le 4 nameOffset ++ le 1 (symbolInfo obj sym) ++ le 1 0 ++ le 2 shndx ++ le 8 place.2 ++
    le 8 sym.size

/-- The sections of an object that have relocations, with their indices. -/
def withRelocs (obj : Object) : List (Nat × Section) :=
  ((List.range obj.sections.length).zip obj.sections).filter fun entry =>
    obj.relocs.any fun reloc => reloc.sectionIdx = entry.1

/-- The `.rela` section the writer gives a section of an object with relocations. Its link is the
symbol table, which follows the relocation sections and `.note.GNU-stack`. -/
def relaEntry (obj : Object) (entry : Nat × Section) : SectionEntry :=
  let body : List UInt8 :=
    ((obj.relocs.filter fun reloc => reloc.sectionIdx = entry.1).map (relocBytes obj)).flatten
  { name := ".rela" ++ entry.2.name, type := shtRela, flags := 0x40,
    link := obj.sections.length + (withRelocs obj).length + 2, info := entry.1 + 1, align := 8,
    entsize := entrySize, body := body, size := body.length }

/-- The symbols of an object in the order of its symbol table. -/
def orderedSymbols (obj : Object) : List Symbol :=
  (symbolOrder obj).map fun index => obj.symbols.getD index default

/-- The string table of an object's symbol names. -/
def symbolNames (obj : Object) : StringTable :=
  StringTable.build ((orderedSymbols obj).map Symbol.name)

/-- The symbol table of an object's file. -/
def symbolTable (obj : Object) : List UInt8 :=
  zeros entrySize ++ ((List.range (orderedSymbols obj).length).zip (orderedSymbols obj) |>.map
    fun entry => symbolBytes obj ((symbolNames obj).offset entry.1) entry.2).flatten

/-- The section names' table of an object's file. -/
def sectionNames (obj : Object) : StringTable :=
  StringTable.build ((obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry obj)).map
    SectionEntry.name ++ [".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"])

/-- The sections of an object's file that follow its relocation sections. -/
def tailSections (obj : Object) : List SectionEntry :=
  [{ name := ".note.GNU-stack", type := shtProgbits, flags := 0, align := 1, body := [],
     size := 0 },
   { name := ".symtab", type := shtSymtab, flags := 0,
     link := obj.sections.length + (withRelocs obj).length + 3,
     info := 1 + localCount obj, align := 8, entsize := entrySize, body := symbolTable obj,
     size := (symbolTable obj).length },
   { name := ".strtab", type := shtStrtab, flags := 0, align := 1,
     body := (symbolNames obj).bytes, size := (symbolNames obj).bytes.length },
   { name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
     body := (sectionNames obj).bytes, size := (sectionNames obj).bytes.length }]

/-- The ELF sections of an object after the null section: its own sections, one `.rela` section
for each of them with relocations, `.note.GNU-stack`, `.symtab`, `.strtab` and `.shstrtab`. -/
def fileSections (obj : Object) : List SectionEntry :=
  obj.sections.map objectSection ++ ((withRelocs obj).map (relaEntry obj) ++ tailSections obj)

/-- A section placed in the file: the section and the offset of its contents. This is data. -/
structure PlacedSection where
  /-- the section -/
  entry : SectionEntry
  /-- the file offset of its contents -/
  offset : Nat

/-- Place sections one after another from `pos`, each at its alignment. -/
def placeSections (pos : Nat) : List SectionEntry → List PlacedSection
  | [] => []
  | entry :: rest =>
    let offset : Nat := alignUp pos entry.align
    { entry := entry, offset := offset } :: placeSections (offset + entry.body.length) rest

/-- The end of the last placed section's contents, or `pos` when there is none. -/
def placedEnd (pos : Nat) : List PlacedSection → Nat
  | [] => pos
  | placed :: rest => placedEnd (placed.offset + placed.entry.body.length) rest

/-- The contents of placed sections from `pos`, with the padding before each. -/
def placedBodies (pos : Nat) : List PlacedSection → List UInt8
  | [] => []
  | placed :: rest =>
    zeros (placed.offset - pos) ++ placed.entry.body ++
      placedBodies (placed.offset + placed.entry.body.length) rest

/-- The 64 bytes of a section header, given the offset of the section's name. -/
def sectionHeaderBytes (nameOffset : Nat) (placed : PlacedSection) : List UInt8 :=
  let entry : SectionEntry := placed.entry
  le 4 nameOffset ++ le 4 entry.type ++ le 8 entry.flags ++ le 8 0 ++ le 8 placed.offset ++
    le 8 entry.size ++ le 4 entry.link ++ le 4 entry.info ++ le 8 (max entry.align 1) ++
    le 8 entry.entsize

/-- The sections of an object's file as the writer places them after the file header. -/
def placedFile (obj : Object) : List PlacedSection :=
  placeSections fileHeaderSize (fileSections obj)

/-- The file offset of an object's section header table, after the sections' contents. -/
def headersOffset (obj : Object) : Nat :=
  alignUp (placedEnd fileHeaderSize (placedFile obj)) 8

/-- The section header table of an object's file, the null header first. -/
def headerTable (obj : Object) : List UInt8 :=
  zeros sectionHeaderSize ++ ((List.range (placedFile obj).length).zip (placedFile obj) |>.map
    fun entry => sectionHeaderBytes ((sectionNames obj).offset entry.1) entry.2).flatten

/-- The file header the writer gives an object. -/
def relocatableHeader (obj : Object) : FileHeader :=
  { fileType := 1, machine := obj.machine, entry := 0, phoff := 0, phnum := 0,
    shoff := headersOffset obj,
    shnum := (placedFile obj).length + 1, shstrndx := (placedFile obj).length }

/-- The bytes of the ELF relocatable object of an object: its file header, its sections' contents
and its section headers. This is the model that `writeRelocatable` is proved equal to. -/
def relocatableBytes (obj : Object) : List UInt8 :=
  (relocatableHeader obj).bytes ++
    (placedBodies fileHeaderSize (placedFile obj) ++
      zeros (headersOffset obj - placedEnd fileHeaderSize (placedFile obj)) ++ headerTable obj)

/-- The bytes of the ELF relocatable object of an object. -/
def writeRelocatable (obj : Object) : ByteArray :=
  ⟨(relocatableBytes obj).toArray⟩

/-- `writeRelocatable` gives the bytes of the model `relocatableBytes`. -/
theorem writeRelocatable_data (obj : Object) :
    (writeRelocatable obj).data.toList = relocatableBytes obj := by
  simp [writeRelocatable]

/-! ## Executables -/

/-- A segment placed in the file: the segment and the file offset of its bytes. This is data. -/
structure PlacedSegment where
  /-- the segment -/
  segment : Segment
  /-- the file offset of its bytes, congruent to its address modulo the page size -/
  offset : Nat

/-- The first file offset at or above `pos` that is congruent to `vaddr` modulo the page size. -/
def congruentOffset (pos vaddr : Nat) : Nat :=
  let candidate : Nat := pos / pageSize * pageSize + vaddr % pageSize
  if pos ≤ candidate then candidate else candidate + pageSize

/-- Place segments one after another from `pos`, each at a file offset congruent to its
address. -/
def placeSegments (pos : Nat) : List Segment → List PlacedSegment
  | [] => []
  | segment :: rest =>
    let offset : Nat := congruentOffset pos segment.vaddr
    { segment := segment, offset := offset } :: placeSegments (offset + segment.bytes.length) rest

/-- The bytes of placed segments from `pos`, with the padding before each. -/
def segmentBodies (pos : Nat) : List PlacedSegment → List UInt8
  | [] => []
  | placed :: rest =>
    zeros (placed.offset - pos) ++ placed.segment.bytes ++
      segmentBodies (placed.offset + placed.segment.bytes.length) rest

/-- The program header type of a loadable segment, `PT_LOAD`. -/
def ptLoad : Nat := 1

/-- The program header type that gives the stack's permissions, `PT_GNU_STACK`. -/
def ptGnuStack : Nat := 0x6474e551

/-- The 56 bytes of the program header of a placed segment. -/
def loadHeaderBytes (placed : PlacedSegment) : List UInt8 :=
  let segment : Segment := placed.segment
  le 4 ptLoad ++ le 4 (segmentFlags segment.kind) ++ le 8 placed.offset ++ le 8 segment.vaddr ++
    le 8 segment.vaddr ++ le 8 segment.bytes.length ++ le 8 segment.memSize ++ le 8 pageSize

/-- The 56 bytes of the program header that makes the stack readable and writable but not
executable. -/
def stackHeaderBytes : List UInt8 :=
  le 4 ptGnuStack ++ le 4 6 ++ zeros 40 ++ le 8 16

/-- The bytes of the ELF executable of an image. This is the model that `writeExecutable` is
proved equal to. -/
def executableBytes (image : Image) : List UInt8 :=
  let phnum : Nat := image.segments.length + 1
  let headersEnd : Nat := fileHeaderSize + phnum * programHeaderSize
  let placed : List PlacedSegment := placeSegments headersEnd image.segments
  let header : FileHeader :=
    { fileType := if image.positionIndependent then 3 else 2, machine := image.machine,
      entry := image.entry,
      phoff := fileHeaderSize, phnum := phnum, shoff := 0, shnum := 0, shstrndx := 0 }
  header.bytes ++ (placed.map loadHeaderBytes).flatten ++ stackHeaderBytes ++
    segmentBodies headersEnd placed

/-- The bytes of the ELF executable of an image. -/
def writeExecutable (image : Image) : ByteArray :=
  ⟨(executableBytes image).toArray⟩

/-- `writeExecutable` gives the bytes of the model `executableBytes`. -/
theorem writeExecutable_data (image : Image) :
    (writeExecutable image).data.toList = executableBytes image := by
  simp [writeExecutable]

end Millipede.Elf
