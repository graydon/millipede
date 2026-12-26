module

public import Millipede.Object.Image

/-!
# ELF writer

The writer gives the bytes of an ELF32 or ELF64 file for Linux, a relocatable object (`ET_REL`)
from an `Obj.Object` by `relocatableBytes` or an executable from an `Obj.Image` by
`executableBytes`.

A relocatable object holds its sections in order, a `.rela` section for each section with
relocations, an empty `.note.GNU-stack` that asks for a stack that is not executable, the symbol
table, the string tables and the section header table. ELF wants local symbols first, so the
writer renumbers the symbols and their relocations.

An executable holds the file header, the program headers and the segments, each at a file offset
congruent to its address modulo the page size. A position independent image is an `ET_DYN` file
without an interpreter, which the kernel loads at an address of its choice.
-/

namespace Millipede.Elf

open Millipede.Obj Millipede.Bytes

/-! ## ELF constants -/

/-- The size of the ELF64 file header. -/
@[expose] public def fileHeaderSize64 : Nat :=
  64

/-- The size of one ELF64 section header. -/
@[expose] public def sectionHeaderSize64 : Nat :=
  64

/-- The size of one ELF64 program header. -/
@[expose] public def programHeaderSize64 : Nat :=
  56

/-- The size of one ELF64 symbol. -/
@[expose] public def symEntrySize64 : Nat :=
  24

/-- The size of one ELF64 relocation with addend. -/
@[expose] public def relaEntrySize64 : Nat :=
  24

/-- The size of the ELF32 file header. -/
@[expose] public def fileHeaderSize32 : Nat :=
  52

/-- The size of one ELF32 section header. -/
@[expose] public def sectionHeaderSize32 : Nat :=
  40

/-- The size of one ELF32 program header. -/
@[expose] public def programHeaderSize32 : Nat :=
  32

/-- The size of one ELF32 symbol. -/
@[expose] public def symEntrySize32 : Nat :=
  16

/-- The size of one ELF32 relocation with addend. -/
@[expose] public def relaEntrySize32 : Nat :=
  12

/-- The page size the executable's segments are aligned to. -/
@[expose] public def pageSize : Nat :=
  4096

/-- Section types: `SHT_PROGBITS`, `SHT_SYMTAB`, `SHT_STRTAB`, `SHT_RELA`, `SHT_NOBITS`. -/
@[expose] public def shtProgbits : Nat :=
  1

@[inherit_doc shtProgbits, expose] public def shtSymtab : Nat :=
  2

@[inherit_doc shtProgbits, expose] public def shtStrtab : Nat :=
  3

@[inherit_doc shtProgbits, expose] public def shtRela : Nat :=
  4

@[inherit_doc shtProgbits, expose] public def shtNobits : Nat :=
  8

/-- Relocation types: `R_X86_64_64`, `R_X86_64_PC32` and `R_X86_64_PLT32`. -/
@[expose] public def rX86_64_64 : Nat :=
  1

@[inherit_doc rX86_64_64, expose] public def rX86_64_PC32 : Nat :=
  2

@[inherit_doc rX86_64_64, expose] public def rX86_64_PLT32 : Nat :=
  4

/-- Relocation types: `R_AARCH64_ABS64`, `R_AARCH64_PREL32` and `R_AARCH64_CALL26`. -/
@[expose] public def rAArch64_ABS64 : Nat :=
  257

@[inherit_doc rAArch64_ABS64, expose] public def rAArch64_PREL32 : Nat :=
  261

@[inherit_doc rAArch64_ABS64, expose] public def rAArch64_CALL26 : Nat :=
  283

/-- Relocation types: `R_RISCV_32`, `R_RISCV_64`, `R_RISCV_32_PCREL` and `R_RISCV_JAL`. -/
@[expose] public def rRiscv_32 : Nat :=
  1

@[inherit_doc rRiscv_32, expose] public def rRiscv_64 : Nat :=
  2

@[inherit_doc rRiscv_64, expose] public def rRiscv_32_PCREL : Nat :=
  57

@[inherit_doc rRiscv_64, expose] public def rRiscv_JAL : Nat :=
  17

/-- Section flags: `SHF_ALLOC`, with `SHF_EXECINSTR` for code and `SHF_WRITE` for data. -/
@[expose] public def sectionFlags : SectionKind → Nat
  | .text => 6
  | .rodata => 2
  | .data => 3
  | .bss => 3

/-- The segment flags of a section kind: `PF_R` with `PF_X` for code and `PF_W` for data. -/
@[expose] public def segmentFlags : SectionKind → Nat
  | .text => 5
  | .rodata => 4
  | .data => 6
  | .bss => 6

/-- The ELF64 identification bytes: magic, 64-bit class, little-endian, version 1, System V ABI. -/
@[expose] public def ident64 : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ zeros 8

/-- The ELF32 identification bytes: magic, 32-bit class, little-endian, version 1, System V ABI. -/
@[expose] public def ident32 : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 1, 1, 1, 0] ++ zeros 8

/-- The fields of a file header that differ between files. This is data. -/
public structure FileHeader where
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

/-- The 64 bytes of an ELF64 file header. -/
@[expose] public def FileHeader.bytes64 (header : FileHeader) : List UInt8 :=
  ident64 ++ le 2 header.fileType ++ le 2 header.machine.number ++ le 4 1 ++ le 8 header.entry ++
    le 8 header.phoff ++
    le 8 header.shoff ++
    le 4 0 ++
    le 2 fileHeaderSize64 ++
    le 2 (if header.phnum = 0 then 0 else programHeaderSize64) ++
    le 2 header.phnum ++
    le 2 (if header.shnum = 0 then 0 else sectionHeaderSize64) ++
    le 2 header.shnum ++
    le 2 header.shstrndx

/-- The 52 bytes of an ELF32 file header. -/
@[expose] public def FileHeader.bytes32 (header : FileHeader) : List UInt8 :=
  ident32 ++ le 2 header.fileType ++ le 2 header.machine.number ++ le 4 1 ++ le 4 header.entry ++
    le 4 header.phoff ++
    le 4 header.shoff ++
    le 4 0 ++
    le 2 fileHeaderSize32 ++
    le 2 (if header.phnum = 0 then 0 else programHeaderSize32) ++
    le 2 header.phnum ++
    le 2 (if header.shnum = 0 then 0 else sectionHeaderSize32) ++
    le 2 header.shnum ++
    le 2 header.shstrndx

/-! ## Relocatable objects -/

/-- One section of an ELF file being written, with its contents. This is data. -/
public structure SectionEntry where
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
@[expose] public def objectSection (sec : Section) : SectionEntry :=
  if sec.kind = .bss then
    { name := sec.name, type := shtNobits, flags := sectionFlags sec.kind, align := sec.align,
      body := [], size := sec.bytes.length }
  else
    { name := sec.name, type := shtProgbits, flags := sectionFlags sec.kind, align := sec.align,
      body := sec.bytes, size := sec.bytes.length }

/-- Whether a symbol is global in the ELF file, as an import always is. -/
@[expose] public def elfGlobal (sym : Symbol) : Bool :=
  sym.global || sym.def?.isNone

/-- The indices of an object's symbols in ELF symbol table order, locals first. -/
@[expose] public def symbolOrder (obj : Object) : List Nat :=
  let indexed : List (Nat × Symbol) := (List.range obj.symbols.length).zip obj.symbols
  (indexed.filter (fun entry => !elfGlobal entry.2)).map Prod.fst ++
    (indexed.filter (fun entry => elfGlobal entry.2)).map Prod.fst

/-- The number of local symbols of an object. -/
@[expose] public def localCount (obj : Object) : Nat :=
  (obj.symbols.filter fun sym => !elfGlobal sym).length

/-- The ELF symbol index of an object's symbol, after the null symbol. -/
@[expose] public def elfSymbolIndex (obj : Object) (index : Nat) : Nat :=
  1 + (symbolOrder obj).idxOf index

/-- Whether a section of an object holds code. -/
@[expose] public def isTextSection (obj : Object) (index : Nat) : Bool :=
  match obj.sections[index]? with
  | some sec => sec.kind = .text
  | none => false

/-- The ELF relocation type of a relocation. On x86-64 a relative relocation to a function is
`R_X86_64_PLT32`, and any other is `R_X86_64_PC32`. A kind the machine lacks is type 0. -/
@[expose] public def relocType (obj : Object) (reloc : Reloc) : Nat :=
  match obj.machine, reloc.kind with
  | .x86_64, .abs64 => rX86_64_64
  | .x86_64, .pc32 =>
    match (obj.symbols[reloc.symbol]?).bind Symbol.def? with
    | none => rX86_64_PLT32
    | some place => if isTextSection obj place.1 then rX86_64_PLT32 else rX86_64_PC32
  | .x86_64, .call26 | .x86_64, .jal | .x86_64, .abs32 => 0
  | .aarch64, .abs64 => rAArch64_ABS64
  | .aarch64, .pc32 => rAArch64_PREL32
  | .aarch64, .call26 => rAArch64_CALL26
  | .aarch64, .jal | .aarch64, .abs32 => 0
  | .riscv64, .abs64 => rRiscv_64
  | .riscv64, .pc32 => rRiscv_32_PCREL
  | .riscv64, .jal => rRiscv_JAL
  | .riscv64, .call26 | .riscv64, .abs32 => 0
  | .riscv32, .abs32 => rRiscv_32
  | .riscv32, .pc32 => rRiscv_32_PCREL
  | .riscv32, .jal => rRiscv_JAL
  | .riscv32, .call26 | .riscv32, .abs64 => 0

/-- The 24 bytes of one ELF64 relocation with addend. -/
@[expose] public def relocBytes64 (obj : Object) (reloc : Reloc) : List UInt8 :=
  le 8 reloc.offset ++ le 8 (elfSymbolIndex obj reloc.symbol * 2 ^ 32 + relocType obj reloc) ++
    leInt64 reloc.addend

/-- The 12 bytes of one ELF32 relocation with addend. -/
@[expose] public def relocBytes32 (obj : Object) (reloc : Reloc) : List UInt8 :=
  le 4 reloc.offset ++ le 4 (elfSymbolIndex obj reloc.symbol * 2 ^ 8 + relocType obj reloc) ++
    leInt32 reloc.addend

/-- The ELF symbol type and binding of a symbol, packed as `st_info`. -/
@[expose] public def symbolInfo (obj : Object) (sym : Symbol) : Nat :=
  let binding : Nat := if elfGlobal sym then 1 else 0
  let type : Nat :=
    match sym.def? with
    | none => 0
    | some place => if isTextSection obj place.1 then 2 else 1
  binding * 16 + type

/-- The 24 bytes of one ELF64 symbol, given the offset of its name. -/
@[expose] public def symbolBytes64 (obj : Object) (nameOffset : Nat) (sym : Symbol) : List UInt8 :=
  let place : Nat × Nat := sym.def?.getD (0, 0)
  let shndx : Nat := if sym.def?.isSome then place.1 + 1 else 0
  le 4 nameOffset ++ le 1 (symbolInfo obj sym) ++ le 1 0 ++ le 2 shndx ++ le 8 place.2 ++
    le 8 sym.size

/-- The 16 bytes of one ELF32 symbol, given the offset of its name. -/
@[expose] public def symbolBytes32 (obj : Object) (nameOffset : Nat) (sym : Symbol) : List UInt8 :=
  let place : Nat × Nat := sym.def?.getD (0, 0)
  let shndx : Nat := if sym.def?.isSome then place.1 + 1 else 0
  le 4 nameOffset ++ le 4 place.2 ++ le 4 sym.size ++ le 1 (symbolInfo obj sym) ++ le 1 0 ++
    le 2 shndx

/-- The sections of an object that have relocations, with their indices. -/
@[expose] public def withRelocs (obj : Object) : List (Nat × Section) :=
  ((List.range obj.sections.length).zip obj.sections).filter fun entry =>
    obj.relocs.any fun reloc => reloc.sectionIdx = entry.1

/-- The `.rela` section the ELF64 writer gives a section of an object with relocations. Its link
is the symbol table, which follows the relocation sections and `.note.GNU-stack`. -/
@[expose] public def relaEntry64 (obj : Object) (entry : Nat × Section) : SectionEntry :=
  let body : List UInt8 :=
    ((obj.relocs.filter fun reloc => reloc.sectionIdx = entry.1).map (relocBytes64 obj)).flatten
  { name := ".rela" ++ entry.2.name, type := shtRela, flags := 0x40,
    link := obj.sections.length + (withRelocs obj).length + 2, info := entry.1 + 1, align := 8,
    entsize := relaEntrySize64, body := body, size := body.length }

/-- The symbols of an object in the order of its symbol table. -/
@[expose] public def orderedSymbols (obj : Object) : List Symbol :=
  (symbolOrder obj).map fun index => obj.symbols.getD index default

/-- The string table of an object's symbol names. -/
@[expose] public def symbolNames (obj : Object) : StringTable :=
  StringTable.build ((orderedSymbols obj).map Symbol.name)

/-- The ELF64 symbol table of an object's file. -/
@[expose] public def symbolTable64 (obj : Object) : List UInt8 :=
  zeros symEntrySize64 ++
    ((List.range (orderedSymbols obj).length).zip (orderedSymbols obj) |>.map fun entry =>
        symbolBytes64 obj ((symbolNames obj).offset entry.1) entry.2).flatten

/-- The section names' table of an ELF64 object's file. -/
@[expose] public def sectionNames64 (obj : Object) : StringTable :=
  StringTable.build
    ((obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry64 obj)).map
        SectionEntry.name ++
      [".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"])

/-- The sections of an ELF64 object's file that follow its relocation sections. -/
@[expose] public def tailSections64 (obj : Object) : List SectionEntry :=
  [{ name := ".note.GNU-stack", type := shtProgbits, flags := 0, align := 1, body := [],
     size := 0 },
    { name := ".symtab", type := shtSymtab, flags := 0,
      link := obj.sections.length + (withRelocs obj).length + 3, info := 1 + localCount obj,
      align := 8, entsize := symEntrySize64, body := symbolTable64 obj,
      size := (symbolTable64 obj).length },
    { name := ".strtab", type := shtStrtab, flags := 0, align := 1, body := (symbolNames obj).bytes,
      size := (symbolNames obj).bytes.length },
    { name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
      body := (sectionNames64 obj).bytes, size := (sectionNames64 obj).bytes.length }]

/-- The ELF64 sections of an object after the null section: its own sections, one `.rela` section
for each of them with relocations, `.note.GNU-stack`, `.symtab`, `.strtab` and `.shstrtab`. -/
@[expose] public def fileSections64 (obj : Object) : List SectionEntry :=
  obj.sections.map objectSection ++ ((withRelocs obj).map (relaEntry64 obj) ++ tailSections64 obj)

/-- A section placed in the file: the section and the offset of its contents. This is data. -/
public structure PlacedSection where
  /-- the section -/
  entry : SectionEntry
  /-- the file offset of its contents -/
  offset : Nat

/-- Place sections one after another from `pos`, each at its alignment. -/
@[expose] public def placeSections (pos : Nat) : List SectionEntry → List PlacedSection
  | [] => []
  | entry :: rest =>
    let offset : Nat := alignUp pos entry.align
    { entry := entry, offset := offset } :: placeSections (offset + entry.body.length) rest

/-- The end of the last placed section's contents, or `pos` when there is none. -/
@[expose] public def placedEnd (pos : Nat) : List PlacedSection → Nat
  | [] => pos
  | placed :: rest => placedEnd (placed.offset + placed.entry.body.length) rest

/-- The contents of placed sections from `pos`, with the padding before each. -/
@[expose] public def placedBodies (pos : Nat) : List PlacedSection → List UInt8
  | [] => []
  | placed :: rest =>
    zeros (placed.offset - pos) ++ placed.entry.body ++
      placedBodies (placed.offset + placed.entry.body.length) rest

/-- The 64 bytes of an ELF64 section header, given the offset of the section's name. -/
@[expose] public def sectionHeaderBytes64 (nameOffset : Nat) (placed : PlacedSection) :
    List UInt8 :=
  let entry : SectionEntry := placed.entry
  le 4 nameOffset ++ le 4 entry.type ++ le 8 entry.flags ++ le 8 0 ++ le 8 placed.offset ++
    le 8 entry.size ++
    le 4 entry.link ++
    le 4 entry.info ++
    le 8 (max entry.align 1) ++
    le 8 entry.entsize

/-- The sections of an ELF64 object's file as the writer places them after the file header. -/
@[expose] public def placedFile64 (obj : Object) : List PlacedSection :=
  placeSections fileHeaderSize64 (fileSections64 obj)

/-- The file offset of an ELF64 object's section header table, after the sections' contents. -/
@[expose] public def headersOffset64 (obj : Object) : Nat :=
  alignUp (placedEnd fileHeaderSize64 (placedFile64 obj)) 8

/-- The section header table of an ELF64 object's file, the null header first. -/
@[expose] public def headerTable64 (obj : Object) : List UInt8 :=
  zeros sectionHeaderSize64 ++
    ((List.range (placedFile64 obj).length).zip (placedFile64 obj) |>.map fun entry =>
        sectionHeaderBytes64 ((sectionNames64 obj).offset entry.1) entry.2).flatten

/-- The file header the ELF64 writer gives an object. -/
@[expose] public def relocatableHeader64 (obj : Object) : FileHeader :=
  { fileType := 1, machine := obj.machine, entry := 0, phoff := 0, phnum := 0,
    shoff := headersOffset64 obj, shnum := (placedFile64 obj).length + 1,
    shstrndx := (placedFile64 obj).length }

/-- The bytes of the ELF64 relocatable object of an object: its file header, its sections'
contents and its section headers. -/
@[expose] public def relocatableBytes64 (obj : Object) : List UInt8 :=
  (relocatableHeader64 obj).bytes64 ++
    (placedBodies fileHeaderSize64 (placedFile64 obj) ++
      zeros (headersOffset64 obj - placedEnd fileHeaderSize64 (placedFile64 obj)) ++
      headerTable64 obj)

/-- The `.rela` section the ELF32 writer gives a section of an object with relocations. -/
@[expose] public def relaEntry32 (obj : Object) (entry : Nat × Section) : SectionEntry :=
  let body : List UInt8 :=
    ((obj.relocs.filter fun reloc => reloc.sectionIdx = entry.1).map (relocBytes32 obj)).flatten
  { name := ".rela" ++ entry.2.name, type := shtRela, flags := 0x40,
    link := obj.sections.length + (withRelocs obj).length + 2, info := entry.1 + 1, align := 4,
    entsize := relaEntrySize32, body := body, size := body.length }

/-- The ELF32 symbol table of an object's file. -/
@[expose] public def symbolTable32 (obj : Object) : List UInt8 :=
  zeros symEntrySize32 ++
    ((List.range (orderedSymbols obj).length).zip (orderedSymbols obj) |>.map fun entry =>
        symbolBytes32 obj ((symbolNames obj).offset entry.1) entry.2).flatten

/-- The section names' table of an ELF32 object's file. -/
@[expose] public def sectionNames32 (obj : Object) : StringTable :=
  StringTable.build
    ((obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry32 obj)).map
        SectionEntry.name ++
      [".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"])

/-- The sections of an ELF32 object's file that follow its relocation sections. -/
@[expose] public def tailSections32 (obj : Object) : List SectionEntry :=
  [{ name := ".note.GNU-stack", type := shtProgbits, flags := 0, align := 1, body := [],
     size := 0 },
    { name := ".symtab", type := shtSymtab, flags := 0,
      link := obj.sections.length + (withRelocs obj).length + 3, info := 1 + localCount obj,
      align := 4, entsize := symEntrySize32, body := symbolTable32 obj,
      size := (symbolTable32 obj).length },
    { name := ".strtab", type := shtStrtab, flags := 0, align := 1, body := (symbolNames obj).bytes,
      size := (symbolNames obj).bytes.length },
    { name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
      body := (sectionNames32 obj).bytes, size := (sectionNames32 obj).bytes.length }]

/-- The ELF32 sections of an object after the null section. -/
@[expose] public def fileSections32 (obj : Object) : List SectionEntry :=
  obj.sections.map objectSection ++ ((withRelocs obj).map (relaEntry32 obj) ++ tailSections32 obj)

/-- The 40 bytes of an ELF32 section header, given the offset of the section's name. -/
@[expose] public def sectionHeaderBytes32 (nameOffset : Nat) (placed : PlacedSection) :
    List UInt8 :=
  let entry : SectionEntry := placed.entry
  le 4 nameOffset ++ le 4 entry.type ++ le 4 entry.flags ++ le 4 0 ++ le 4 placed.offset ++
    le 4 entry.size ++
    le 4 entry.link ++
    le 4 entry.info ++
    le 4 (max entry.align 1) ++
    le 4 entry.entsize

/-- The sections of an ELF32 object's file as the writer places them after the file header. -/
@[expose] public def placedFile32 (obj : Object) : List PlacedSection :=
  placeSections fileHeaderSize32 (fileSections32 obj)

/-- The file offset of an ELF32 object's section header table, after the sections' contents. -/
@[expose] public def headersOffset32 (obj : Object) : Nat :=
  alignUp (placedEnd fileHeaderSize32 (placedFile32 obj)) 4

/-- The section header table of an ELF32 object's file, the null header first. -/
@[expose] public def headerTable32 (obj : Object) : List UInt8 :=
  zeros sectionHeaderSize32 ++
    ((List.range (placedFile32 obj).length).zip (placedFile32 obj) |>.map fun entry =>
        sectionHeaderBytes32 ((sectionNames32 obj).offset entry.1) entry.2).flatten

/-- The file header the ELF32 writer gives an object. -/
@[expose] public def relocatableHeader32 (obj : Object) : FileHeader :=
  { fileType := 1, machine := obj.machine, entry := 0, phoff := 0, phnum := 0,
    shoff := headersOffset32 obj, shnum := (placedFile32 obj).length + 1,
    shstrndx := (placedFile32 obj).length }

/-- The bytes of the ELF32 relocatable object of an object. -/
@[expose] public def relocatableBytes32 (obj : Object) : List UInt8 :=
  (relocatableHeader32 obj).bytes32 ++
    (placedBodies fileHeaderSize32 (placedFile32 obj) ++
      zeros (headersOffset32 obj - placedEnd fileHeaderSize32 (placedFile32 obj)) ++
      headerTable32 obj)

/-- The bytes of the ELF relocatable object of an object: its file header, its sections' contents
and its section headers. This is the model that `writeRelocatable` is proved equal to. -/
@[expose] public def relocatableBytes (obj : Object) : List UInt8 :=
  match obj.machine.width with
  | .w32 => relocatableBytes32 obj
  | .w64 => relocatableBytes64 obj

/-- The bytes of the ELF relocatable object of an object. -/
@[expose] public def writeRelocatable (obj : Object) : ByteArray :=
  ⟨(relocatableBytes obj).toArray⟩

/-! ## Executables -/

/-- The program header type of a loadable segment, `PT_LOAD`. -/
@[expose] public def ptLoad : Nat :=
  1

/-- The program header type that gives the stack's permissions, `PT_GNU_STACK`. -/
@[expose] public def ptGnuStack : Nat :=
  0x6474e551

/-- The 56 bytes of the ELF64 program header of a placed segment. -/
@[expose] public def loadHeaderBytes64 (placed : PlacedSegment) : List UInt8 :=
  let segment : Segment := placed.segment
  le 4 ptLoad ++ le 4 (segmentFlags segment.kind) ++ le 8 placed.offset ++ le 8 segment.vaddr ++
    le 8 segment.vaddr ++
    le 8 segment.bytes.length ++
    le 8 segment.memSize ++
    le 8 pageSize

/-- The ELF64 program header that makes the stack readable and writable but not executable. -/
@[expose] public def stackHeaderBytes64 : List UInt8 :=
  le 4 ptGnuStack ++ le 4 6 ++ zeros 40 ++ le 8 16

/-- The bytes of the ELF64 executable of an image. -/
@[expose] public def executableBytes64 (image : Image) : List UInt8 :=
  let phnum : Nat := image.segments.length + 1
  let headersEnd : Nat := fileHeaderSize64 + phnum * programHeaderSize64
  let placed : List PlacedSegment := placeSegments pageSize headersEnd image.segments
  let header : FileHeader :=
    { fileType := if image.positionIndependent then 3 else 2, machine := image.machine,
      entry := image.entry, phoff := fileHeaderSize64, phnum := phnum, shoff := 0, shnum := 0,
      shstrndx := 0 }
  header.bytes64 ++ (placed.map loadHeaderBytes64).flatten ++ stackHeaderBytes64 ++
    segmentBodies headersEnd placed

/-- The 32 bytes of the ELF32 program header of a placed segment. -/
@[expose] public def loadHeaderBytes32 (placed : PlacedSegment) : List UInt8 :=
  let segment : Segment := placed.segment
  le 4 ptLoad ++ le 4 placed.offset ++ le 4 segment.vaddr ++ le 4 segment.vaddr ++
    le 4 segment.bytes.length ++
    le 4 segment.memSize ++
    le 4 (segmentFlags segment.kind) ++
    le 4 pageSize

/-- The ELF32 program header that makes the stack readable and writable but not executable. -/
@[expose] public def stackHeaderBytes32 : List UInt8 :=
  le 4 ptGnuStack ++ zeros 20 ++ le 4 6 ++ le 4 16

/-- The bytes of the ELF32 executable of an image. -/
@[expose] public def executableBytes32 (image : Image) : List UInt8 :=
  let phnum : Nat := image.segments.length + 1
  let headersEnd : Nat := fileHeaderSize32 + phnum * programHeaderSize32
  let placed : List PlacedSegment := placeSegments pageSize headersEnd image.segments
  let header : FileHeader :=
    { fileType := if image.positionIndependent then 3 else 2, machine := image.machine,
      entry := image.entry, phoff := fileHeaderSize32, phnum := phnum, shoff := 0, shnum := 0,
      shstrndx := 0 }
  header.bytes32 ++ (placed.map loadHeaderBytes32).flatten ++ stackHeaderBytes32 ++
    segmentBodies headersEnd placed

/-- The bytes of the ELF executable of an image, the model of `writeExecutable`. -/
@[expose] public def executableBytes (image : Image) : List UInt8 :=
  match image.machine.width with
  | .w32 => executableBytes32 image
  | .w64 => executableBytes64 image

/-- The bytes of the ELF executable of an image. -/
@[expose] public def writeExecutable (image : Image) : ByteArray :=
  ⟨(executableBytes image).toArray⟩

end Millipede.Elf
