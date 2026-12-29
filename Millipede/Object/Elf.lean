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

/-- The byte size of a word on `w`: `4` on 32-bit and `8` on 64-bit. -/
@[expose]
public def wordBytes : WordWidth → Nat
  | .w32 => 4
  | .w64 => 8

/-- The size of the ELF file header for `w`. -/
@[expose]
public def fileHeaderSize : WordWidth → Nat
  | .w32 => 52
  | .w64 => 64

/-- The size of one ELF section header for `w`. -/
@[expose]
public def sectionHeaderSize : WordWidth → Nat
  | .w32 => 40
  | .w64 => 64

/-- The size of one ELF program header for `w`. -/
@[expose]
public def programHeaderSize : WordWidth → Nat
  | .w32 => 32
  | .w64 => 56

/-- The size of one ELF symbol for `w`. -/
@[expose]
public def symEntrySize : WordWidth → Nat
  | .w32 => 16
  | .w64 => 24

/-- The size of one ELF relocation with addend for `w`. -/
@[expose]
public def relaEntrySize : WordWidth → Nat
  | .w32 => 12
  | .w64 => 24

/-- The word alignment in bytes for `w`. -/
@[expose]
public def wordAlign : WordWidth → Nat
  | .w32 => 4
  | .w64 => 8

/-- The maximum user address for `w`: `2^32 - 1` on 32-bit and `2^47` on 64-bit. -/
@[expose]
public def addrMax : WordWidth → Nat
  | .w32 => 2 ^ 32 - 1
  | .w64 => 2 ^ 47

/-- The shift of the symbol index in an ELF relocation's `r_info` field for `w`. -/
@[expose]
public def relocSymShift : WordWidth → Nat
  | .w32 => 2 ^ 8
  | .w64 => 2 ^ 32

/-- The page size the executable's segments are aligned to. -/
@[expose]
public def pageSize : Nat :=
  4096

/-- Section types: `SHT_PROGBITS`, `SHT_SYMTAB`, `SHT_STRTAB`, `SHT_RELA`, `SHT_NOBITS`. -/
@[expose]
public def shtProgbits : Nat :=
  1

@[inherit_doc shtProgbits, expose]
public def shtSymtab : Nat :=
  2

@[inherit_doc shtProgbits, expose]
public def shtStrtab : Nat :=
  3

@[inherit_doc shtProgbits, expose]
public def shtRela : Nat :=
  4

@[inherit_doc shtProgbits, expose]
public def shtNobits : Nat :=
  8

/-- Relocation types: `R_X86_64_64`, `R_X86_64_PC32` and `R_X86_64_PLT32`. -/
@[expose]
public def rX86_64_64 : Nat :=
  1

@[inherit_doc rX86_64_64, expose]
public def rX86_64_PC32 : Nat :=
  2

@[inherit_doc rX86_64_64, expose]
public def rX86_64_PLT32 : Nat :=
  4

/-- Relocation types: `R_AARCH64_ABS64`, `R_AARCH64_PREL32` and `R_AARCH64_CALL26`. -/
@[expose]
public def rAArch64_ABS64 : Nat :=
  257

@[inherit_doc rAArch64_ABS64, expose]
public def rAArch64_PREL32 : Nat :=
  261

@[inherit_doc rAArch64_ABS64, expose]
public def rAArch64_CALL26 : Nat :=
  283

/-- Relocation types: `R_RISCV_32`, `R_RISCV_64`, `R_RISCV_32_PCREL` and `R_RISCV_JAL`. -/
@[expose]
public def rRiscv_32 : Nat :=
  1

@[inherit_doc rRiscv_32, expose]
public def rRiscv_64 : Nat :=
  2

@[inherit_doc rRiscv_64, expose]
public def rRiscv_32_PCREL : Nat :=
  57

@[inherit_doc rRiscv_64, expose]
public def rRiscv_JAL : Nat :=
  17

/-- Section flags: `SHF_ALLOC`, with `SHF_EXECINSTR` for code and `SHF_WRITE` for data. -/
@[expose]
public def sectionFlags : SectionKind → Nat
  | .text => 6
  | .rodata => 2
  | .data => 3
  | .bss => 3

/-- The segment flags of a section kind: `PF_R` with `PF_X` for code and `PF_W` for data. -/
@[expose]
public def segmentFlags : SectionKind → Nat
  | .text => 5
  | .rodata => 4
  | .data => 6
  | .bss => 6

/-- The ELF identification bytes for `w`: magic, class, little-endian, version 1, System V ABI. -/
@[expose]
public def ident : WordWidth → List UInt8
  | .w32 => [0x7f, 0x45, 0x4c, 0x46, 1, 1, 1, 0] ++ zeros 8
  | .w64 => [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ zeros 8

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

/-- The bytes of an ELF file header for `w`. -/
@[expose]
public def FileHeader.bytes (header : FileHeader) (w : WordWidth) : List UInt8 :=
  let wb := wordBytes w
  ident w ++ le 2 header.fileType ++ le 2 header.machine.number ++ le 4 1 ++ le wb header.entry ++
    le wb header.phoff ++
    le wb header.shoff ++
    le 4 0 ++
    le 2 (fileHeaderSize w) ++
    le 2 (if header.phnum = 0 then 0 else programHeaderSize w) ++
    le 2 header.phnum ++
    le 2 (if header.shnum = 0 then 0 else sectionHeaderSize w) ++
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
@[expose]
public def objectSection (sec : Section) : SectionEntry :=
  if sec.kind = .bss then
    { name := sec.name, type := shtNobits, flags := sectionFlags sec.kind, align := sec.align,
      body := [], size := sec.bytes.length }
  else
    { name := sec.name, type := shtProgbits, flags := sectionFlags sec.kind, align := sec.align,
      body := sec.bytes, size := sec.bytes.length }

/-- Whether a symbol is global in the ELF file, as an import always is. -/
@[expose]
public def elfGlobal (sym : Symbol) : Bool :=
  sym.global || sym.def?.isNone

/-- The indices of an object's symbols in ELF symbol table order, locals first. -/
@[expose]
public def symbolOrder (obj : Object) : List Nat :=
  let indexed : List (Nat × Symbol) := (List.range obj.symbols.length).zip obj.symbols
  (indexed.filter (fun entry => !elfGlobal entry.2)).map Prod.fst ++
    (indexed.filter (fun entry => elfGlobal entry.2)).map Prod.fst

/-- The number of local symbols of an object. -/
@[expose]
public def localCount (obj : Object) : Nat :=
  (obj.symbols.filter fun sym => !elfGlobal sym).length

/-- The ELF symbol index of an object's symbol, after the null symbol. -/
@[expose]
public def elfSymbolIndex (obj : Object) (index : Nat) : Nat :=
  1 + (symbolOrder obj).idxOf index

/-- Whether a section of an object holds code. -/
@[expose]
public def isTextSection (obj : Object) (index : Nat) : Bool :=
  match obj.sections[index]? with
  | some sec => sec.kind = .text
  | none => false

/-- The ELF relocation type of a relocation. On x86-64 a relative relocation to a function is
`R_X86_64_PLT32`, and any other is `R_X86_64_PC32`. A kind the machine lacks is type 0. -/
@[expose]
public def relocType (obj : Object) (reloc : Reloc) : Nat :=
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

/-- The bytes of one ELF relocation with addend for `w`. -/
@[expose]
public def relocBytes (w : WordWidth) (obj : Object) (reloc : Reloc) : List UInt8 :=
  let wb := wordBytes w
  let addend : List UInt8 :=
    match w with
    | .w32 => leInt32 reloc.addend
    | .w64 => leInt64 reloc.addend
  le wb reloc.offset ++
    le wb (elfSymbolIndex obj reloc.symbol * relocSymShift w + relocType obj reloc) ++
    addend

/-- The ELF symbol type and binding of a symbol, packed as `st_info`. -/
@[expose]
public def symbolInfo (obj : Object) (sym : Symbol) : Nat :=
  let binding : Nat := if elfGlobal sym then 1 else 0
  let type : Nat :=
    match sym.def? with
    | none => 0
    | some place => if isTextSection obj place.1 then 2 else 1
  binding * 16 + type

/-- The bytes of one ELF symbol for `w`, given the offset of its name. -/
@[expose]
public def symbolBytes (w : WordWidth) (obj : Object) (nameOffset : Nat) (sym : Symbol) :
    List UInt8 :=
  let place : Nat × Nat := sym.def?.getD (0, 0)
  let shndx : Nat := if sym.def?.isSome then place.1 + 1 else 0
  match w with
  | .w32 =>
    le 4 nameOffset ++ le 4 place.2 ++ le 4 sym.size ++ le 1 (symbolInfo obj sym) ++ le 1 0 ++
      le 2 shndx
  | .w64 =>
    le 4 nameOffset ++ le 1 (symbolInfo obj sym) ++ le 1 0 ++ le 2 shndx ++ le 8 place.2 ++
      le 8 sym.size

/-- The sections of an object that have relocations, with their indices. -/
@[expose]
public def withRelocs (obj : Object) : List (Nat × Section) :=
  ((List.range obj.sections.length).zip obj.sections).filter fun entry =>
    obj.relocs.any fun reloc => reloc.sectionIdx = entry.1

/-- The `.rela` section the writer gives a section of an object with relocations for `w`. Its
link is the symbol table, which follows the relocation sections and `.note.GNU-stack`. -/
@[expose]
public def relaEntry (w : WordWidth) (obj : Object) (entry : Nat × Section) : SectionEntry :=
  let body : List UInt8 :=
    ((obj.relocs.filter fun reloc => reloc.sectionIdx = entry.1).map (relocBytes w obj)).flatten
  { name := ".rela" ++ entry.2.name, type := shtRela, flags := 0x40,
    link := obj.sections.length + (withRelocs obj).length + 2, info := entry.1 + 1,
    align := wordAlign w, entsize := relaEntrySize w, body := body, size := body.length }

/-- The symbols of an object in the order of its symbol table. -/
@[expose]
public def orderedSymbols (obj : Object) : List Symbol :=
  (symbolOrder obj).map fun index => obj.symbols.getD index default

/-- The string table of an object's symbol names. -/
@[expose]
public def symbolNames (obj : Object) : StringTable :=
  StringTable.build ((orderedSymbols obj).map Symbol.name)

/-- The ELF symbol table of an object's file for `w`. -/
@[expose]
public def symbolTable (w : WordWidth) (obj : Object) : List UInt8 :=
  zeros (symEntrySize w) ++
    ((List.range (orderedSymbols obj).length).zip (orderedSymbols obj) |>.map fun entry =>
        symbolBytes w obj ((symbolNames obj).offset entry.1) entry.2).flatten

/-- The section names' table of an object's file for `w`. -/
@[expose]
public def sectionNames (w : WordWidth) (obj : Object) : StringTable :=
  StringTable.build
    ((obj.sections.map objectSection ++ (withRelocs obj).map (relaEntry w obj)).map
        SectionEntry.name ++
      [".note.GNU-stack", ".symtab", ".strtab", ".shstrtab"])

/-- The sections of an object's file that follow its relocation sections for `w`. -/
@[expose]
public def tailSections (w : WordWidth) (obj : Object) : List SectionEntry :=
  [{ name := ".note.GNU-stack", type := shtProgbits, flags := 0, align := 1, body := [],
     size := 0 },
    { name := ".symtab", type := shtSymtab, flags := 0,
      link := obj.sections.length + (withRelocs obj).length + 3, info := 1 + localCount obj,
      align := wordAlign w, entsize := symEntrySize w, body := symbolTable w obj,
      size := (symbolTable w obj).length },
    { name := ".strtab", type := shtStrtab, flags := 0, align := 1, body := (symbolNames obj).bytes,
      size := (symbolNames obj).bytes.length },
    { name := ".shstrtab", type := shtStrtab, flags := 0, align := 1,
      body := (sectionNames w obj).bytes, size := (sectionNames w obj).bytes.length }]

/-- The ELF sections of an object after the null section for `w`: its own sections, one `.rela`
section for each of them with relocations, `.note.GNU-stack`, `.symtab`, `.strtab` and
`.shstrtab`. -/
@[expose]
public def fileSections (w : WordWidth) (obj : Object) : List SectionEntry :=
  obj.sections.map objectSection ++ ((withRelocs obj).map (relaEntry w obj) ++ tailSections w obj)

/-- A section placed in the file: the section and the offset of its contents. This is data. -/
public structure PlacedSection where
  /-- the section -/
  entry : SectionEntry
  /-- the file offset of its contents -/
  offset : Nat

/-- Place sections one after another from `pos`, each at its alignment. -/
@[expose]
public def placeSections (pos : Nat) : List SectionEntry → List PlacedSection
  | [] => []
  | entry :: rest =>
    let offset : Nat := alignUp pos entry.align
    { entry := entry, offset := offset } :: placeSections (offset + entry.body.length) rest

/-- The end of the last placed section's contents, or `pos` when there is none. -/
@[expose]
public def placedEnd (pos : Nat) : List PlacedSection → Nat
  | [] => pos
  | placed :: rest => placedEnd (placed.offset + placed.entry.body.length) rest

/-- The contents of placed sections from `pos`, with the padding before each. -/
@[expose]
public def placedBodies (pos : Nat) : List PlacedSection → List UInt8
  | [] => []
  | placed :: rest =>
    zeros (placed.offset - pos) ++ placed.entry.body ++
      placedBodies (placed.offset + placed.entry.body.length) rest

/-- The bytes of an ELF section header for `w`, given the offset of the section's name. -/
@[expose]
public def sectionHeaderBytes (w : WordWidth) (nameOffset : Nat) (placed : PlacedSection) :
    List UInt8 :=
  let entry : SectionEntry := placed.entry
  let wb := wordBytes w
  le 4 nameOffset ++ le 4 entry.type ++ le wb entry.flags ++ le wb 0 ++ le wb placed.offset ++
    le wb entry.size ++
    le 4 entry.link ++
    le 4 entry.info ++
    le wb (max entry.align 1) ++
    le wb entry.entsize

/-- The sections of an object's file as the writer places them after the file header for `w`. -/
@[expose]
public def placedFile (w : WordWidth) (obj : Object) : List PlacedSection :=
  placeSections (fileHeaderSize w) (fileSections w obj)

/-- The file offset of an object's section header table for `w`, after the sections' contents. -/
@[expose]
public def headersOffset (w : WordWidth) (obj : Object) : Nat :=
  alignUp (placedEnd (fileHeaderSize w) (placedFile w obj)) (wordAlign w)

/-- The section header table of an object's file for `w`, the null header first. -/
@[expose]
public def headerTable (w : WordWidth) (obj : Object) : List UInt8 :=
  zeros (sectionHeaderSize w) ++
    ((List.range (placedFile w obj).length).zip (placedFile w obj) |>.map fun entry =>
        sectionHeaderBytes w ((sectionNames w obj).offset entry.1) entry.2).flatten

/-- The file header the writer gives an object for `w`. -/
@[expose]
public def relocatableHeader (w : WordWidth) (obj : Object) : FileHeader :=
  { fileType := 1, machine := obj.machine, entry := 0, phoff := 0, phnum := 0,
    shoff := headersOffset w obj, shnum := (placedFile w obj).length + 1,
    shstrndx := (placedFile w obj).length }

/-- The bytes of the ELF relocatable object of an object: its file header, its sections' contents
and its section headers. This is the model that `writeRelocatable` is proved equal to. -/
@[expose]
public def relocatableBytes (obj : Object) : List UInt8 :=
  let w := obj.machine.width
  (relocatableHeader w obj).bytes w ++
    (placedBodies (fileHeaderSize w) (placedFile w obj) ++
      zeros (headersOffset w obj - placedEnd (fileHeaderSize w) (placedFile w obj)) ++
      headerTable w obj)

/-- The bytes of the ELF relocatable object of an object. -/
@[expose]
public def writeRelocatable (obj : Object) : ByteArray :=
  ⟨(relocatableBytes obj).toArray⟩

/-! ## Executables -/

/-- The program header type of a loadable segment, `PT_LOAD`. -/
@[expose]
public def ptLoad : Nat :=
  1

/-- The program header type that gives the stack's permissions, `PT_GNU_STACK`. -/
@[expose]
public def ptGnuStack : Nat :=
  0x6474e551

/-- The bytes of the ELF program header of a placed segment for `w`. -/
@[expose]
public def loadHeaderBytes (w : WordWidth) (placed : PlacedSegment) : List UInt8 :=
  let segment : Segment := placed.segment
  match w with
  | .w32 =>
    le 4 ptLoad ++ le 4 placed.offset ++ le 4 segment.vaddr ++ le 4 segment.vaddr ++
      le 4 segment.bytes.length ++
      le 4 segment.memSize ++
      le 4 (segmentFlags segment.kind) ++
      le 4 pageSize
  | .w64 =>
    le 4 ptLoad ++ le 4 (segmentFlags segment.kind) ++ le 8 placed.offset ++ le 8 segment.vaddr ++
      le 8 segment.vaddr ++
      le 8 segment.bytes.length ++
      le 8 segment.memSize ++
      le 8 pageSize

/-- The ELF program header for `w` that makes the stack readable and writable but not
executable. -/
@[expose]
public def stackHeaderBytes (w : WordWidth) : List UInt8 :=
  match w with
  | .w32 => le 4 ptGnuStack ++ zeros 20 ++ le 4 6 ++ le 4 16
  | .w64 => le 4 ptGnuStack ++ le 4 6 ++ zeros 40 ++ le 8 16

/-- The file offset of the first segment's bytes in an ELF executable for `w`, after the file
header and the program headers. -/
@[expose]
public def segmentsStart (w : WordWidth) (image : Image) : Nat :=
  fileHeaderSize w + (image.segments.length + 1) * programHeaderSize w

/-- The segments of an image as the ELF writer places them in the file for `w`. -/
@[expose]
public def placedSegments (w : WordWidth) (image : Image) : List PlacedSegment :=
  placeSegments pageSize (segmentsStart w image) image.segments

/-- The file header the ELF writer gives an image for `w`. -/
@[expose]
public def executableHeader (w : WordWidth) (image : Image) : FileHeader :=
  { fileType := if image.positionIndependent then 3 else 2, machine := image.machine,
    entry := image.entry, phoff := fileHeaderSize w, phnum := image.segments.length + 1, shoff := 0,
    shnum := 0, shstrndx := 0 }

/-- The bytes of the ELF executable of an image, the model of `writeExecutable`. -/
@[expose]
public def executableBytes (image : Image) : List UInt8 :=
  let w := image.machine.width
  let placed := placedSegments w image
  (executableHeader w image).bytes w ++ (placed.map (loadHeaderBytes w)).flatten ++
    stackHeaderBytes w ++
    segmentBodies (segmentsStart w image) placed

/-- The bytes of the ELF executable of an image. -/
@[expose]
public def writeExecutable (image : Image) : ByteArray :=
  ⟨(executableBytes image).toArray⟩

end Millipede.Elf
