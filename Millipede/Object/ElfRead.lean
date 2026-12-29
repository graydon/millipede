module

public import Millipede.Object.Elf

/-!
# ELF reader

The reader gives the `Obj.Object` of an ELF32 or ELF64 relocatable file for x86-64, AArch64,
RISC-V 64 or RISC-V 32, so that Millipede's linker can take objects from disk. It reads the
sections with the `SHF_ALLOC` flag, the symbol table and their relocations, and ignores every other
section. It refuses a symbol of a kind the linker does not know and a relocation type the writer
does not emit, and drops the symbols of source files and of sections that are not loaded. Reading
what the writer writes gives the object in the writer's form, `normalize`, as
`readRelocatable_relocatableBytes` proves for every well-formed object.
-/

namespace Millipede.Elf

open Millipede.Obj Millipede.Bytes

/-- The offset of `e_phoff` in an ELF file header. -/
@[expose]
public def phoffOffset : WordWidth → Nat
  | .w32 => 28
  | .w64 => 32

/-- The offset of `e_shoff` in an ELF file header. -/
@[expose]
public def shoffOffset : WordWidth → Nat
  | .w32 => 32
  | .w64 => 40

/-- The offset of `e_phentsize` in an ELF file header. -/
@[expose]
public def phentsizeOffset : WordWidth → Nat
  | .w32 => 42
  | .w64 => 54

/-- The offset of `e_phnum` in an ELF file header. -/
@[expose]
public def phnumOffset : WordWidth → Nat
  | .w32 => 44
  | .w64 => 56

/-- The offset of `e_shnum` in an ELF file header. -/
@[expose]
public def shnumOffset : WordWidth → Nat
  | .w32 => 48
  | .w64 => 60

/-- The offset of `e_shstrndx` in an ELF file header. -/
@[expose]
public def shstrndxOffset : WordWidth → Nat
  | .w32 => 50
  | .w64 => 62

/-- A section header as the reader reads it. This is data. -/
public structure SectionHeader where
  /-- the offset of the section's name in the section names' string table -/
  name : Nat
  /-- the section type -/
  type : Nat
  /-- the section flags -/
  flags : Nat
  /-- the file offset of the contents -/
  offset : Nat
  /-- the size of the section -/
  size : Nat
  /-- the index of a related section -/
  link : Nat
  /-- extra information whose meaning depends on the type -/
  info : Nat
  /-- the alignment -/
  align : Nat
  deriving DecidableEq, Repr

public instance : Inhabited SectionHeader :=
  ⟨{ name := 0, type := 0, flags := 0, offset := 0, size := 0, link := 0, info := 0, align := 0 }⟩

/-- The section header at `offset` of an ELF file for `w`. -/
@[expose]
public def readSectionHeader (w : WordWidth) (file : List UInt8) (offset : Nat) : SectionHeader :=
  let wb := wordBytes w
  { name := readLe file offset 4, type := readLe file (offset + 4) 4,
    flags := readLe file (offset + 8) wb, offset := readLe file (offset + 8 + 2 * wb) wb,
    size := readLe file (offset + 8 + 3 * wb) wb, link := readLe file (offset + 8 + 4 * wb) 4,
    info := readLe file (offset + 12 + 4 * wb) 4, align := readLe file (offset + 16 + 4 * wb) wb }

/-- The bytes of a section header's contents. -/
@[expose]
public def contents (file : List UInt8) (header : SectionHeader) : List UInt8 :=
  (file.drop header.offset).take header.size

/-- Whether a section is one the linker loads. -/
@[expose]
public def isLoaded (header : SectionHeader) : Bool :=
  header.flags / 2 % 2 = 1 && (header.type = shtProgbits || header.type = shtNobits)

/-- The kind of a loaded section, from its type and flags. -/
@[expose]
public def sectionKind (header : SectionHeader) : SectionKind :=
  if header.type = shtNobits then .bss
  else if header.flags / 4 % 2 = 1 then .text else if header.flags % 2 = 1 then .data else .rodata

/-- The object's index of the section with ELF index `elfIndex`, among the loaded sections. -/
@[expose]
public def objectIndex (loaded : List Nat) (elfIndex : Nat) : Except String Nat :=
  if loaded.contains elfIndex then pure (loaded.idxOf elfIndex)
  else throw s!"section {elfIndex} is referred to but is not a loaded section"

/-- The raw fields `(nameOff, value, size, info, shndx)` of the ELF symbol at `offset` for `w`. -/
@[expose]
public def readRawSymbol (w : WordWidth) (file : List UInt8) (offset : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  match w with
  | .w32 =>
    (readLe file offset 4, readLe file (offset + 4) 4, readLe file (offset + 8) 4,
      readLe file (offset + 12) 1, readLe file (offset + 14) 2)
  | .w64 =>
    (readLe file offset 4, readLe file (offset + 8) 8, readLe file (offset + 16) 8,
      readLe file (offset + 4) 1, readLe file (offset + 6) 2)

/-- The ELF symbol for `w` at `offset`, or nothing for a source file's name or a section symbol of
a section that is not loaded. -/
@[expose]
public def readSymbol (w : WordWidth) (file : List UInt8) (names : List UInt8) (loaded : List Nat)
    (offset : Nat) : Except String (Option Symbol) := do
  let (nameOff, value, size, info, shndx) := readRawSymbol w file offset
  let name : String ← readName names nameOff
  if info % 16 = 4 || (info % 16 = 3 && !loaded.contains shndx) then
    return none
  let def? : Option (Nat × Nat) ←
    if shndx = 0 then
      pure none
    else if shndx ≥ 0xff00 then
      throw s!"symbol {name} is absolute or common"
    else
      pure (some ((← objectIndex loaded shndx), value))
  pure (some { name := name, def? := def?, global := info / 16 ≠ 0, size := size })

/-- The kind of the relocation of an ELF type on a machine, among those the writer emits. -/
@[expose]
public def relocKindOf (machine : Machine) (rType : Nat) : Option RelocKind :=
  match machine with
  | .x86_64 =>
    if rType = rX86_64_64 then some .abs64
    else if rType = rX86_64_PC32 || rType = rX86_64_PLT32 then some .pc32 else none
  | .aarch64 =>
    if rType = rAArch64_ABS64 then some .abs64
    else
      if rType = rAArch64_PREL32 then some .pc32
      else if rType = rAArch64_CALL26 then some .call26 else none
  | .riscv64 =>
    if rType = rRiscv_64 then some .abs64
    else
      if rType = rRiscv_32_PCREL then some .pc32 else if rType = rRiscv_JAL then some .jal else none
  | .riscv32 =>
    if rType = rRiscv_32 then some .abs32
    else
      if rType = rRiscv_32_PCREL then some .pc32 else if rType = rRiscv_JAL then some .jal else none

/-- The raw fields `(offset, symIdx, relocType, addend)` of the ELF relocation at `offset` for
`w`. -/
@[expose]
public def readRawReloc (w : WordWidth) (file : List UInt8) (offset : Nat) :
    Nat × Nat × Nat × Int :=
  let wb := wordBytes w
  let rOffset := readLe file offset wb
  let info := readLe file (offset + wb) wb
  let symIdx := info / relocSymShift w
  let rType := info % relocSymShift w
  let rawAddend := readLe file (offset + 2 * wb) wb
  let addend : Int :=
    match w with
    | .w32 => if rawAddend < 2 ^ 31 then rawAddend else (rawAddend : Int) - 2 ^ 32
    | .w64 => if rawAddend < 2 ^ 63 then rawAddend else (rawAddend : Int) - 2 ^ 64
  (rOffset, symIdx, rType, addend)

/-- The ELF relocation for `w` at `offset`, in the object section `sectionIdx` of a file for
`machine`, given the ELF indices of the symbols kept. -/
@[expose]
public def readReloc (w : WordWidth) (machine : Machine) (file : List UInt8) (kept : List Nat)
    (sectionIdx offset : Nat) : Except String Reloc := do
  let (rOffset, symIdx, rType, addend) := readRawReloc w file offset
  let kind : RelocKind ←
    match relocKindOf machine rType with
    | some kind =>
      pure kind
    | none =>
      throw s!"relocation type {rType} is not supported"
  if !kept.contains symIdx then
    throw "a relocation names a symbol that is not kept"
  pure
      { sectionIdx := sectionIdx, offset := rOffset, symbol := kept.idxOf symIdx, kind := kind,
        addend := addend }

/-- Check that `file` starts with the 8-byte ELF identification prefix for `w`. -/
@[expose]
public def checkElfIdent (w : WordWidth) (file : List UInt8) : Except String Unit :=
  if file.take 8 ≠ (ident w).take 8 then
    throw
      (match w with
      | .w32 => "not an ELF32 little-endian file"
      | .w64 => "not an ELF64 little-endian file")
  else pure ()

/-- The object of an ELF relocatable file of width `w`, or a message saying why it is refused. -/
@[expose]
public def readRelocatableOf (w : WordWidth) (file : List UInt8) : Except String Object := do
  checkElfIdent w file
  if readLe file 16 2 ≠ 1 then
    throw "not a relocatable file"
  let some machine := Machine.ofNumber w (readLe file 18 2)
    |
    throw
        (match w with
        | .w32 => "not a RISC-V 32 file"
        | .w64 => "not an x86-64, AArch64 or RISC-V 64 file")
  let shoff : Nat := readLe file (shoffOffset w) (wordBytes w)
  let shnum : Nat := readLe file (shnumOffset w) 2
  let headers : List SectionHeader :=
    (List.range shnum).map fun i => readSectionHeader w file (shoff + i * sectionHeaderSize w)
  let sectionNames : List UInt8 :=
    contents file (headers.getD (readLe file (shstrndxOffset w) 2) default)
  let loaded : List Nat := (List.range shnum).filter fun i => isLoaded (headers.getD i default)
  let sections : List Section ←
    loaded.mapM fun i => do
        let header : SectionHeader := headers.getD i default
        pure
            { name := ← readName sectionNames header.name, kind := sectionKind header,
              align := header.align,
              bytes := if header.type = shtNobits then zeros header.size else contents file header }
  let read : List (Nat × Symbol) ←
    match headers.find? fun header => header.type = shtSymtab with
    | none =>
      pure []
    | some symtab =>
      let names : List UInt8 := contents file (headers.getD symtab.link default)
      ((List.range (symtab.size / symEntrySize w)).drop 1).filterMapM fun i => do
          pure ((← readSymbol w file names loaded (symtab.offset + i * symEntrySize w)).map (i, ·))
  let kept : List Nat := read.map Prod.fst
  let relaSections : List SectionHeader :=
    headers.filter fun header => header.type = shtRela && loaded.contains header.info
  let relocs : List (List Reloc) ←
    relaSections.mapM fun rela => do
        let sectionIdx : Nat ← objectIndex loaded rela.info
        (List.range (rela.size / relaEntrySize w)).mapM fun i =>
            readReloc w machine file kept sectionIdx (rela.offset + i * relaEntrySize w)
  pure { sections := sections, symbols := read.map Prod.snd, relocs := relocs.flatten, machine }

/-- The object of an ELF32 or ELF64 relocatable file, or a message saying why it is refused. -/
@[expose]
public def readRelocatable (file : List UInt8) : Except String Object :=
  if file.take 8 = (ident .w32).take 8 then readRelocatableOf .w32 file
  else readRelocatableOf .w64 file

/-- The object as the writer stores it: local symbols first, imports global, relocations grouped
by section and renumbered with the symbols, and every alignment at least one. -/
@[expose]
public def normalize (obj : Object) : Object :=
  let order : List Nat := symbolOrder obj
  { sections := obj.sections.map fun sec => { sec with align := max sec.align 1 },
    symbols :=
      order.map fun index =>
        let sym : Symbol := obj.symbols.getD index default
        { sym with global := elfGlobal sym },
    relocs :=
      (List.range obj.sections.length).flatMap fun sectionIdx =>
        (obj.relocs.filter fun reloc => reloc.sectionIdx = sectionIdx).map fun reloc =>
          { reloc with symbol := order.idxOf reloc.symbol },
    machine := obj.machine }

/-- The unsigned word bound of a machine: `2^32` on 32-bit targets and `2^64` on 64-bit. -/
@[expose]
public def wordBound (machine : Machine) : Nat :=
  match machine.width with
  | .w32 => 2 ^ 32
  | .w64 => 2 ^ 64

/-- The signed addend bound of a machine: `2^31` on 32-bit targets and `2^63` on 64-bit. -/
@[expose]
public def addendBound (machine : Machine) : Int :=
  match machine.width with
  | .w32 => 2 ^ 31
  | .w64 => 2 ^ 63

/-- An object the writer stores faithfully, so that reading its file gives it back. The file
shorter than `2^32` bytes keeps every offset within its field. This is proof-only evidence. -/
public structure WellFormed (obj : Object) : Prop where
  /-- each symbol's section exists, its numbers fit in a word and its name has no zero byte -/
  symbols :
    ∀ sym ∈ obj.symbols,
      (∀ place,
          sym.def? = some place → place.1 < obj.sections.length ∧ place.2 < wordBound obj.machine) ∧
        sym.size < wordBound obj.machine ∧ 0 ∉ sym.name.toUTF8.toList
  /-- each section's name has no zero byte, its alignment fits in a word, its size in 32 bits,
  and it holds only zeros when it is zero-initialised -/
  sections :
    ∀ sec ∈ obj.sections,
      0 ∉ sec.name.toUTF8.toList ∧
        sec.align < wordBound obj.machine ∧
        sec.bytes.length < 2 ^ 32 ∧ (sec.kind = .bss → ∀ byte ∈ sec.bytes, byte = 0)
  /-- each relocation's section and symbol exist, and its offset and addend fit in a word -/
  relocs :
    ∀ reloc ∈ obj.relocs,
      reloc.sectionIdx < obj.sections.length ∧
        reloc.symbol < obj.symbols.length ∧
        reloc.offset < wordBound obj.machine ∧
        -addendBound obj.machine ≤ reloc.addend ∧ reloc.addend < addendBound obj.machine
  /-- each relocation is of a kind the object's machine has -/
  relocKinds : ∀ reloc ∈ obj.relocs, obj.machine.hasReloc reloc.kind
  /-- the section headers, at most two per section and five more, number fewer than `2^16` -/
  count : 2 * obj.sections.length + 5 < 2 ^ 16
  /-- on 32-bit targets, the symbols fit in the 24-bit ELF32 relocation symbol field -/
  symCount : obj.machine.width = .w32 → obj.symbols.length < 2 ^ 24
  /-- the file is shorter than `2^32` bytes -/
  file : (relocatableBytes obj).length < 2 ^ 32

end Millipede.Elf
