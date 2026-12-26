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

/-- The section header at `offset` of an ELF64 file. -/
@[expose] public def readSectionHeader64 (file : List UInt8) (offset : Nat) : SectionHeader :=
  { name := readLe file offset 4, type := readLe file (offset + 4) 4,
    flags := readLe file (offset + 8) 8, offset := readLe file (offset + 24) 8,
    size := readLe file (offset + 32) 8, link := readLe file (offset + 40) 4,
    info := readLe file (offset + 44) 4, align := readLe file (offset + 48) 8 }

/-- The section header at `offset` of an ELF32 file. -/
@[expose] public def readSectionHeader32 (file : List UInt8) (offset : Nat) : SectionHeader :=
  { name := readLe file offset 4, type := readLe file (offset + 4) 4,
    flags := readLe file (offset + 8) 4, offset := readLe file (offset + 16) 4,
    size := readLe file (offset + 20) 4, link := readLe file (offset + 24) 4,
    info := readLe file (offset + 28) 4, align := readLe file (offset + 32) 4 }

/-- The bytes of a section header's contents. -/
@[expose] public def contents (file : List UInt8) (header : SectionHeader) : List UInt8 :=
  (file.drop header.offset).take header.size

/-- Whether a section is one the linker loads. -/
@[expose] public def isLoaded (header : SectionHeader) : Bool :=
  header.flags / 2 % 2 = 1 && (header.type = shtProgbits || header.type = shtNobits)

/-- The kind of a loaded section, from its type and flags. -/
@[expose] public def sectionKind (header : SectionHeader) : SectionKind :=
  if header.type = shtNobits then .bss
  else if header.flags / 4 % 2 = 1 then .text else if header.flags % 2 = 1 then .data else .rodata

/-- The object's index of the section with ELF index `elfIndex`, among the loaded sections. -/
@[expose] public def objectIndex (loaded : List Nat) (elfIndex : Nat) : Except String Nat :=
  if loaded.contains elfIndex then pure (loaded.idxOf elfIndex)
  else throw s!"section {elfIndex} is referred to but is not a loaded section"

/-- The ELF64 symbol whose 24 bytes start at `offset`, or nothing for a source file's name or a
section symbol of a section that is not loaded. -/
@[expose] public def readSymbol64 (file : List UInt8) (names : List UInt8) (loaded : List Nat)
    (offset : Nat) : Except String (Option Symbol) := do
  let name : String ← readName names (readLe file offset 4)
  let info : Nat := readLe file (offset + 4) 1
  let shndx : Nat := readLe file (offset + 6) 2
  let value : Nat := readLe file (offset + 8) 8
  let size : Nat := readLe file (offset + 16) 8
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

/-- The ELF32 symbol whose 16 bytes start at `offset`, or nothing for a source file's name or a
section symbol of a section that is not loaded. -/
@[expose] public def readSymbol32 (file : List UInt8) (names : List UInt8) (loaded : List Nat)
    (offset : Nat) : Except String (Option Symbol) := do
  let name : String ← readName names (readLe file offset 4)
  let value : Nat := readLe file (offset + 4) 4
  let size : Nat := readLe file (offset + 8) 4
  let info : Nat := readLe file (offset + 12) 1
  let shndx : Nat := readLe file (offset + 14) 2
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
@[expose] public def relocKindOf : Machine → Nat → Option RelocKind
  | .x86_64, 1 => some .abs64
  | .x86_64, 2 => some .pc32
  | .x86_64, 4 => some .pc32
  | .aarch64, 257 => some .abs64
  | .aarch64, 261 => some .pc32
  | .aarch64, 283 => some .call26
  | .riscv64, 2 => some .abs64
  | .riscv64, 57 => some .pc32
  | .riscv64, 17 => some .jal
  | .riscv32, 1 => some .abs32
  | .riscv32, 57 => some .pc32
  | .riscv32, 17 => some .jal
  | _, _ => none

/-- The ELF64 relocation whose 24 bytes start at `offset`, in the object section `sectionIdx` of
a file for `machine`, given the ELF indices of the symbols kept. -/
@[expose] public def readReloc64 (machine : Machine) (file : List UInt8) (kept : List Nat)
    (sectionIdx offset : Nat) : Except String Reloc := do
  let info : Nat := readLe file (offset + 8) 8
  let kind : RelocKind ←
    match relocKindOf machine (info % 2 ^ 32) with
    | some kind =>
      pure kind
    | none =>
      throw s!"relocation type {info % 2 ^ 32} is not supported"
  if !kept.contains (info / 2 ^ 32) then
    throw "a relocation names a symbol that is not kept"
  let addend : Nat := readLe file (offset + 16) 8
  pure
      { sectionIdx := sectionIdx, offset := readLe file offset 8,
        symbol := kept.idxOf (info / 2 ^ 32), kind := kind,
        addend := if addend < 2 ^ 63 then addend else (addend : Int) - 2 ^ 64 }

/-- The ELF32 relocation whose 12 bytes start at `offset`, in the object section `sectionIdx` of
a file for `machine`, given the ELF indices of the symbols kept. -/
@[expose] public def readReloc32 (machine : Machine) (file : List UInt8) (kept : List Nat)
    (sectionIdx offset : Nat) : Except String Reloc := do
  let info : Nat := readLe file (offset + 4) 4
  let kind : RelocKind ←
    match relocKindOf machine (info % 2 ^ 8) with
    | some kind => pure kind
    | none => throw s!"relocation type {info % 2 ^ 8} is not supported"
  if !kept.contains (info / 2 ^ 8) then
    throw "a relocation names a symbol that is not kept"
  let addend : Nat := readLe file (offset + 8) 4
  pure
      { sectionIdx := sectionIdx, offset := readLe file offset 4,
        symbol := kept.idxOf (info / 2 ^ 8), kind := kind,
        addend := if addend < 2 ^ 31 then addend else (addend : Int) - 2 ^ 32 }

/-- The object of an ELF64 relocatable file, or a message saying why it is refused. -/
@[expose] public def readRelocatable64 (file : List UInt8) : Except String Object := do
  if file.take 8 ≠ ident64.take 8 then
    throw "not an ELF64 little-endian file"
  if readLe file 16 2 ≠ 1 then
    throw "not a relocatable file"
  let some machine := Machine.ofNumber .w64 (readLe file 18 2)
    | throw "not an x86-64, AArch64 or RISC-V 64 file"
  let shoff : Nat := readLe file 40 8
  let shnum : Nat := readLe file 60 2
  let headers : List SectionHeader :=
    (List.range shnum).map fun i => readSectionHeader64 file (shoff + i * sectionHeaderSize64)
  let sectionNames : List UInt8 := contents file (headers.getD (readLe file 62 2) default)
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
      ((List.range (symtab.size / symEntrySize64)).drop 1).filterMapM fun i => do
          pure ((← readSymbol64 file names loaded (symtab.offset + i * symEntrySize64)).map (i, ·))
  let kept : List Nat := read.map Prod.fst
  let relaSections : List SectionHeader :=
    headers.filter fun header => header.type = shtRela && loaded.contains header.info
  let relocs : List (List Reloc) ←
    relaSections.mapM fun rela => do
        let sectionIdx : Nat ← objectIndex loaded rela.info
        (List.range (rela.size / relaEntrySize64)).mapM fun i =>
            readReloc64 machine file kept sectionIdx (rela.offset + i * relaEntrySize64)
  pure { sections := sections, symbols := read.map Prod.snd, relocs := relocs.flatten, machine }

/-- The object of an ELF32 relocatable file, or a message saying why it is refused. -/
@[expose] public def readRelocatable32 (file : List UInt8) : Except String Object := do
  if file.take 8 ≠ ident32.take 8 then
    throw "not an ELF32 little-endian file"
  if readLe file 16 2 ≠ 1 then
    throw "not a relocatable file"
  let some machine := Machine.ofNumber .w32 (readLe file 18 2)
    | throw "not a RISC-V 32 file"
  let shoff : Nat := readLe file 32 4
  let shnum : Nat := readLe file 48 2
  let headers : List SectionHeader :=
    (List.range shnum).map fun i => readSectionHeader32 file (shoff + i * sectionHeaderSize32)
  let sectionNames : List UInt8 := contents file (headers.getD (readLe file 50 2) default)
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
    | none => pure []
    | some symtab =>
      let names : List UInt8 := contents file (headers.getD symtab.link default)
      ((List.range (symtab.size / symEntrySize32)).drop 1).filterMapM fun i => do
          pure ((← readSymbol32 file names loaded (symtab.offset + i * symEntrySize32)).map (i, ·))
  let kept : List Nat := read.map Prod.fst
  let relaSections : List SectionHeader :=
    headers.filter fun header => header.type = shtRela && loaded.contains header.info
  let relocs : List (List Reloc) ←
    relaSections.mapM fun rela => do
        let sectionIdx : Nat ← objectIndex loaded rela.info
        (List.range (rela.size / relaEntrySize32)).mapM fun i =>
            readReloc32 machine file kept sectionIdx (rela.offset + i * relaEntrySize32)
  pure { sections := sections, symbols := read.map Prod.snd, relocs := relocs.flatten, machine }

/-- The object of an ELF32 or ELF64 relocatable file, or a message saying why it is refused. -/
@[expose] public def readRelocatable (file : List UInt8) : Except String Object :=
  if file.take 8 = ident32.take 8 then readRelocatable32 file else readRelocatable64 file

/-- The object as the writer stores it: local symbols first, imports global, relocations grouped
by section and renumbered with the symbols, and every alignment at least one. -/
@[expose] public def normalize (obj : Object) : Object :=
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
@[expose] public def wordBound (machine : Machine) : Nat :=
  match machine.width with
  | .w32 => 2 ^ 32
  | .w64 => 2 ^ 64

/-- The signed addend bound of a machine: `2^31` on 32-bit targets and `2^63` on 64-bit. -/
@[expose] public def addendBound (machine : Machine) : Int :=
  match machine.width with
  | .w32 => 2 ^ 31
  | .w64 => 2 ^ 63

/-- An object the writer stores faithfully, so that reading its file gives it back. The file
shorter than `2^32` bytes keeps every offset within its field. This is proof-only evidence. -/
public structure WellFormed (obj : Object) : Prop where
  /-- each symbol's section exists, its numbers fit in a word and its name has no zero byte -/
  symbols :
    ∀ sym ∈ obj.symbols,
      (∀ place, sym.def? = some place →
          place.1 < obj.sections.length ∧ place.2 < wordBound obj.machine) ∧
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
