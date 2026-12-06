module

public import Millipede.Object.Loader

/-!
# ELF reader

The reader gives the `Obj.Object` of an ELF64 relocatable file for x86-64, AArch64 or RISC-V 64, so that
Millipede's linker
can take objects from disk. It reads the sections that are loaded, which are those with the
`SHF_ALLOC` flag and contents or zero-initialised space, the symbol table and the relocations of
the loaded sections, and it ignores every other section. A symbol of a kind the linker does not
know, such as a common or absolute symbol, and a relocation of a type other than those the
writer emits for the file's machine are refused. The symbols of source files and of sections that are not loaded are
dropped.

The writer puts the local symbols first, makes every import global and groups the relocations by
section, so reading what it writes gives the object in that form, `normalize`.
`Millipede.Object.ReadProofs` proves so for every well-formed object, as
`readRelocatable_relocatableBytes`.
-/

@[expose] public section

namespace Millipede.Reader

open Millipede.Obj Millipede.Elf Millipede.Loader

/-- A section header as the reader reads it. This is data. -/
structure SectionHeader where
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
  deriving DecidableEq, Repr, Inhabited

/-- The section header at `offset` of a file. -/
def readSectionHeader (file : List UInt8) (offset : Nat) : SectionHeader :=
  { name := readLe file offset 4, type := readLe file (offset + 4) 4,
    flags := readLe file (offset + 8) 8, offset := readLe file (offset + 24) 8,
    size := readLe file (offset + 32) 8, link := readLe file (offset + 40) 4,
    info := readLe file (offset + 44) 4, align := readLe file (offset + 48) 8 }

/-- The bytes of a section header's contents. -/
def contents (file : List UInt8) (header : SectionHeader) : List UInt8 :=
  (file.drop header.offset).take header.size

/-- The name that starts at `offset` of a string table. -/
def readName (table : List UInt8) (offset : Nat) : Except String String :=
  let bytes : List UInt8 := (table.drop offset).takeWhile (· ≠ 0)
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some name => pure name
  | none => throw "a name is not valid UTF-8"

/-- Whether a section is one the linker loads. -/
def isLoaded (header : SectionHeader) : Bool :=
  header.flags / 2 % 2 = 1 && (header.type = shtProgbits || header.type = shtNobits)

/-- The kind of a loaded section, from its type and flags. -/
def sectionKind (header : SectionHeader) : SectionKind :=
  if header.type = shtNobits then .bss
  else if header.flags / 4 % 2 = 1 then .text
  else if header.flags % 2 = 1 then .data
  else .rodata

/-- The index in the object of the section with ELF index `elfIndex`, given the ELF indices of
the loaded sections. -/
def objectIndex (loaded : List Nat) (elfIndex : Nat) : Except String Nat :=
  if loaded.contains elfIndex then pure (loaded.idxOf elfIndex)
  else throw s!"section {elfIndex} is referred to but is not a loaded section"

/-- The symbol whose 24 bytes start at `offset`, given the string table of its names, or
nothing for a symbol the linker has no use for: a source file's name, or a section symbol of a
section that is not loaded. -/
def readSymbol (file : List UInt8) (names : List UInt8) (loaded : List Nat) (offset : Nat) :
    Except String (Option Symbol) := do
  let name : String ← readName names (readLe file offset 4)
  let info : Nat := readLe file (offset + 4) 1
  let shndx : Nat := readLe file (offset + 6) 2
  let value : Nat := readLe file (offset + 8) 8
  let size : Nat := readLe file (offset + 16) 8
  if info % 16 = 4 || (info % 16 = 3 && !loaded.contains shndx) then return none
  let def? : Option (Nat × Nat) ←
    if shndx = 0 then pure none
    else if shndx ≥ 0xff00 then throw s!"symbol {name} is absolute or common"
    else pure (some ((← objectIndex loaded shndx), value))
  pure (some { name := name, def? := def?, global := info / 16 ≠ 0, size := size })

/-- The kind of the relocation of an ELF type on a machine, among those the writer emits. -/
def relocKindOf : Machine → Nat → Option RelocKind
  | .x86_64, 1 => some .abs64
  | .x86_64, 2 => some .pc32
  | .x86_64, 4 => some .pc32
  | .aarch64, 257 => some .abs64
  | .aarch64, 261 => some .pc32
  | .aarch64, 283 => some .call26
  | .riscv64, 2 => some .abs64
  | .riscv64, 57 => some .pc32
  | .riscv64, 17 => some .jal
  | _, _ => none

/-- The relocation whose 24 bytes start at `offset`, in the object section `sectionIdx` of a file
for `machine`, given the ELF indices of the symbols kept. -/
def readReloc (machine : Machine) (file : List UInt8) (kept : List Nat) (sectionIdx offset : Nat) :
    Except String Reloc := do
  let info : Nat := readLe file (offset + 8) 8
  let kind : RelocKind ←
    match relocKindOf machine (info % 2 ^ 32) with
    | some kind => pure kind
    | none => throw s!"relocation type {info % 2 ^ 32} is not supported"
  if !kept.contains (info / 2 ^ 32) then throw "a relocation names a symbol that is not kept"
  let addend : Nat := readLe file (offset + 16) 8
  pure { sectionIdx := sectionIdx, offset := readLe file offset 8,
         symbol := kept.idxOf (info / 2 ^ 32),
         kind := kind,
         addend := if addend < 2 ^ 63 then addend else (addend : Int) - 2 ^ 64 }

/-- The object of an ELF64 relocatable file for x86-64, AArch64 or RISC-V 64, or a message saying why it is
refused. -/
def readRelocatable (file : List UInt8) : Except String Object := do
  if file.take 8 ≠ ident.take 8 then throw "not an ELF64 little-endian file"
  if readLe file 16 2 ≠ 1 then throw "not a relocatable file"
  let some machine := Machine.ofNumber (readLe file 18 2)
    | throw "not an x86-64 or AArch64 file"
  let shoff : Nat := readLe file 40 8
  let shnum : Nat := readLe file 60 2
  let headers : List SectionHeader :=
    (List.range shnum).map fun i => readSectionHeader file (shoff + i * sectionHeaderSize)
  let sectionNames : List UInt8 :=
    contents file (headers.getD (readLe file 62 2) default)
  let loaded : List Nat := (List.range shnum).filter fun i => isLoaded (headers.getD i default)
  let sections : List Section ← loaded.mapM fun i => do
    let header : SectionHeader := headers.getD i default
    pure { name := ← readName sectionNames header.name, kind := sectionKind header,
           align := header.align,
           bytes := if header.type = shtNobits then zeros header.size else contents file header }
  let read : List (Nat × Symbol) ←
    match headers.find? fun header => header.type = shtSymtab with
    | none => pure []
    | some symtab =>
      let names : List UInt8 := contents file (headers.getD symtab.link default)
      ((List.range (symtab.size / entrySize)).drop 1).filterMapM fun i => do
        pure ((← readSymbol file names loaded (symtab.offset + i * entrySize)).map (i, ·))
  let kept : List Nat := read.map Prod.fst
  let relaSections : List SectionHeader :=
    headers.filter fun header => header.type = shtRela && loaded.contains header.info
  let relocs : List (List Reloc) ← relaSections.mapM fun rela => do
    let sectionIdx : Nat ← objectIndex loaded rela.info
    (List.range (rela.size / entrySize)).mapM fun i =>
      readReloc machine file kept sectionIdx (rela.offset + i * entrySize)
  pure { sections := sections, symbols := read.map Prod.snd, relocs := relocs.flatten, machine }

/-- The object as the writer stores it: local symbols first, every import global, the
relocations grouped by section in section order and renumbered with the symbols, and every
alignment at least one. -/
def normalize (obj : Object) : Object :=
  let order : List Nat := symbolOrder obj
  { sections := obj.sections.map fun sec => { sec with align := max sec.align 1 },
    symbols := order.map fun index =>
      let sym : Symbol := obj.symbols.getD index default
      { sym with global := elfGlobal sym },
    relocs := (List.range obj.sections.length).flatMap fun sectionIdx =>
      (obj.relocs.filter fun reloc => reloc.sectionIdx = sectionIdx).map fun reloc =>
        { reloc with symbol := order.idxOf reloc.symbol },
    machine := obj.machine }

/-- An object the writer stores faithfully, so that reading its file gives it back. Every index
names something in the object, no name holds a zero byte, a zero-initialised section holds only
zeros, every number fits in its field, and the file is shorter than `2^32` bytes, which keeps every
offset into the file and into its string tables within its field. This is proof-only evidence. -/
structure WellFormed (obj : Object) : Prop where
  /-- each symbol's section exists, its offset and size fit in 64 bits and its name has no zero
  byte -/
  symbols : ∀ sym ∈ obj.symbols, (∀ place, sym.def? = some place →
      place.1 < obj.sections.length ∧ place.2 < 2 ^ 64) ∧ sym.size < 2 ^ 64 ∧
      0 ∉ sym.name.toUTF8.toList
  /-- each section's name has no zero byte, its alignment fits in 64 bits, its size in 32 bits,
  and it holds only zeros when it is zero-initialised -/
  sections : ∀ sec ∈ obj.sections, 0 ∉ sec.name.toUTF8.toList ∧ sec.align < 2 ^ 64 ∧
      sec.bytes.length < 2 ^ 32 ∧ (sec.kind = .bss → ∀ byte ∈ sec.bytes, byte = 0)
  /-- each relocation's section and symbol exist, and its offset and addend fit in 64 bits -/
  relocs : ∀ reloc ∈ obj.relocs, reloc.sectionIdx < obj.sections.length ∧
      reloc.symbol < obj.symbols.length ∧ reloc.offset < 2 ^ 64 ∧
      -2 ^ 63 ≤ reloc.addend ∧ reloc.addend < 2 ^ 63
  /-- each relocation is of a kind the object's machine has -/
  relocKinds : ∀ reloc ∈ obj.relocs, obj.machine.hasReloc reloc.kind
  /-- the section headers, at most two per section and five more, number fewer than `2^16` -/
  count : 2 * obj.sections.length + 5 < 2 ^ 16
  /-- the file is shorter than `2^32` bytes -/
  file : (relocatableBytes obj).length < 2 ^ 32

end Millipede.Reader
