module

public import Millipede.Object.MachO

/-!
# Mach-O reader

The reader gives the `Obj.Object` of a 64-bit Mach-O relocatable file for arm64, so that
Millipede's linker can take objects from disk. It walks the load commands, reads every section of
the first segment command, which it names by its kind since the linker places sections by kind,
and reads the symbol table and each section's relocations. It refuses debugging and common
symbols, a relocation that names no symbol, and a relocation type other than
`ARM64_RELOC_BRANCH26` and `ARM64_RELOC_UNSIGNED`, whose addend is the word the relocation
patches. Reading what the writer writes gives the object in the writer's form, `normalize`, as
`readRelocatable_relocatableBytes` proves for every well-formed object.
-/

namespace Millipede.MachO

open Millipede.Obj Millipede.Bytes

/-- The load commands of a file, `count` of them from `pos`, each as the bytes from its start to
the end of the file. -/
@[expose]
public def commands (file : List UInt8) : Nat → Nat → List (List UInt8)
  | 0, _ => []
  | count + 1, pos => file.drop pos :: commands file count (pos + readLe file (pos + 4) 4)

/-- The section header at `offset` of a segment command. -/
@[expose]
public def readSectionHeader (cmd : List UInt8) (offset : Nat) : SectionHeader :=
  { sectname := (cmd.drop offset).take 16, segname := (cmd.drop (offset + 16)).take 16,
    addr := readLe cmd (offset + 32) 8, size := readLe cmd (offset + 40) 8,
    offset := readLe cmd (offset + 48) 4, align := readLe cmd (offset + 52) 4,
    reloff := readLe cmd (offset + 56) 4, nreloc := readLe cmd (offset + 60) 4,
    flags := readLe cmd (offset + 64) 4, reserved1 := readLe cmd (offset + 68) 4,
    reserved2 := readLe cmd (offset + 72) 4 }

/-- The section headers of a segment command. -/
@[expose]
public def sectionHeaders (cmd : List UInt8) : List SectionHeader :=
  (List.range (readLe cmd 64 4)).map fun k =>
    readSectionHeader cmd (segmentHeaderSize + sectionHeaderSize * k)

/-- The kind of a section, from its type, its attributes and its segment. -/
@[expose]
public def sectionKind (header : SectionHeader) : SectionKind :=
  if header.flags % 256 = sZerofill then .bss
  else
    if header.flags / 0x400 % 2 = 1 || header.flags / 0x80000000 % 2 = 1 then .text
    else if header.segname = field16 textSegment then .rodata else .data

/-- The section of a header of a file. -/
@[expose]
public def readSection (file : List UInt8) (header : SectionHeader) : Except String Section := do
  if header.align ≥ 64 then
    throw "a section's alignment is too large"
  pure
      { name := sectName (sectionKind header), kind := sectionKind header,
        align := 2 ^ header.align,
        bytes :=
          if header.flags % 256 = sZerofill then zeros header.size
          else (file.drop header.offset).take header.size }

/-- The symbol whose 16 bytes start at `offset`, given the string table and the section
headers. -/
@[expose]
public def readSymbol (file strings : List UInt8) (headers : List SectionHeader) (offset : Nat) :
    Except String Symbol := do
  let name : String ← readName strings (readLe file offset 4)
  let type : Nat := readLe file (offset + 4) 1
  let sect : Nat := readLe file (offset + 5) 1
  let value : Nat := readLe file (offset + 8) 8
  if type / 32 ≠ 0 then
    throw s!"symbol {name} is a debugging symbol"
  if type % 16 / 2 = 0 then
    if value ≠ 0 then
      throw s!"symbol {name} is common"
    return { name, def? := none, global := type % 2 = 1 }
  if type % 16 / 2 ≠ 7 then
    throw s!"symbol {name} is absolute or indirect"
  let some header := headers[sect - 1]? | throw s!"symbol {name} names a missing section"
  if sect = 0 ∨ value < header.addr then
    throw s!"symbol {name} lies outside its section"
  return { name, def? := some (sect - 1, value - header.addr), global := type % 2 = 1 }

/-- A signed number from its 8-byte two's complement. -/
@[expose]
public def signed64 (value : Nat) : Int :=
  if value < 2 ^ 63 then value else (value : Int) - 2 ^ 64

/-- The relocation whose 8 bytes start at `offset`, of the object section `sectionIdx`, given the
sections read and the number of symbols. -/
@[expose]
public def readReloc (file : List UInt8) (sections : List Section) (nsyms sectionIdx offset : Nat) :
    Except String Reloc := do
  let address : Nat := readLe file offset 4
  let info : Nat := readLe file (offset + 4) 4
  if nsyms ≤ info % 2 ^ 24 then
    throw "a relocation names no symbol"
  let reloc : Reloc :=
    { sectionIdx, offset := address, symbol := info % 2 ^ 24, kind := .call26, addend := 0 }
  if info / 2 ^ 24 = relocBranch26Top then
    return reloc
  if info / 2 ^ 24 = relocUnsignedTop then
    return { reloc with
        kind := .abs64,
        addend := signed64 (readLe (sections.getD sectionIdx default).bytes address 8) }
  throw s!"relocation type {info / 2 ^ 28} is not supported"

/-- The object of a Mach-O relocatable file for arm64, or a message saying why it is refused. -/
@[expose]
public def readRelocatable (file : List UInt8) : Except String Object := do
  if readLe file 0 4 ≠ magic64 then
    throw "not a 64-bit Mach-O file"
  if readLe file 4 4 ≠ cpuArm64 then
    throw "not an arm64 file"
  if readLe file 12 4 ≠ mhObject then
    throw "not a relocatable file"
  let cmds : List (List UInt8) := commands file (readLe file 16 4) headerSize
  let some segment := cmds.find? (readLe · 0 4 = lcSegment64) | throw "no segment"
  let some symtab := cmds.find? (readLe · 0 4 = lcSymtab) | throw "no symbol table"
  let headers : List SectionHeader := sectionHeaders segment
  let sections : List Section ← headers.mapM (readSection file)
  let nsyms : Nat := readLe symtab 12 4
  let strings : List UInt8 := (file.drop (readLe symtab 16 4)).take (readLe symtab 20 4)
  let symbols : List Symbol ←
    (List.range nsyms).mapM fun i =>
        readSymbol file strings headers (readLe symtab 8 4 + nlistSize * i)
  let relocs : List (List Reloc) ←
    (List.range headers.length).mapM fun k =>
        let header : SectionHeader := headers.getD k default
        (List.range header.nreloc).mapM fun j =>
          readReloc file sections nsyms k (header.reloff + relocSize * j)
  pure { sections, symbols, relocs := relocs.flatten, machine := .aarch64 }

/-- The object as the writer stores it: each section named for its kind with its alignment a power
of two, the symbols in symbol table order, undefined ones external and none with a size, and the
relocations grouped by section and renumbered with the symbols. -/
@[expose]
public def normalize (obj : Object) : Object :=
  {
    sections :=
      obj.sections.map fun sec =>
        { sec with
          name := sectName sec.kind, align := 2 ^ Nat.log2 sec.align },
    symbols :=
      (orderedSymbols obj).map fun sym =>
        { sym with
          global := machoGlobal sym, size := 0 },
    relocs :=
      (groupedRelocs obj).map fun reloc =>
        { reloc with symbol := (symbolOrder obj).idxOf reloc.symbol },
    machine := obj.machine }

/-- An object the writer stores faithfully, so that reading its file gives it back. This is
proof-only evidence. -/
public structure WellFormed (obj : Object) : Prop where
  /-- the object is for arm64 -/
  machine : obj.machine = .aarch64
  /-- each symbol's section exists and its name has no zero byte -/
  symbols :
    ∀ sym ∈ obj.symbols,
      (∀ place, sym.def? = some place → place.1 < obj.sections.length ∧ place.2 < 2 ^ 32) ∧
        0 ∉ sym.name.toUTF8.toList
  /-- each section's alignment fits in 64 bits, and it holds only zeros when it is
  zero-initialised -/
  sections :
    ∀ sec ∈ obj.sections, sec.align < 2 ^ 64 ∧ (sec.kind = .bss → ∀ byte ∈ sec.bytes, byte = 0)
  /-- each relocation's section and symbol exist, its offset fits in 32 bits, and it is a
  `call26` with addend zero or an `abs64` whose patched word holds its addend, as Mach-O keeps
  it -/
  relocs :
    ∀ reloc ∈ obj.relocs,
      reloc.sectionIdx < obj.sections.length ∧
        reloc.symbol < obj.symbols.length ∧
        reloc.offset < 2 ^ 32 ∧
        ((reloc.kind = .call26 ∧ reloc.addend = 0) ∨
          (reloc.kind = .abs64 ∧
            -2 ^ 63 ≤ reloc.addend ∧
            reloc.addend < 2 ^ 63 ∧
            readLe (obj.sections.getD reloc.sectionIdx default).bytes reloc.offset 8 =
              (reloc.addend % 2 ^ 64).toNat))
  /-- the sections number fewer than 256 and the symbols fewer than `2^24` -/
  count : obj.sections.length < 256 ∧ obj.symbols.length < 2 ^ 24
  /-- the file is shorter than `2^32` bytes -/
  file : (relocatableBytes obj).length < 2 ^ 32

end Millipede.MachO
