module

public import Millipede.Object.Coff

/-!
# COFF reader

The reader gives the `Obj.Object` of a COFF relocatable file for x86-64, so that Millipede's
linker can take objects from disk. It reads every section, which it names by its kind since the
linker places sections by kind, the symbol table and each section's relocations. A relocation's
addend is the number its field holds, less the distance from the field's end that its type
measures from. The reader refuses a file with an optional header, symbols with auxiliary records,
common and absolute symbols, storage classes other than external and static, and relocation types
other than `ADDR64` and `REL32` to `REL32_5`. Reading what the writer writes gives the object in
the writer's form, `normalize`, as `readRelocatable_relocatableBytes` in `CoffReadProofs` proves for
every well-formed object.
-/

namespace Millipede.Coff

open Millipede.Obj Millipede.Bytes

/-- A signed number from its `bits`-bit two's complement. -/
@[expose]
public def signed (bits value : Nat) : Int :=
  if value < 2 ^ (bits - 1) then value else (value : Int) - 2 ^ bits

/-- The kind of a section from its characteristics: uninitialized data, code, data that is
written, or else constant data. -/
@[expose]
public def flagsKind (flags : Nat) : SectionKind :=
  if flags / 0x80 % 2 = 1 then .bss
  else if flags / 0x20 % 2 = 1 then .text else if flags / 2 ^ 31 % 2 = 1 then .data else .rodata

/-- The section of a header of a file: its alignment is `2^(n-1)` for the alignment number `n` of
its characteristics, or 16 when there is none. -/
@[expose]
public def readSection (file : List UInt8) (header : SectionHeader) : Section :=
  let kind : SectionKind := flagsKind header.flags
  let alignCode : Nat := header.flags / 2 ^ 20 % 16
  { name := sectName kind, kind, align := if alignCode = 0 then 16 else 2 ^ (alignCode - 1),
    bytes :=
      if kind = .bss then zeros header.rawSize
      else (file.drop header.rawPointer).take header.rawSize }

/-- The symbol whose 18 bytes start at `offset`, given the string table and the number of
sections. A name whose first four bytes are zero is in the string table, and otherwise it is the
record's first 8 bytes. -/
@[expose]
public def readSymbol (file strings : List UInt8) (nsections offset : Nat) : Except String Symbol :=
  do
  let name : String ←
    if readLe file offset 4 = 0 then
      readName strings (readLe file (offset + 4) 4)
    else
      readName ((file.drop offset).take 8 ++ [0]) 0
  let value : Nat := readLe file (offset + 8) 4
  let sect : Nat := readLe file (offset + 12) 2
  let storage : Nat := readLe file (offset + 16) 1
  if readLe file (offset + 17) 1 ≠ 0 then
    throw s!"symbol {name} has auxiliary records"
  if sect = 0 then
    if storage ≠ classExternal ∨ value ≠ 0 then
      throw s!"symbol {name} is common or not external"
    return { name, def? := none, global := true }
  if nsections < sect then
    throw s!"symbol {name} names a missing section"
  if storage = classExternal then
    return { name, def? := some (sect - 1, value), global := true }
  if storage = classStatic then
    return { name, def? := some (sect - 1, value), global := false }
  throw s!"symbol {name} has storage class {storage}"

/-- The relocation whose 10 bytes start at `offset`, of the object section `sectionIdx`, given the
sections read and the number of symbols. -/
@[expose]
public def readReloc (file : List UInt8) (sections : List Section) (nsyms sectionIdx offset : Nat) :
    Except String Reloc := do
  let address : Nat := readLe file offset 4
  let symbol : Nat := readLe file (offset + 4) 4
  let type : Nat := readLe file (offset + 8) 2
  let bytes : List UInt8 := (sections.getD sectionIdx default).bytes
  if nsyms ≤ symbol then
    throw "a relocation names no symbol"
  if type = relAddr64 then
    return { sectionIdx, offset := address, symbol, kind := .abs64,
             addend := signed 64 (readLe bytes address 8) }
  if 4 ≤ type ∧ type ≤ 9 then
    return { sectionIdx, offset := address, symbol, kind := .pc32,
             addend := signed 32 (readLe bytes address 4) - type }
  throw s!"relocation type {type} is not supported"

/-- The object of a COFF relocatable file for x86-64, or a message saying why it is refused. -/
@[expose]
public def readRelocatable (file : List UInt8) : Except String Object := do
  if readLe file 0 2 ≠ machineAmd64 then
    throw "not an x86-64 COFF object"
  if readLe file 16 2 ≠ 0 then
    throw "not a relocatable file"
  let nsections : Nat := readLe file 2 2
  let symStart : Nat := readLe file 8 4
  let nsyms : Nat := readLe file 12 4
  let headers : List SectionHeader :=
    (List.range nsections).map fun k =>
      readSectionHeader file (fileHeaderSize + sectionHeaderSize * k)
  let sections : List Section := headers.map (readSection file)
  let strings : List UInt8 := file.drop (symStart + symbolSize * nsyms)
  let symbols : List Symbol ←
    (List.range nsyms).mapM fun i => readSymbol file strings nsections (symStart + symbolSize * i)
  let relocs : List (List Reloc) ←
    (List.range nsections).mapM fun k =>
        let header : SectionHeader := headers.getD k default
        (List.range header.relocCount).mapM fun j =>
          readReloc file sections nsyms k (header.relocPointer + relocSize * j)
  pure { sections, symbols, relocs := relocs.flatten, machine := .x86_64 }

/-- The object as the writer stores it: each section named for its kind with its alignment a power
of two, undefined symbols external and none with a size, and the relocations grouped by section. -/
@[expose]
public def normalize (obj : Object) : Object :=
  {
    sections :=
      obj.sections.map fun sec =>
        { sec with
          name := sectName sec.kind, align := 2 ^ Nat.log2 sec.align },
    symbols :=
      obj.symbols.map fun sym =>
        { sym with
          global := sym.global || sym.def?.isNone, size := 0 },
    relocs := MachO.groupedRelocs obj, machine := obj.machine }

/-- The field of a relocation holds its addend as COFF keeps it: an `abs64`'s 8 bytes hold the
addend, and a `pc32`'s 4 bytes hold the addend plus its type, `rel32Type`. This is proof-only. -/
@[expose]
public def InPlace (bytes : List UInt8) (reloc : Reloc) : Prop :=
  (reloc.kind = .pc32 ∧
      -2 ^ 31 ≤ reloc.addend + rel32Type reloc.addend ∧
      reloc.addend + rel32Type reloc.addend < 2 ^ 31 ∧
      readLe bytes reloc.offset 4 = ((reloc.addend + rel32Type reloc.addend) % 2 ^ 32).toNat) ∨
    (reloc.kind = .abs64 ∧
      -2 ^ 63 ≤ reloc.addend ∧
      reloc.addend < 2 ^ 63 ∧ readLe bytes reloc.offset 8 = (reloc.addend % 2 ^ 64).toNat)

/-- An object the writer stores faithfully, so that reading its file gives it back. This is
proof-only evidence. -/
public structure WellFormed (obj : Object) : Prop where
  /-- the object is for x86-64 -/
  machine : obj.machine = .x86_64
  /-- each symbol's section exists and its name has no zero byte -/
  symbols :
    ∀ sym ∈ obj.symbols,
      (∀ place, sym.def? = some place → place.1 < obj.sections.length ∧ place.2 < 2 ^ 32) ∧
        0 ∉ sym.name.toUTF8.toList
  /-- each section's alignment is at most 8192, and it holds only zeros when it is
  uninitialized -/
  sections :
    ∀ sec ∈ obj.sections, sec.align < 2 ^ 14 ∧ (sec.kind = .bss → ∀ byte ∈ sec.bytes, byte = 0)
  /-- each relocation's section and symbol exist, its offset fits in 32 bits, and its field holds
  its addend -/
  relocs :
    ∀ reloc ∈ obj.relocs,
      reloc.sectionIdx < obj.sections.length ∧
        reloc.symbol < obj.symbols.length ∧
        reloc.offset < 2 ^ 32 ∧ InPlace (obj.sections.getD reloc.sectionIdx default).bytes reloc
  /-- the sections number fewer than `2^15` and the relocations fewer than `2^16` -/
  count : obj.sections.length < 2 ^ 15 ∧ obj.relocs.length < 2 ^ 16
  /-- the file is shorter than `2^32` bytes -/
  file : (relocatableBytes obj).length < 2 ^ 32

end Millipede.Coff
