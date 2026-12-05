module

public import Millipede.Object.ElfRel.Write
meta import Millipede.Object.ElfRel.Write

@[expose] public section

/-!
# Tests for the ELF64 relocatable-object writer

Two hand-made objects:

* `mixX64` has a `text`, `rodata`, `data` and `bss` section, global symbols listed
  before local ones, relocations in `text` and in `data`, a negative and a positive addend, and a
  reference to `ext_fn`, which no symbol defines.
* `cX64` is `_start: c_add(40, 2); exit(result)`, the code calling the C function
  `c_add`, which scripts/targets/elfrel-check.sh links against a C object.

The fixed header fields and relocation types of a written file hold the numbers of the gABI and
the x86-64 supplement at their offsets (`specFields`, `specRelocs`), and the writer refuses objects
it cannot represent. Two seeded bugs, a machine table that writes `pc32` as `R_X86_64_64` and a
writer that drops the addends, are caught by these checks. `describe` gives the object a file
should hold, which scripts/targets/elfrel-check.sh compares with an independent reader's view.
-/

namespace Millipede.ElfRel.Tests

open Millipede Millipede.ElfRel

/-- An object with its local symbols before its global ones, the order of an ELF symbol table. -/
def norm (o : Obj) : Obj :=
  { o with symbols := o.symbols.filter (!·.global) ++ o.symbols.filter (·.global) }

/-- The writer accepts the object. -/
def writes (m : Mach) (o : Obj) : Bool := (write m o).toBool

/-! ### Hand-made objects -/

/-- An object with every kind of section, for x86-64. -/
def mixX64 : Obj where
  sections := [⟨".text", .text, 16, [0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0,
                0xc3], 0⟩,
               ⟨".rodata", .rodata, 8, [104, 105, 10], 0⟩,
               ⟨".data", .data, 8, List.replicate 16 0, 0⟩,
               ⟨".bss", .bss, 16, [], 32⟩]
  symbols := [⟨"g_main", 0, 0, true⟩, ⟨"l_str", 1, 0, false⟩, ⟨"g_data", 2, 0, true⟩,
              ⟨"l_buf", 3, 0, false⟩]
  relocs := [⟨0, 3, .pc32, "l_str", -4⟩, ⟨0, 8, .pc32, "ext_fn", -4⟩, ⟨0, 13, .pc32, "ext_fn", -4⟩,
             ⟨2, 0, .abs64, "l_buf", 8⟩, ⟨2, 8, .abs64, "g_main", 0⟩]

/-- `_start: c_add(40, 2); exit(result)` for x86-64. -/
def cX64 : Obj where
  sections := [⟨".text", .text, 16, [0xbf, 40, 0, 0, 0, 0xbe, 2, 0, 0, 0, 0xe8, 0, 0, 0, 0,
                0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05], 0⟩]
  symbols := [⟨"_start", 0, 0, true⟩]
  relocs := [⟨0, 11, .pc32, "c_add", -4⟩]

#guard writes x64 mixX64
#guard writes x64 cX64

/-- The bytes of a written object. -/
def bytesOf (m : Mach) (o : Obj) : List UInt8 := ((write m o).toOption).getD []

def mixX64Bytes : List UInt8 := bytesOf x64 mixX64

/-! ### Fixed values against the specification -/

/-- Little-endian field at an offset. -/
def fieldAt (bs : List UInt8) (off w : Nat) : Nat := natOfBytes ((bs.drop off).take w)

/-- The fixed ELF header fields of an x86-64 relocatable object, as offset, width and value, from
the gABI's layout of `Elf64_Ehdr`: the magic, `ELFCLASS64`, `ELFDATA2LSB`, `EV_CURRENT`,
`ELFOSABI_SYSV`, then `e_type = ET_REL`, `e_machine = EM_X86_64`, `e_version`, `e_entry`,
`e_phoff`, `e_flags`, `e_ehsize`, `e_phnum` and `e_shentsize`. -/
def specFields (machine : Nat) : List (Nat × Nat × Nat) :=
  [ (0, 4, 0x464c457f), (4, 1, 2), (5, 1, 1), (6, 1, 1), (7, 1, 0),
    (16, 2, 1), (18, 2, machine), (20, 4, 1), (24, 8, 0), (32, 8, 0), (48, 4, 0), (52, 2, 64),
    (56, 2, 0), (58, 2, 64) ]

#guard (specFields 62).all fun (off, w, v) => fieldAt mixX64Bytes off w = v

/-- Section header `k` of a file, from `e_shoff` at offset 40 and 64-byte headers. -/
def shdrAt (bs : List UInt8) (k : Nat) (field w : Nat) : Nat :=
  fieldAt bs (fieldAt bs 40 8 + 64 * k + field) w

/-- The section headers of `mixX64`, by the gABI's `Elf64_Shdr` offsets: `sh_type` at 4,
`sh_flags` at 8, `sh_link` at 40, `sh_info` at 44, `sh_addralign` at 48 and `sh_entsize` at 56.
`.text` is `SHT_PROGBITS` with `SHF_ALLOC | SHF_EXECINSTR`, `.rodata` has `SHF_ALLOC`, `.data`
`SHF_ALLOC | SHF_WRITE`, `.bss` is `SHT_NOBITS`, `.symtab` is `SHT_SYMTAB` with 24-byte entries,
the string tables are `SHT_STRTAB`, and `.rela.text` is `SHT_RELA` with `SHF_INFO_LINK`, 24-byte
entries, the symbol table as link and `.text` as info. -/
def specShdrs : List (Nat × Nat × Nat × Nat) :=
  [ (1, 4, 4, 1), (1, 8, 8, 6), (1, 48, 8, 16), (2, 4, 4, 1), (2, 8, 8, 2), (3, 4, 4, 1),
    (3, 8, 8, 3), (4, 4, 4, 8), (4, 8, 8, 3), (6, 4, 4, 2), (6, 56, 8, 24), (6, 40, 4, 7),
    (7, 4, 4, 3), (8, 4, 4, 3), (9, 4, 4, 4), (9, 8, 8, 0x40), (9, 56, 8, 24), (9, 40, 4, 6),
    (9, 44, 4, 1) ]

#guard specShdrs.all fun (k, f, w, v) => shdrAt mixX64Bytes k f w = v
-- e_shstrndx names the section-name table, section 8
#guard fieldAt mixX64Bytes 62 2 = 8

/-- The first relocation entry of `.rela.text`: `r_info` at offset 8 holds the symbol index in its
high 32 bits and the type in its low 32 bits, and `r_addend` at 16 is signed. -/
def relaAt (bs : List UInt8) (k field w : Nat) : Nat :=
  fieldAt bs (shdrAt bs 9 24 8 + 24 * k + field) w

-- `lea rax, [rip + l_str]` is `R_X86_64_PC32` against symbol 1 with addend -4
#guard relaAt mixX64Bytes 0 0 8 = 3
#guard relaAt mixX64Bytes 0 8 8 = 1 * 2 ^ 32 + 2
#guard relaAt mixX64Bytes 0 16 8 = 2 ^ 64 - 4
-- `g_main` is a global function, `st_info = STB_GLOBAL << 4 | STT_FUNC`, in section 1
#guard fieldAt mixX64Bytes (shdrAt mixX64Bytes 6 24 8 + 24 * 3 + 4) 1 = 0x12
#guard fieldAt mixX64Bytes (shdrAt mixX64Bytes 6 24 8 + 24 * 3 + 6) 2 = 1

/-- The relocation types of the x86-64 psABI for each kind the assembler emits: `R_X86_64_PC32`
(2) and `R_X86_64_64` (1). -/
def specRelocs : List (RelocKind × Nat) := [(.pc32, 2), (.abs64, 1)]

/-- The machine table gives the specification's numbers. -/
def specRelocsOk (m : Mach) : Bool :=
  m.em == 62 && specRelocs.all fun (k, t) => m.relType k == some t

#guard specRelocsOk x64

/-! ### Seeded bugs -/

/-- A machine table that writes `pc32` as `R_X86_64_64`. -/
def x64Bad : Mach := { x64 with relType := fun k => if k = .pc32 then some 1 else x64.relType k }

#guard !specRelocsOk x64Bad

/-- A writer that drops the addends. -/
def dropAddends (o : Obj) : Obj := { o with relocs := o.relocs.map fun r => { r with addend := 0 } }

#guard relaAt (bytesOf x64 (dropAddends mixX64)) 0 16 8 != 2 ^ 64 - 4

/-! ### The writer refuses what the format cannot represent -/

def refused (m : Mach) (o : Obj) : Bool := (write m o).toBool = false

-- a `bss` section with bytes, and a `data` section with a zero-filled tail
#guard refused x64 { mixX64 with sections := mixX64.sections.set 3 ⟨".bss", .bss, 16, [1], 32⟩ }
#guard refused x64 { mixX64 with sections := mixX64.sections.set 2 ⟨".data", .data, 8, [1], 8⟩ }
-- a `data` section named `.text`, which GNU ld would place with the code, and a name that is
-- no standard one
#guard refused x64 { mixX64 with sections := mixX64.sections.set 2 ⟨".text", .data, 8, [1], 0⟩ }
#guard refused x64 { mixX64 with sections := mixX64.sections.set 2 ⟨".tdata", .data, 8, [1], 0⟩ }
#guard writes x64
  { mixX64 with sections := mixX64.sections.set 0 { mixX64.sections[0]! with name := ".text.hot" } }
-- an alignment of 3
#guard refused x64 { mixX64 with sections := mixX64.sections.set 1 ⟨".rodata", .rodata, 3, [1], 0⟩ }
-- two symbols named alike, an empty name, a name with a NUL byte
#guard refused x64 { mixX64 with symbols := ⟨"g_main", 1, 0, false⟩ :: mixX64.symbols }
#guard refused x64 { mixX64 with symbols := ⟨"", 1, 0, false⟩ :: mixX64.symbols }
#guard refused x64 { mixX64 with symbols := ⟨"a\x00b", 1, 0, false⟩ :: mixX64.symbols }
#guard refused x64 { mixX64 with sections := ⟨".te\x00xt", .text, 1, [], 0⟩ :: mixX64.sections.tail }
-- a symbol and a relocation in a missing section
#guard refused x64 { mixX64 with symbols := ⟨"x", 4, 0, false⟩ :: mixX64.symbols }
#guard refused x64 { mixX64 with relocs := ⟨4, 0, .abs64, "x", 0⟩ :: mixX64.relocs }
-- a word-ISA fixup in an x86-64 object
#guard refused x64 { mixX64 with relocs := ⟨0, 0, .word .branch26, "g_main", 0⟩ :: mixX64.relocs }
-- relocations of `.text` in two runs, and an addend outside 64 bits
#guard refused x64 { mixX64 with relocs := mixX64.relocs ++ [⟨0, 3, .pc32, "l_str", -4⟩] }
#guard refused x64 { mixX64 with relocs := ⟨0, 3, .pc32, "l_str", 2 ^ 63⟩ :: mixX64.relocs.tail }
-- but an object with no symbols, no relocations or no sections is written
#guard writes x64 ⟨[], [], []⟩
#guard writes x64 { mixX64 with relocs := [] }

/-! ### Relocation types -/

/-- `bs` with the `w`-byte field at `off` set to `v`. -/
def setField (bs : List UInt8) (off w v : Nat) : List UInt8 := patchBytes bs off (natBytes w v)

/-- Offsets in `mixX64Bytes`: section header `k`'s field, symbol `k`'s field and relocation
`k`'s field. -/
def shOff (k field : Nat) : Nat := fieldAt mixX64Bytes 40 8 + 64 * k + field
def symOff (k field : Nat) : Nat := shdrAt mixX64Bytes 6 24 8 + 24 * k + field
def relOff (k field : Nat) : Nat := shdrAt mixX64Bytes 9 24 8 + 24 * k + field

-- the writer gives `R_X86_64_PC32` to `l_str`, which `mixX64` defines, and `R_X86_64_PLT32` to
-- the undefined `ext_fn`
#guard fieldAt mixX64Bytes (relOff 0 8) 4 == 2 && fieldAt mixX64Bytes (relOff 1 8) 4 == 4

/-! ### Descriptions for the script -/

def hexBytes (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := fun (n : Nat) => "0123456789abcdef".toList.getD n '0'
    String.ofList [d (b.toNat / 16), d (b.toNat % 16)])

def kindName : SecKind → String
  | .text => "text" | .rodata => "rodata" | .data => "data" | .bss => "bss"

def relocName : RelocKind → String
  | .pc32 => "pc32"
  | .abs64 => "abs64"
  | .word .branch26 => "branch26"
  | .word .cond19 => "cond19"
  | .word .adr21 => "adr21"
  | .word .page21 => "page21"
  | .word (.lo12 s) => s!"lo12.{s}"
  | .word .rvB12 => "rvB12"
  | .word .rvJ20 => "rvJ20"
  | .word .rvHi20 => "rvHi20"
  | .word .rvLo12 => "rvLo12"

/-- One line per section, symbol and relocation, in the reader model's order. -/
def describe (o : Obj) : String :=
  String.join (o.sections.map fun s =>
    s!"section {s.name} {kindName s.kind} {s.align} {s.size} {hexBytes s.bytes}\n") ++
  String.join (o.symbols.map fun s =>
    s!"symbol {s.name} {s.sec} {s.offset} {if s.global then "global" else "local"}\n") ++
  String.join (o.relocs.map fun r =>
    s!"reloc {r.sec} {r.offset} {relocName r.kind} {r.sym} {r.addend}\n")

end Millipede.ElfRel.Tests
