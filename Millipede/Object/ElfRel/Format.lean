module

public import Millipede.Object.Elf.Format
public import Millipede.Object.Link

@[expose] public section

/-!
# The ELF64 relocatable object format

This file gives the layout of ELF64 relocatable objects (`ET_REL`, `.o` files) that the writer
uses. The numbers come from the System V gABI and the x86-64 psABI. A record of the file, such as a
section header, a symbol or a relocation entry, is a list of little-endian fields whose widths a
list of numbers gives, written with the codec of the ELF executable format.
The file also defines
string tables, which hold NUL-terminated names, and `Mach`, which gives a machine's `e_machine`
and the relocation types that correspond to each `RelocKind`.
-/

namespace Millipede.ElfRel

open Elf (fits mod_of_fits zeros encodeW decodeW fitsW encodeW_length decodeW_encodeW encodeTab decodeTab decodeTab_encodeTab)

/-! ### Constants of the gABI and the psABIs -/

def ET_REL : Nat := 1
def SHT_PROGBITS : Nat := 1
def SHT_SYMTAB : Nat := 2
def SHT_STRTAB : Nat := 3
def SHT_RELA : Nat := 4
def SHT_NOBITS : Nat := 8
def SHF_WRITE : Nat := 1
def SHF_ALLOC : Nat := 2
def SHF_EXECINSTR : Nat := 4
def SHF_INFO_LINK : Nat := 0x40
def STB_LOCAL : Nat := 0
def STB_GLOBAL : Nat := 1
def STT_NOTYPE : Nat := 0
def STT_OBJECT : Nat := 1
def STT_FUNC : Nat := 2
def STT_SECTION : Nat := 3
def STT_FILE : Nat := 4
/-- The first reserved section index; indices from here on are not section numbers. -/
def SHN_LORESERVE : Nat := 0xff00
def SHDR_SIZE : Nat := 64
def SYM_SIZE : Nat := 24
def RELA_SIZE : Nat := 24

def EM_X86_64 : Nat := 62

def R_X86_64_64 : Nat := 1
def R_X86_64_PC32 : Nat := 2
def R_X86_64_PLT32 : Nat := 4

/-- `a` is 0 or a power of 2, as `sh_addralign` must be. -/
def isAlign (a : Nat) : Bool := a == 0 || a == 2 ^ Nat.log2 a

/-- The name of the output section into which the default linker scripts of GNU ld and ld.lld
gather the sections of kind `k`. -/
def stdName : SecKind → String
  | .text => ".text"
  | .rodata => ".rodata"
  | .data => ".data"
  | .bss => ".bss"

/-- A section of kind `k` may be named `n`: `n` is `stdName k`, alone or followed by a dot and a
suffix. A system linker places an input section by its name, so a section named `.text` that is
writable would land in the read-only and executable segment, and a name such as `.tdata` or
`.init_array` would give the section a meaning that its kind does not have. -/
def nameFits (k : SecKind) (n : String) : Bool := n == stdName k || n.startsWith (stdName k ++ ".")

/-! ### Section headers, symbols and relocation entries -/

/-- The widths of the fields of `Elf64_Shdr`: `sh_name`, `sh_type`, `sh_flags`, `sh_addr`,
`sh_offset`, `sh_size`, `sh_link`, `sh_info`, `sh_addralign` and `sh_entsize`. -/
def shdrW : List Nat := [4, 4, 8, 8, 8, 8, 4, 4, 8, 8]
/-- The widths of the fields of `Elf64_Sym`: `st_name`, `st_info`, `st_other`, `st_shndx`,
`st_value` and `st_size`. -/
def symW : List Nat := [4, 1, 1, 2, 8, 8]
/-- The widths of the fields of `Elf64_Rela`: `r_offset`, `r_info` and `r_addend`. -/
def relaW : List Nat := [8, 8, 8]

/-- A section header. -/
structure Shdr where
  name : Nat
  type : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  addralign : Nat
  entsize : Nat
deriving DecidableEq, Repr, Inhabited

def Shdr.toList (h : Shdr) : List Nat :=
  [h.name, h.type, h.flags, h.addr, h.offset, h.size, h.link, h.info, h.addralign, h.entsize]

/-- The all-zero header that index 0 must hold. -/
def Shdr.null : Shdr := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A symbol-table entry. `info` holds the binding in its high 4 bits and the type in its low 4
bits. -/
structure Sym where
  name : Nat
  info : Nat
  other : Nat
  shndx : Nat
  value : Nat
  size : Nat
deriving DecidableEq, Repr, Inhabited

def Sym.toList (s : Sym) : List Nat := [s.name, s.info, s.other, s.shndx, s.value, s.size]

/-! ### String tables -/

/-- The UTF-8 bytes of a string. -/
def strBytes (s : String) : List UInt8 := s.toUTF8.data.toList

/-- A string table: a NUL byte, then each name followed by a NUL byte. -/
def strtab (names : List (List UInt8)) : List UInt8 := 0 :: names.flatMap (· ++ [0])

/-- The offsets of the names in a table whose part after the first NUL starts at `cur`. -/
def strOffs : Nat → List (List UInt8) → List Nat
  | _, [] => []
  | cur, n :: ns => cur :: strOffs (cur + n.length + 1) ns

/-! ### Machines -/

/-- What the format needs to know of a machine: its `e_machine` and its relocation types. A
`RelocKind` is written with the type `relType` gives. A relocation against a symbol the object
does not define is written with the type `relTypeUndef` gives, which differs from `relType` where
the processor supplement asks for a type that lets the system linker route the reference through
a PLT. This is data. -/
structure Mach where
  /-- the `e_machine` value -/
  em : Nat
  /-- the relocation type of a kind against a symbol the object defines -/
  relType : RelocKind → Option Nat
  /-- the relocation type of a kind against a symbol the object leaves undefined -/
  relTypeUndef : RelocKind → Option Nat := relType

/-- The relocation type of kind `k` against a symbol that the object defines when `defined`. -/
def Mach.typeFor (m : Mach) (defined : Bool) (k : RelocKind) : Option Nat :=
  if defined then m.relType k else m.relTypeUndef k

/-- x86-64. `pc32` is `R_X86_64_PC32` and `abs64` is `R_X86_64_64`. A `pc32` field against an
undefined symbol, a call of a C function, is `R_X86_64_PLT32`, as the psABI asks of calls, so the
system linker may route it through a PLT when the function lives in a shared library. -/
def x64 : Mach where
  em := EM_X86_64
  relType
    | .pc32 => some R_X86_64_PC32
    | .abs64 => some R_X86_64_64
    | .word _ => none
  relTypeUndef
    | .pc32 => some R_X86_64_PLT32
    | .abs64 => some R_X86_64_64
    | .word _ => none

end Millipede.ElfRel
