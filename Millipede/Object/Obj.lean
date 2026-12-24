module

/-!
# Objects

A relocatable object independent of its file format: sections of bytes, symbols that name
offsets in sections, and relocations that ask the linker to patch bytes with the address of a
symbol, for the machine the object's code runs on. The ELF writer gives the bytes of an object,
and the linker joins objects of one machine into an executable image.
-/

namespace Millipede.Obj

/-- The machine an object's code is for, which the file names and the linker and loader check. -/
public inductive Machine where
  /-- x86-64, `EM_X86_64` -/
  | x86_64
  /-- AArch64, `EM_AARCH64` -/
  | aarch64
  /-- RISC-V 64, `EM_RISCV` -/
  | riscv64
  /-- RISC-V 32, `EM_RISCV` -/
  | riscv32
  deriving DecidableEq, Repr, Inhabited

/-- Whether a machine uses 32-bit addresses and ELF32 objects. -/
@[expose] public def Machine.is32Bit : Machine → Bool
  | .riscv32 => true
  | _ => false

/-- The ELF machine number of a machine. -/
@[expose] public def Machine.number : Machine → Nat
  | .x86_64 => 62
  | .aarch64 => 183
  | .riscv64 => 243
  | .riscv32 => 243

/-- The 64-bit machine with an ELF machine number, if it is one Millipede knows. -/
@[expose] public def Machine.ofNumber : Nat → Option Machine
  | 62 => some .x86_64
  | 183 => some .aarch64
  | 243 => some .riscv64
  | _ => none

/-- The 32-bit machine with an ELF machine number, if it is one Millipede knows. -/
@[expose] public def Machine.ofNumber32 : Nat → Option Machine
  | 243 => some .riscv32
  | _ => none

public theorem Machine.ofNumber_number {machine : Machine} (h64 : machine.is32Bit = false) :
    Machine.ofNumber machine.number = some machine := by
  cases machine <;> simp_all [Machine.is32Bit, Machine.number, Machine.ofNumber]

public theorem Machine.ofNumber32_number {machine : Machine} (h32 : machine.is32Bit = true) :
    Machine.ofNumber32 machine.number = some machine := by
  cases machine <;> simp_all [Machine.is32Bit, Machine.number, Machine.ofNumber32]

/-- The kind of a section, which fixes its permissions when loaded. -/
public inductive SectionKind where
  /-- code, readable and executable, never writable -/
  | text
  /-- constant data, readable -/
  | rodata
  /-- data, readable and writable -/
  | data
  /-- zero-initialised data, which takes no bytes in the file -/
  | bss
  deriving DecidableEq, Repr, Inhabited

/-- A section: its name, kind, alignment and contents. -/
public structure Section where
  /-- the section's name, such as `.text` -/
  name : String
  /-- the section's kind -/
  kind : SectionKind
  /-- the alignment in bytes, a power of two -/
  align : Nat
  /-- the contents; for `bss`, the zero bytes the section occupies -/
  bytes : List UInt8
  deriving DecidableEq, Repr, Inhabited

/-- A symbol: its name, and the section and offset it is defined at, if it is defined here. -/
public structure Symbol where
  /-- the symbol's name -/
  name : String
  /-- the index of the defining section and the offset in it, or `none` for an import -/
  def? : Option (Nat × Nat)
  /-- whether the symbol is visible to other objects -/
  global : Bool
  /-- the size of the thing named, in bytes -/
  size : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a relocation, which says how the address is written. -/
public inductive RelocKind where
  /-- a 32-bit signed displacement from the end of the patched field, as `call rel32` uses;
  `R_X86_64_PLT32` or `R_X86_64_PC32` in ELF -/
  | pc32
  /-- a 32-bit absolute address, `R_RISCV_32` -/
  | abs32
  /-- a 64-bit absolute address, `R_X86_64_64` or `R_AARCH64_ABS64` -/
  | abs64
  /-- the AArch64 instruction `bl` to the address, whose field is the whole instruction word:
  the opcode `0x94000000` with the word offset from the field to the address in its low 26 bits;
  `R_AARCH64_CALL26` in ELF -/
  | call26
  /-- the RISC-V instruction `jal ra` to the address, whose field is the whole instruction word:
  the opcode `0x0EF` with the offset from the field to the address scattered over its upper 20
  bits as the J-type immediate; `R_RISCV_JAL` in ELF -/
  | jal
  deriving DecidableEq, Repr, Inhabited

/-- Whether a relocation writes an absolute address rather than a relative offset or branch. -/
@[expose] public def RelocKind.isAbsolute : RelocKind → Bool
  | .abs32 | .abs64 => true
  | .pc32 | .call26 | .jal => false

/-- Whether a machine has a relocation of a kind: `call26` is AArch64's and `jal` is RISC-V's. -/
@[expose] public def Machine.hasReloc : Machine → RelocKind → Bool
  | .x86_64, .call26 | .x86_64, .jal | .x86_64, .abs32 => false
  | .aarch64, .jal | .aarch64, .abs32 => false
  | .riscv64, .call26 | .riscv64, .abs32 => false
  | .riscv32, .call26 | .riscv32, .abs64 => false
  | _, _ => true

/-- A relocation: patch the bytes at `offset` of section `sectionIdx` with the address of symbol
`symbol` plus `addend`, in the manner `kind` gives. -/
public structure Reloc where
  /-- the index of the section patched -/
  sectionIdx : Nat
  /-- the offset of the patched field in that section -/
  offset : Nat
  /-- the index of the symbol whose address is written -/
  symbol : Nat
  /-- how the address is written -/
  kind : RelocKind
  /-- a constant added to the address -/
  addend : Int
  deriving DecidableEq, Repr, Inhabited

/-- A relocatable object. This is data. -/
public structure Object where
  /-- the sections -/
  sections : List Section
  /-- the symbols -/
  symbols : List Symbol
  /-- the relocations -/
  relocs : List Reloc
  /-- the machine the code is for -/
  machine : Machine := .x86_64
  deriving DecidableEq, Repr, Inhabited

/-- The names of the global symbols an object defines, to which the linker resolves imports. -/
@[expose] public def Object.definedGlobals (obj : Object) : List String :=
  (obj.symbols.filter fun sym => sym.global && sym.def?.isSome).map (·.name)

end Millipede.Obj
