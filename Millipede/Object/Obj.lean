module

public import Std.Tactic.Do

/-!
# Objects

A relocatable object independent of its file format: sections of bytes, symbols that name
offsets in sections, and relocations that ask the linker to patch bytes with the address of a
symbol. The ELF writer gives the bytes of an object, and the linker joins objects into an
executable image.
-/

@[expose] public section

namespace Millipede.Obj

/-- The kind of a section, which fixes its permissions when loaded. -/
inductive SectionKind where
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
structure Section where
  /-- the section's name, such as `.text` -/
  name : String
  /-- the section's kind -/
  kind : SectionKind
  /-- the alignment in bytes, a power of two -/
  align : Nat
  /-- the contents; for `bss`, the zero bytes the section occupies -/
  bytes : List UInt8
  deriving DecidableEq, Repr, Inhabited

/-- A symbol: its name, and either the section and offset it is defined at or nothing when it
is undefined here. -/
structure Symbol where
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
inductive RelocKind where
  /-- a 32-bit signed displacement from the end of the patched field, as `call rel32` uses;
  `R_X86_64_PLT32` or `R_X86_64_PC32` in ELF -/
  | pc32
  /-- a 64-bit absolute address, `R_X86_64_64` -/
  | abs64
  deriving DecidableEq, Repr, Inhabited

/-- A relocation: patch the bytes at `offset` of section `sectionIdx` with the address of symbol
`symbol` plus `addend`, in the manner `kind` gives. -/
structure Reloc where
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
structure Object where
  /-- the sections -/
  sections : List Section
  /-- the symbols -/
  symbols : List Symbol
  /-- the relocations -/
  relocs : List Reloc
  deriving DecidableEq, Repr, Inhabited

/-- The names of the symbols an object defines and shows to other objects, which the linker
resolves other objects' imports to. -/
def Object.definedGlobals (obj : Object) : List String :=
  (obj.symbols.filter fun sym => sym.global && sym.def?.isSome).map (·.name)

end Millipede.Obj
