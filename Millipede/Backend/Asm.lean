module

public import Millipede.Object.Obj

/-!
# Assembled functions

What a target's assembler gives for one function: its bytes, the relocations its calls and
address computations ask for, and the offset of each label and instruction.
-/

namespace Millipede.Backend

/-- A relocation that the assembler asks for: patch the field at `offset` of the function with the
address of `symbol` plus `addend`, in the manner `kind` gives. This is data. -/
public structure AsmReloc where
  /-- the offset of the patched field from the function's first byte -/
  offset : Nat
  /-- the symbol whose address is written -/
  symbol : String
  /-- how the address is written -/
  kind : Obj.RelocKind
  /-- the constant added to the symbol's address -/
  addend : Int
  deriving Repr, Inhabited

public instance : DecidableEq AsmReloc := fun a b =>
  if h : a.offset = b.offset ∧ a.symbol = b.symbol ∧ a.kind = b.kind ∧ a.addend = b.addend then
    isTrue
      (by
        cases a; cases b; simp_all)
  else
    isFalse
      (by
        intro heq; subst heq; exact h ⟨rfl, rfl, rfl, rfl⟩)

/-- A label and the offset of the instruction that follows it. This is data. -/
public structure LabelOffset where
  /-- the label -/
  label : Nat
  /-- its offset from the function's first byte -/
  offset : Nat
  deriving Repr, Inhabited

public instance : DecidableEq LabelOffset := fun a b =>
  if h : a.label = b.label ∧ a.offset = b.offset then
    isTrue
      (by
        cases a; cases b; simp_all)
  else
    isFalse
      (by
        intro heq; subst heq; exact h ⟨rfl, rfl⟩)

/-- An assembled function: its bytes, its calls' relocations and its label offsets. This is data. -/
public structure AsmOut where
  /-- the function's bytes -/
  bytes : List UInt8
  /-- one relocation for each instruction that names a symbol, in order -/
  relocs : List AsmReloc
  /-- the offset of each label -/
  labels : List LabelOffset
  /-- the offset of each instruction, labels included, and then the length of the bytes -/
  offsets : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The offset of a label, or an error when it is not defined. -/
@[expose]
public def findLabelOffset (labels : List LabelOffset) (label : Nat) : Except String Nat :=
  match labels.find? (·.label == label) with
  | some found => .ok found.offset
  | none => .error s!"assembler: undefined label {label}"

/-- Whether a list of labels has no label twice. -/
@[expose]
public def labelsDistinct (labels : List LabelOffset) : Bool :=
  (labels.map (·.label)).eraseDups.length == labels.length

/-- Whether the elements of a list are distinct. -/
@[expose]
public def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: rest => !rest.contains a && allDistinct rest

/-- What the assembler of a target whose instructions all take one size needs. This is data. -/
public structure FixedAsm (I M : Type) where
  /-- the target's name, for messages -/
  name : String
  /-- the bytes an instruction takes -/
  size : I → Nat
  /-- the label an instruction defines, if it is one -/
  label? : I → Option Nat
  /-- the machine instructions an instruction stands for at an offset, before the linker patches -/
  machInstrsAt : List LabelOffset → I → Nat → Except String (List M)
  /-- the bytes of a machine instruction, if it has an encoding -/
  encode : M → Option (List UInt8)
  /-- the relocation an instruction at an offset asks for -/
  relocAt : I → Nat → Option AsmReloc

namespace FixedAsm

variable {I M : Type} (asm : FixedAsm I M)

/-- The offset of each instruction from the function's first byte, then the length of the bytes. -/
@[expose]
public def offsets : List I → Nat → List Nat
  | [], start => [start]
  | instr :: rest, start => start :: offsets rest (start + asm.size instr)

/-- The offset of every label of a function. -/
@[expose]
public def labelOffsets (instrs : List I) : List LabelOffset :=
  (instrs.zip (asm.offsets instrs 0)).filterMap fun (instr, offset) =>
    (asm.label? instr).map fun label => { label, offset }

/-- Assemble one function: emit the bytes of each instruction and a relocation for each call. A
label defined twice, a branch to an undefined label or out of reach, and an instruction without
an encoding are errors. -/
@[expose]
public def assemble [Repr I] (instrs : List I) : Except String AsmOut := do
  let offsets := asm.offsets instrs 0
  let labels := asm.labelOffsets instrs
  if !labelsDistinct labels then
    throw s!"{asm.name} assembler: a label is defined twice"
  let mut bytes : Array UInt8 := #[]
  let mut relocs : Array AsmReloc := #[]
  for (instr, offset) in instrs.zip offsets do
    for machInstr in ← asm.machInstrsAt labels instr offset do
      match asm.encode machInstr with
      | some word =>
        bytes := bytes ++ word.toArray
      | none =>
        throw s!"{asm.name} assembler: no encoding for {repr instr}"
    if let some reloc := asm.relocAt instr offset then
      relocs := relocs.push reloc
  return { bytes := bytes.toList, relocs := relocs.toList, labels, offsets }

end FixedAsm

end Millipede.Backend
