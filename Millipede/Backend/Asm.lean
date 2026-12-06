module

public import Millipede.Object.Obj

/-!
# Assembled functions

What a target's assembler gives for one function, whatever the instruction set: the function's
bytes, the relocations its calls and address computations ask for, and the offset of each label
and instruction. `Millipede.Backend.Emit` places the assembled functions of a module in one
object, and each target's proofs read the offsets to find an instruction's bytes.
-/

@[expose] public section

namespace Millipede.Backend

/-- A relocation that the assembler asks for: patch the field at `offset` of the function with the
address of `symbol` plus `addend`, in the manner `kind` gives. This is data. -/
structure AsmReloc where
  /-- the offset of the patched field from the function's first byte -/
  offset : Nat
  /-- the symbol whose address is written -/
  symbol : String
  /-- how the address is written -/
  kind : Obj.RelocKind
  /-- the constant added to the symbol's address -/
  addend : Int
  deriving DecidableEq, Repr, Inhabited

/-- A label and the offset of the instruction that follows it. This is data. -/
structure LabelOffset where
  /-- the label -/
  label : Nat
  /-- its offset from the function's first byte -/
  offset : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The assembled function: its bytes, the relocations of its calls and the offset of each
label. This is data. -/
structure AsmOut where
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
def findLabelOffset (labels : List LabelOffset) (label : Nat) : Except String Nat :=
  match labels.find? (·.label == label) with
  | some found => .ok found.offset
  | none => .error s!"assembler: undefined label {label}"

/-- Whether a list of labels has no label twice. -/
def labelsDistinct (labels : List LabelOffset) : Bool :=
  (labels.map (·.label)).eraseDups.length == labels.length

/-- Whether the elements of a list are distinct. -/
def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: rest => !rest.contains a && allDistinct rest

/-- What the assembler of a target whose instructions all take the same number of bytes needs:
the bytes each instruction of a function takes, which label one defines, the machine
instructions one stands for at an offset, the encoder, and the relocation one asks for. This is
data, one value per target. -/
structure FixedAsm (I M : Type) where
  /-- the target's name, for messages -/
  name : String
  /-- the bytes an instruction takes -/
  size : I → Nat
  /-- the label an instruction defines, if it is one -/
  label? : I → Option Nat
  /-- the machine instructions an instruction stands for at an offset, as its bytes read before
  the linker patches them -/
  machInstrsAt : List LabelOffset → I → Nat → Except String (List M)
  /-- the bytes of a machine instruction, if it has an encoding -/
  encode : M → Option (List UInt8)
  /-- the relocation an instruction at an offset asks for -/
  relocAt : I → Nat → Option AsmReloc

namespace FixedAsm

variable {I M : Type} (asm : FixedAsm I M)

/-- The offset of each instruction from the function's first byte, then the length of the
bytes. -/
def offsets : List I → Nat → List Nat
  | [], start => [start]
  | instr :: rest, start => start :: offsets rest (start + asm.size instr)

/-- The offset of every label of a function. -/
def labelOffsets (instrs : List I) : List LabelOffset :=
  (instrs.zip (asm.offsets instrs 0)).filterMap fun (instr, offset) =>
    (asm.label? instr).map fun label => { label, offset }

/-- Assemble one function: emit the bytes of each instruction and a relocation for each call. A
label defined twice, a branch to an undefined label or out of reach, and an instruction without
an encoding are errors. -/
def assemble [Repr I] (instrs : List I) : Except String AsmOut := do
  let offsets := asm.offsets instrs 0
  let labels := asm.labelOffsets instrs
  if !labelsDistinct labels then throw s!"{asm.name} assembler: a label is defined twice"
  let mut bytes : Array UInt8 := #[]
  let mut relocs : Array AsmReloc := #[]
  for (instr, offset) in instrs.zip offsets do
    for machInstr in ← asm.machInstrsAt labels instr offset do
      match asm.encode machInstr with
      | some word => bytes := bytes ++ word.toArray
      | none => throw s!"{asm.name} assembler: no encoding for {repr instr}"
    if let some reloc := asm.relocAt instr offset then relocs := relocs.push reloc
  return { bytes := bytes.toList, relocs := relocs.toList, labels, offsets }

end FixedAsm

end Millipede.Backend
