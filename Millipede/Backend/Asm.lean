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

end Millipede.Backend
