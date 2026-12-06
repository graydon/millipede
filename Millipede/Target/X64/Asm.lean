module

public import Millipede.Target.X64.Decode
public import Millipede.Object.Obj

/-!
# The x86-64 assembler

The assembler gives the bytes of one function from its instructions. It resolves each jump to a
label of the function into an offset, choosing the two-byte form of every jump whose target is in
reach. It turns each call of a symbol into a `call rel32`, and each `leaSym` into a
`lea dst, [rip + disp32]`, whose field the linker patches through a relocation.

The layout starts with every jump in its short form and grows, round after round, each jump
whose target is out of reach of the short form. Offsets are measured from the jump's own first
byte, so growing a jump only moves other targets further away, and a jump that does not fit never
fits again. The rounds stop when none changes, and every jump then has the form `encode` chooses
for its final offset, which `assemble` checks as it emits the bytes.
-/

@[expose] public section

namespace Millipede.X64

/-- A relocation that the assembler asks for: patch the four bytes at `offset` of the function
with the address of `symbol` plus `addend`, relative to the field, in the manner `kind` gives.
This is data. -/
structure AsmReloc where
  /-- the offset of the patched field from the function's first byte -/
  offset : Nat
  /-- the symbol called -/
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
  /-- one relocation for each call and `leaSym`, in order -/
  relocs : List AsmReloc
  /-- the offset of each label -/
  labels : List LabelOffset
  /-- the offset of each instruction, labels included, and then the length of the bytes -/
  offsets : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- One instruction of a function as the layout sees it: fixed bytes, a label, a jump to a label
with the form chosen so far, or a call. -/
inductive AsmItem where
  /-- an instruction whose bytes do not depend on the layout -/
  | fixed (bytes : List UInt8)
  /-- a label -/
  | label (label : Nat)
  /-- a jump, conditional when `cond` is given, and whether it is in the short form -/
  | jump (cond : Option Cond) (label : Nat) (short : Bool)
  /-- a call of a symbol -/
  | call (symbol : String)
  /-- the address of a symbol plus an addend, computed relative to `rip` -/
  | addrOf (dst : Reg) (symbol : String) (addend : Int)

/-- The number of bytes an item takes. -/
def AsmItem.size : AsmItem → Nat
  | .fixed bytes => bytes.length
  | .label _ => 0
  | .jump _ _ true => 2
  | .jump none _ false => 5
  | .jump (some _) _ false => 6
  | .call _ => 5
  | .addrOf _ _ _ => leaRelLength

/-- The item of one instruction, with every jump in its short form. -/
def AsmItem.ofInstr (instr : Instr) : Except String AsmItem :=
  match instr with
  | .label l => .ok (.label l)
  | .jmp l => .ok (.jump none l true)
  | .jcc c l => .ok (.jump (some c) l true)
  | .call sym => .ok (.call sym)
  | .leaSym dst sym addend => .ok (.addrOf dst sym addend)
  | _ =>
    match encodeInstr instr with
    | some bytes => .ok (.fixed bytes)
    | none => .error s!"x64 assembler: no encoding for {repr instr}"

/-- The offset of each item from the function's first byte, given the offset of the first. -/
def itemOffsets : List AsmItem → Nat → List Nat
  | [], _ => []
  | item :: rest, start => start :: itemOffsets rest (start + item.size)

/-- The offset of every label in a list of items. -/
def labelOffsets (items : List AsmItem) : List LabelOffset :=
  (items.zip (itemOffsets items 0)).filterMap fun (item, offset) =>
    match item with
    | .label label => some { label, offset }
    | _ => none

/-- The offset of a label, or an error when it is not defined. -/
def findLabel (labels : List LabelOffset) (label : Nat) : Except String Nat :=
  match labels.find? (·.label == label) with
  | some found => .ok found.offset
  | none => .error s!"x64 assembler: undefined label {label}"

/-- One round of growing: every short jump whose target is out of reach of the short form becomes
long. -/
def growRound (items : List AsmItem) : List AsmItem :=
  let labels := labelOffsets items
  (items.zip (itemOffsets items 0)).map fun (item, offset) =>
    match item with
    | .jump cond label true =>
      match labels.find? (·.label == label) with
      | some target =>
        .jump cond label (shortJumpFits ((target.offset : Int) - offset))
      | none => item
    | _ => item

/-- Grow jumps until a round changes nothing, for at most `rounds` rounds. Each round that
changes something grows at least one jump, so the number of jumps plus one rounds suffice. -/
def growJumps : Nat → List AsmItem → List AsmItem
  | 0, items => items
  | rounds + 1, items =>
    let next := growRound items
    if next.map AsmItem.size == items.map AsmItem.size then items else growJumps rounds next

/-- The bytes of one item and the relocations it asks for. This is data. -/
structure Emitted where
  /-- the item's bytes -/
  bytes : List UInt8
  /-- its relocations -/
  relocs : List AsmReloc := []

/-- The bytes and relocations of one item at `offset`, checking that a jump has the form the
layout gave it. -/
def emitItem (labels : List LabelOffset) (item : AsmItem) (offset : Nat) :
    Except String Emitted :=
  match item with
  | .fixed bytes => .ok { bytes }
  | .label _ => .ok { bytes := [] }
  | .call symbol =>
    .ok { bytes := [0xE8, 0, 0, 0, 0],
          relocs := [{ offset := offset + 1, symbol, kind := .pc32, addend := -4 }] }
  | .addrOf dst symbol addend =>
    -- the field ends the instruction, so the address is taken from the field's end
    .ok { bytes := leaRelPrefix dst ++ [0, 0, 0, 0],
          relocs := [{ offset := offset + (leaRelPrefix dst).length, symbol, kind := .pc32,
                       addend := addend - 4 }] }
  | .jump cond label _ => do
    let target ← findLabel labels label
    let relative : Int := (target : Int) - offset
    let machInstr : MachInstr := match cond with
      | none => .jmpRel relative
      | some c => .jccRel c relative
    match encode machInstr with
    | some bytes =>
      if bytes.length = item.size then .ok { bytes }
      else .error s!"x64 assembler: jump to label {label} changed size"
    | none => .error s!"x64 assembler: jump to label {label} out of range"

/-- Whether a list of labels has no label twice. -/
def labelsDistinct (labels : List LabelOffset) : Bool :=
  (labels.map (·.label)).eraseDups.length == labels.length

/-- Lay out and emit one function, without checking the result. -/
def assembleUnchecked (instrs : List Instr) : Except String AsmOut := do
  let items ← instrs.mapM AsmItem.ofInstr
  let jumpCount := (items.filter fun | .jump .. => true | _ => false).length
  let items := growJumps (jumpCount + 1) items
  let labels := labelOffsets items
  if !labelsDistinct labels then
    throw "x64 assembler: a label is defined twice"
  let mut bytes : Array UInt8 := #[]
  let mut relocs : Array AsmReloc := #[]
  for (item, offset) in items.zip (itemOffsets items 0) do
    let emitted ← emitItem labels item offset
    bytes := bytes ++ emitted.bytes.toArray
    relocs := relocs ++ emitted.relocs.toArray
  return { bytes := bytes.toList, relocs := relocs.toList, labels,
           offsets := itemOffsets items 0 ++ [bytes.size] }

/-- The machine instruction that an instruction of a function stands for at `offset`, as its
bytes read before the linker patches their relocation fields, which are zero then: a call reads
as a call of the next instruction, and `leaSym` as the address of the next instruction. A label
stands for no machine instruction. -/
def expectedAt (labels : List LabelOffset) (instr : Instr) (offset : Nat) : Option MachInstr :=
  match instr with
  | .label _ => none
  | .jmp label => (labels.find? (·.label == label)).map fun target =>
      .jmpRel ((target.offset : Int) - offset)
  | .jcc c label => (labels.find? (·.label == label)).map fun target =>
      .jccRel c ((target.offset : Int) - offset)
  | .call _ => some (.callRel 5)
  | .leaSym dst _ _ => some (.leaRel dst leaRelLength)
  | instr => some (.plain instr)

/-- The relocation that an instruction at `offset` asks for, if any. -/
def relocAt (instr : Instr) (offset : Nat) : Option AsmReloc :=
  match instr with
  | .call symbol => some { offset := offset + 1, symbol, kind := .pc32, addend := -4 }
  | .leaSym dst symbol addend =>
    some { offset := offset + (leaRelPrefix dst).length, symbol, kind := .pc32,
           addend := addend - 4 }
  | _ => none

/-- Whether one instruction of an assembled function, at `offset` with the next instruction at
`next`, is laid out right. A label takes no bytes and is listed at its offset. Any other
instruction stands for a machine instruction whose encoding, at most `maxInstrLength` bytes, is
what the bytes hold from `offset` to `next`. -/
def AsmOut.instrOk (out : AsmOut) (instr : Instr) (offset next : Nat) : Bool :=
  match instr with
  | .label label => next == offset && out.labels.contains { label, offset }
  | _ =>
    match expectedAt out.labels instr offset with
    | some expected =>
      match encode expected with
      | some enc =>
        decide (enc.length ≤ maxInstrLength) && next == offset + enc.length &&
          (out.bytes.drop offset).take enc.length == enc
      | none => false
    | none => false

/-- The relocations the instructions of a function ask for at their offsets, in order. -/
def AsmOut.expectedRelocs (out : AsmOut) (instrs : List Instr) : List AsmReloc :=
  instrs.zipIdx.filterMap fun (instr, index) => relocAt instr (out.offsets.getD index 0)

/-- Whether the bytes of an assembled function hold its instructions: there is an offset for each
instruction and one for the end of the bytes, each instruction is laid out right between its
offset and the next, the relocations are those the instructions ask for, and no label is listed
twice. -/
def AsmOut.holds (out : AsmOut) (instrs : List Instr) : Bool :=
  out.offsets.length == instrs.length + 1 &&
    out.offsets.getD instrs.length 0 == out.bytes.length &&
    (List.range instrs.length).all (fun index =>
      out.instrOk (instrs.getD index .ret) (out.offsets.getD index 0)
        (out.offsets.getD (index + 1) 0)) &&
    out.relocs == out.expectedRelocs instrs &&
    decide (out.labels.map (·.label)).Nodup

/-- Assemble one function: lay out its jumps, then emit the bytes of each instruction and a
relocation for each call and `leaSym`. A label defined twice, a jump to an undefined label and
an instruction without an encoding are errors. The result is checked with `AsmOut.holds`, and a
result that fails the check is an error, so every function assembled holds its instructions, as
`assemble_holds` says. -/
def assemble (instrs : List Instr) : Except String AsmOut :=
  match assembleUnchecked instrs with
  | .error message => .error message
  | .ok out =>
    if out.holds instrs then .ok out
    else .error "x64 assembler: the bytes do not hold the instructions"

/-- The bytes of every assembled function hold its instructions. The assembler checks this of its
result, so the proof reads it off the check. -/
theorem assemble_holds (instrs : List Instr) (out : AsmOut) (h : assemble instrs = .ok out) :
    out.holds instrs = true := by
  unfold assemble at h
  split at h
  · cases h
  · split at h
    · cases h
      assumption
    · cases h

end Millipede.X64
