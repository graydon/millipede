module

public import Millipede.Target.X86.Encode

@[expose] public section

/-!
# The i386 decoder

`decode bs` returns the instruction at the start of `bs` and its length, or `none`. It works in
two stages. First `parse` reads an optional operand-size prefix `66`, the opcode, the ModRM and
SIB bytes, the displacement and the immediate, leniently, ignoring bits that the canonical form
fixes, such as the `reg` field of `setcc` or the scale of a SIB byte without an index. Then
`decode` encodes the parsed instruction again and accepts it only if those bytes are exactly
what `bs` starts with.

So `decode` accepts only the canonical encodings of the subset, and `decode bs = some (i, n)`
implies `bs = encode i ++ bs.drop n`. Every other byte sequence decodes to `none`, which leaves
the machine stuck. This includes other instructions, other prefixes, and alternative encodings
such as `8B` for a register move or `83` for a small immediate.
-/

namespace Millipede.X86

open X64 (modrm get32 Cond)

/-- The memory operand of a SIB byte `s` with a displacement: `[base + disp]` when the index field
names no index, else `[base + index * scale + disp]`. -/
def sibMem (s : UInt8) (d : UInt32) : Mem :=
  if h : Reg.ofBits (s >>> 3) = .esp then .base (Reg.ofBits s) d
  else .sib (Reg.ofBits s) ⟨_, h⟩ (Scale.ofBits (s >>> 6)) d

/-- Reads the ModRM byte with its SIB byte and displacement, and returns the 3-bit `reg` field,
the `r/m` operand and the bytes after it. It accepts mod = 11, mod = 10, reading the SIB byte
when r/m = 100, and the absolute mod = 00, r/m = 101. -/
def parseModRM : List UInt8 → Option (UInt8 × RM × List UInt8)
  | [] => none
  | m :: rest =>
    if m >>> 6 = 3 then some ((m >>> 3) &&& 7, .reg (Reg.ofBits m), rest)
    else if m >>> 6 = 2 then
      if m &&& 7 = 4 then
        match rest with
        | [] => none
        | sb :: rest' => (get32 rest').map fun p => ((m >>> 3) &&& 7, .mem (sibMem sb p.1), p.2)
      else (get32 rest).map fun p => ((m >>> 3) &&& 7, .mem (.base (Reg.ofBits m) p.1), p.2)
    else if m = modrm 0 ((m >>> 3) &&& 7) 5 then
      (get32 rest).map fun p => ((m >>> 3) &&& 7, .mem (.abs p.1), p.2)
    else none

/-- A ModRM operand that must be a register. -/
def parseModRMReg (bs : List UInt8) : Option (UInt8 × Reg × List UInt8) :=
  match parseModRM bs with
  | some (reg, .reg r, rest) => some (reg, r, rest)
  | _ => none

/-- A ModRM operand that must be memory. -/
def parseModRMMem (bs : List UInt8) : Option (UInt8 × Mem) :=
  match parseModRM bs with
  | some (reg, .mem m, _) => some (reg, m)
  | _ => none

/-- Parses the instruction after the opcode byte `0F`. -/
def parse0F : List UInt8 → Option Instr
  | [] => none
  | op2 :: rest =>
    if op2 = 0xAF then (parseModRMReg rest).map fun p => .imul (Reg.ofBits p.1) p.2.1
    else if op2 = 0xB6 then
      match parseModRM rest with
      | some (reg, .reg s, _) => some (.movzx (Reg.ofBits reg) s)
      | some (reg, .mem m, _) => some (.load8 (Reg.ofBits reg) m)
      | none => none
    else if op2 = 0xB7 then (parseModRMMem rest).map fun p => .load16 (Reg.ofBits p.1) p.2
    else if op2 >>> 4 = 8 then
      (Cond.ofCode op2).bind fun c => (get32 rest).map fun p => .jcc c p.1
    else if op2 >>> 4 = 9 then
      (Cond.ofCode op2).bind fun c => (parseModRMReg rest).map fun p => .setcc c p.2.1
    else none

/-- Parses an instruction leniently, ignoring the bits that the canonical form fixes. -/
def parse : List UInt8 → Option Instr
  | [] => none
  | op :: rest =>
    if op = 0x0F then parse0F rest
    else if op = 0x66 then
      match rest with
      | 0x89 :: rest' => (parseModRMMem rest').map fun p => .store16 p.2 (Reg.ofBits p.1)
      | _ => none
    else if op = 0x89 then
      match parseModRM rest with
      | some (reg, .reg d, _) => some (.movRR d (Reg.ofBits reg))
      | some (reg, .mem m, _) => some (.store m (Reg.ofBits reg))
      | none => none
    else if op = 0x88 then (parseModRMMem rest).map fun p => .store8 p.2 (Reg.ofBits p.1)
    else if op = 0x8B then (parseModRMMem rest).map fun p => .load (Reg.ofBits p.1) p.2
    else if op = 0x8D then (parseModRMMem rest).map fun p => .lea (Reg.ofBits p.1) p.2
    else if op = 0x81 then
      (parseModRMReg rest).bind fun p =>
        (get32 p.2.2).map fun q => .aluRI (Alu.ofDigit p.1) p.2.1 q.1
    else if op = 0x69 then
      (parseModRMReg rest).bind fun p =>
        (get32 p.2.2).map fun q => .imulI (Reg.ofBits p.1) p.2.1 q.1
    else if op = 0xF7 then
      match parseModRMReg rest with
      | some (4, s, _) => some (.mul s)
      | some (6, s, _) => some (.div s)
      | _ => none
    else if op = 0xC1 then
      match parseModRMReg rest with
      | some (dg, d, k :: _) => (Shift.ofDigit dg).map fun sh => .shiftI sh d k
      | _ => none
    else if op = 0xD3 then
      (parseModRMReg rest).bind fun p => (Shift.ofDigit p.1).map fun sh => .shiftCL sh p.2.1
    else if op >>> 3 = 0x17 then (get32 rest).map fun p => .movRI (Reg.ofBits op) p.1
    else if op >>> 3 = 0x0A then some (.push (Reg.ofBits op))
    else if op >>> 3 = 0x0B then some (.pop (Reg.ofBits op))
    else if op >>> 4 = 7 then
      (Cond.ofCode op).bind fun c =>
        match rest with
        | b :: _ => some (.jcc8 c b)
        | [] => none
    else if op = 0xE9 then (get32 rest).map fun p => .jmp p.1
    else if op = 0xEB then
      match rest with
      | b :: _ => some (.jmp8 b)
      | [] => none
    else if op = 0xE8 then (get32 rest).map fun p => .call p.1
    else if op = 0xC3 then some .ret
    else if op = 0xCD then some .int80
    else if op &&& 0xC7 = 1 then
      (parseModRMReg rest).map fun p => .aluRR (Alu.ofDigit (op >>> 3)) p.2.1 (Reg.ofBits p.1)
    else if op &&& 0xC7 = 3 then
      (parseModRMMem rest).map fun p => .aluRM (Alu.ofDigit (op >>> 3)) (Reg.ofBits p.1) p.2
    else none

/-- The decoder, which returns the instruction at the start of `bs` and its length and accepts
only its canonical encoding. -/
def decode (bs : List UInt8) : Option (Instr × Nat) :=
  match parse bs with
  | some i => if bs.take (encode i).length = encode i then some (i, (encode i).length) else none
  | none => none

end Millipede.X86
