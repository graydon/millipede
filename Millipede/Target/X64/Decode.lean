module

public import Millipede.Target.X64.Encode

/-!
# The x86-64 decoder

The decoder reads one machine instruction from the front of a list of bytes. It accepts exactly
the forms the encoder in `Millipede.Target.X64.Encode` produces, and it refuses every other byte
sequence, so the semantics in `Millipede.Target.X64.Sem` is stuck on an instruction outside the
subset. `Millipede.Target.X64.RoundTrip` proves that decoding the bytes of an encoded instruction
gives the instruction back.

The decoder works on the numbers of the bytes. It reads the prefixes, then the opcode, then the
operand bytes the opcode calls for. Two instructions of the subset take two machine instructions,
`div`, which clears `edx` first, and `setcc`, which zero-extends the byte it sets, and the
decoder reads each pair as one. Of the forms that address memory relative to `rip`, the decoder
reads only `lea`.
-/

@[expose] public section

namespace Millipede.X64

/-- A value read from the front of a list of bytes, and the bytes after it. This is data. -/
structure Parsed (α : Type) where
  /-- the value read -/
  value : α
  /-- the bytes that follow it -/
  rest : List UInt8

/-- The register with a number from 0 to 15. -/
def Reg.ofNum : Nat → Reg
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx | 4 => .rsp | 5 => .rbp | 6 => .rsi
  | 7 => .rdi | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13
  | 14 => .r14 | _ => .r15

/-- The condition with a number, among those of the subset. -/
def Cond.ofCode : Nat → Option Cond
  | 2 => some .b | 3 => some .ae | 4 => some .e | 5 => some .ne | 6 => some .be | 7 => some .a
  | _ => none

/-- The operation of the subset that a reg field selects in the immediate forms. -/
def AluOp.ofExt : Nat → Option AluOp
  | 0 => some .add | 1 => some .or | 4 => some .and | 5 => some .sub | 6 => some .xor
  | 7 => some .cmp | _ => none

/-- The operation of the subset with an `op r/m64, r64` opcode. -/
def AluOp.ofOpcodeRM : Nat → Option AluOp
  | 0x01 => some .add | 0x09 => some .or | 0x21 => some .and | 0x29 => some .sub
  | 0x31 => some .xor | 0x39 => some .cmp | _ => none

/-- The shift that a reg field selects in the shift group. -/
def ShiftOp.ofExt : Nat → Option ShiftOp
  | 4 => some .shl | 5 => some .shr | _ => none

/-- The little-endian number in the first `count` bytes. -/
def readLE : Nat → List UInt8 → Option (Parsed Nat)
  | 0, bytes => some { value := 0, rest := bytes }
  | _ + 1, [] => none
  | count + 1, byte :: bytes =>
    (readLE count bytes).map fun high => { high with value := byte.toNat + 256 * high.value }

/-- The two's complement number in the first `count` bytes. -/
def readSigned (count : Nat) (bytes : List UInt8) : Option (Parsed Int) :=
  (readLE count bytes).map fun raw =>
    { raw with value :=
        if raw.value < 2 ^ (8 * count - 1) then (raw.value : Int)
        else (raw.value : Int) - (2 ^ (8 * count) : Int) }

/-- The bits of a REX prefix: W, R, X and B. A missing prefix has all four clear. This is data. -/
structure Rex where
  /-- whether a REX prefix is present -/
  present : Bool
  /-- REX.W -/
  w : Nat
  /-- REX.R -/
  r : Nat
  /-- REX.X -/
  x : Nat
  /-- REX.B -/
  b : Nat

/-- The prefix bytes: an optional `0x66`, then an optional REX. -/
structure Prefixes where
  /-- whether `0x66` is present -/
  opsize : Bool
  /-- the REX bits -/
  rex : Rex

/-- An operand that a ModRM byte names: a register or memory. -/
inductive Operand where
  | reg (reg : Reg)
  | mem (mem : Mem)

/-- The fields of a ModRM byte with the operand it names. This is data. -/
structure ModRM where
  /-- the reg field, with REX.R as its high bit -/
  reg : Nat
  /-- the reg field without REX.R, which some opcodes use to select an operation -/
  ext : Nat
  /-- the operand of the rm field -/
  operand : Operand

/-- Read the REX prefix, if the first byte is one. -/
def readRex : List UInt8 → Parsed Rex
  | byte :: rest =>
    if byte.toNat / 16 = 4 then
      { value := { present := true, w := byte.toNat / 8 % 2, r := byte.toNat / 4 % 2,
                   x := byte.toNat / 2 % 2, b := byte.toNat % 2 }, rest }
    else { value := { present := false, w := 0, r := 0, x := 0, b := 0 }, rest := byte :: rest }
  | [] => { value := { present := false, w := 0, r := 0, x := 0, b := 0 }, rest := [] }

/-- Read the prefixes. -/
def readPrefixes : List UInt8 → Parsed Prefixes
  | byte :: rest =>
    if byte.toNat = 0x66 then
      let rex := readRex rest
      { value := { opsize := true, rex := rex.value }, rest := rex.rest }
    else
      let rex := readRex (byte :: rest)
      { value := { opsize := false, rex := rex.value }, rest := rex.rest }
  | [] => { value := { opsize := false, rex := readRex [] |>.value }, rest := [] }

/-- Read a ModRM byte and the SIB byte and displacement that follow it. The subset uses no
index register, so a SIB byte must be `0x24`, and RIP-relative addressing is refused. -/
def readModRM (rex : Rex) : List UInt8 → Option (Parsed ModRM)
  | [] => none
  | byte :: rest =>
    let mode := byte.toNat / 64
    let ext := byte.toNat / 8 % 8
    let rm := byte.toNat % 8
    let reg := 8 * rex.r + ext
    let base : Reg := Reg.ofNum (8 * rex.b + rm)
    if mode = 3 then
      some { value := { reg, ext, operand := .reg base }, rest }
    else
      let afterSib : Option (List UInt8) :=
        if rm = 4 then
          match rest with
          | sib :: tail => if sib.toNat = 0x24 then some tail else none
          | [] => none
        else some rest
      afterSib.bind fun tail =>
        if mode = 0 then
          if rm = 5 then none
          else some { value := { reg, ext, operand := .mem { base, disp := 0 } }, rest := tail }
        else
          (readSigned (if mode = 1 then 1 else 4) tail).map fun disp =>
            { value := { reg, ext, operand := .mem { base, disp := disp.value } },
              rest := disp.rest }

/-- A plain instruction followed by the bytes after it. -/
def plainAt (instr : Instr) (rest : List UInt8) : Option (Parsed MachInstr) :=
  some { value := .plain instr, rest }

/-- The opcode of an instruction with a ModRM byte: one byte, after the escape byte `0x0F` when
`twoByte` holds. This is data the decoder reads. -/
structure Opcode where
  /-- whether the escape byte `0x0F` came first -/
  twoByte : Bool
  /-- the opcode byte, after the escape byte if there is one -/
  byte : Nat

/-- Decode an instruction of the subset with a ModRM byte in register-direct mode, whose rm field
names `dst`, from its opcode and its parsed ModRM byte with the bytes after it. -/
def decodeRegForm (rex : Rex) (opcode : Opcode) (modrm : Parsed ModRM) (dst : Reg) :
    Option (Parsed MachInstr) :=
  let op := opcode.byte
  let rest := modrm.rest
  let modrm := modrm.value
  if opcode.twoByte then
    if op = 0xAF && rex.w = 1 then plainAt (.imulRR (Reg.ofNum modrm.reg) dst) rest else none
  else if rex.w != 1 then none
  else if op = 0x89 then plainAt (.movRR dst (Reg.ofNum modrm.reg)) rest
  else if op = 0x85 then plainAt (.testRR dst (Reg.ofNum modrm.reg)) rest
  else if op = 0xC7 then
    if modrm.reg = 0 then
      (readSigned 4 rest).bind fun imm =>
        plainAt (.movRI dst (imm.value % (2 ^ 64 : Int)).toNat) imm.rest
    else none
  else if op = 0x83 || op = 0x81 then
    if rex.r = 0 then
      (AluOp.ofExt modrm.ext).bind fun aluOp =>
        (readSigned (if op = 0x83 then 1 else 4) rest).bind fun imm =>
          plainAt (.aluRI aluOp dst imm.value) imm.rest
    else none
  else if op = 0xD3 || op = 0xD1 || op = 0xC1 then
    if rex.r = 0 then
      (ShiftOp.ofExt modrm.ext).bind fun shiftOp =>
        if op = 0xD3 then plainAt (.shiftCL shiftOp dst) rest
        else if op = 0xD1 then plainAt (.shiftI shiftOp dst 1) rest
        else (readLE 1 rest).bind fun amount => plainAt (.shiftI shiftOp dst amount.value) amount.rest
    else none
  else if op = 0xF7 then
    if rex.r = 0 && modrm.ext = 2 then plainAt (.notR dst) rest else none
  else
    (AluOp.ofOpcodeRM op).bind fun aluOp => plainAt (.aluRR aluOp dst (Reg.ofNum modrm.reg)) rest

/-- Decode an instruction of the subset with the memory operand `mem`, from its opcode and its
parsed ModRM byte with the bytes after it. -/
def decodeMemForm (pre : Prefixes) (opcode : Opcode) (modrm : Parsed ModRM) (mem : Mem) :
    Option (Parsed MachInstr) :=
  let op := opcode.byte
  let rest := modrm.rest
  let reg : Reg := Reg.ofNum modrm.value.reg
  let w := pre.rex.w
  if opcode.twoByte then
    if pre.opsize || w != 0 then none
    else if op = 0xB7 then plainAt (.load16 reg mem) rest
    else if op = 0xB6 then plainAt (.load8 reg mem) rest
    else none
  else if pre.opsize then
    if op = 0x89 && w = 0 then plainAt (.store16 mem reg) rest else none
  else if op = 0x8B then plainAt (if w = 1 then .load64 reg mem else .load32 reg mem) rest
  else if op = 0x89 then plainAt (if w = 1 then .store64 mem reg else .store32 mem reg) rest
  else if op = 0x8D && w = 1 then plainAt (.lea reg mem) rest
  else if op = 0x88 && w = 0 then
    if reg.byteNeedsRex && !pre.rex.present then none else plainAt (.store8 mem reg) rest
  else none

/-- Decode the second half of `setcc`, `movzx dst32, dst8`, and give `setcc` when it names the
register the first half set. -/
def decodeSetccTail (c : Cond) (dst : Reg) (bytes : List UInt8) : Option (Parsed MachInstr) :=
  let pre := readPrefixes bytes
  match pre.rest with
  | op1 :: op2 :: tail =>
    if op1.toNat != 0x0F || op2.toNat != 0xB6 then none
    else if pre.value.opsize || pre.value.rex.w != 0 || pre.value.rex.x != 0 then none
    else if dst.byteNeedsRex && !pre.value.rex.present then none
    else (readModRM pre.value.rex tail).bind fun modrm =>
      match modrm.value.operand with
      | .reg src => if src = dst && modrm.value.reg = dst.num then plainAt (.setcc c dst) modrm.rest
                    else none
      | .mem _ => none
  | _ => none

/-- Whether the bytes start with a ModRM byte that names `[rip + disp32]`: mode 0 and rm 5. -/
def isRipModRM : List UInt8 → Bool
  | modrm :: _ => modrm.toNat / 64 = 0 && modrm.toNat % 8 = 5
  | [] => false

/-- Decode the instruction after the prefixes. -/
def decodeOpcode (pre : Prefixes) : List UInt8 → Option (Parsed MachInstr)
  | [] => none
  | opByte :: rest =>
    let op := opByte.toNat
    let rex := pre.rex
    let regLow : Reg := Reg.ofNum (8 * rex.b + op % 8)
    if pre.opsize && op != 0x89 then none
    else if rex.x != 0 then none
    else if op / 8 = 0x50 / 8 then
      if rex.w = 0 && rex.r = 0 then plainAt (.push regLow) rest else none
    else if op / 8 = 0x58 / 8 then
      if rex.w = 0 && rex.r = 0 then plainAt (.pop regLow) rest else none
    else if op / 8 = 0xB8 / 8 then
      if rex.r != 0 then none
      else (readLE (if rex.w = 1 then 8 else 4) rest).bind fun imm =>
        plainAt (.movRI regLow imm.value) imm.rest
    else if op / 16 = 0x70 / 16 then
      if rex.present then none
      else (Cond.ofCode (op % 16)).bind fun c =>
        (readSigned 1 rest).map fun disp => { value := .jccRel c (disp.value + 2), rest := disp.rest }
    else if op < 0x40 && op % 8 = 5 then
      -- `op rax, imm32`, the short form for `rax`
      if rex.present && rex.w = 1 && rex.r = 0 && rex.b = 0 then
        (AluOp.ofExt (op / 8)).bind fun aluOp =>
          (readSigned 4 rest).bind fun imm => plainAt (.aluRI aluOp .rax imm.value) imm.rest
      else none
    else if op = 0xC3 then if rex.present then none else plainAt .ret rest
    else if op = 0xE8 then
      if rex.present then none
      else (readSigned 4 rest).map fun disp => { value := .callRel (disp.value + 5), rest := disp.rest }
    else if op = 0xE9 then
      if rex.present then none
      else (readSigned 4 rest).map fun disp => { value := .jmpRel (disp.value + 5), rest := disp.rest }
    else if op = 0xEB then
      if rex.present then none
      else (readSigned 1 rest).map fun disp => { value := .jmpRel (disp.value + 2), rest := disp.rest }
    else if op = 0x0F then
      match rest with
      | [] => none
      | op2Byte :: tail =>
        let op2 := op2Byte.toNat
        if op2 = 0x05 then if rex.present then none else plainAt .syscall tail
        else if op2 / 16 = 0x80 / 16 then
          if rex.present then none
          else (Cond.ofCode (op2 % 16)).bind fun c =>
            (readSigned 4 tail).map fun disp =>
              { value := .jccRel c (disp.value + 6), rest := disp.rest }
        else if op2 / 16 = 0x90 / 16 then
          if rex.w != 0 then none
          else (Cond.ofCode (op2 % 16)).bind fun c =>
            (readModRM rex tail).bind fun modrm =>
              match modrm.value.operand with
              | .reg dst =>
                if modrm.value.reg != 0 then none
                else if dst.byteNeedsRex && !rex.present then none
                else decodeSetccTail c dst modrm.rest
              | .mem _ => none
        else
          (readModRM rex tail).bind fun modrm =>
            match modrm.value.operand with
            | .reg dst => decodeRegForm rex { twoByte := true, byte := op2 } modrm dst
            | .mem mem => decodeMemForm pre { twoByte := true, byte := op2 } modrm mem
    else if op = 0x8D && isRipModRM rest then
      match rest with
      | modrm :: tail =>
        if rex.w = 1 && rex.b = 0 then
          (readSigned 4 tail).map fun disp =>
            { value := .leaRel (Reg.ofNum (8 * rex.r + modrm.toNat / 8 % 8))
                (disp.value + leaRelLength),
              rest := disp.rest }
        else none
      | [] => none
    else
      (readModRM rex rest).bind fun modrm =>
        match modrm.value.operand with
        | .reg dst => decodeRegForm rex { twoByte := false, byte := op } modrm dst
        | .mem mem => decodeMemForm pre { twoByte := false, byte := op } modrm mem

/-- Decode `div src` after its leading `xor edx, edx`. -/
def decodeDivTail (bytes : List UInt8) : Option (Parsed MachInstr) :=
  let pre := readPrefixes bytes
  match pre.rest with
  | op :: tail =>
    if op.toNat != 0xF7 then none
    else if pre.value.opsize || pre.value.rex.w != 1 || pre.value.rex.r != 0 ||
        pre.value.rex.x != 0 then none
    else (readModRM pre.value.rex tail).bind fun modrm =>
      match modrm.value.operand with
      | .reg src => if modrm.value.ext = 6 then plainAt (.div src) modrm.rest else none
      | .mem _ => none
  | _ => none

/-- Decode one instruction from the front of `bytes`, giving it and the bytes after it. -/
def decodeParsed (bytes : List UInt8) : Option (Parsed MachInstr) :=
  match bytes with
  | first :: second :: rest =>
    if first.toNat = 0x31 && second.toNat = 0xD2 then decodeDivTail rest
    else decodeOpcode (readPrefixes bytes).value (readPrefixes bytes).rest
  | _ => decodeOpcode (readPrefixes bytes).value (readPrefixes bytes).rest

/-- The longest x86-64 instruction, in bytes. -/
def maxInstrLength : Nat := 15

/-- A decoded instruction and the number of bytes it takes. This is data. -/
structure Decoded where
  /-- the instruction -/
  instr : MachInstr
  /-- its length in bytes -/
  length : Nat
  deriving DecidableEq, Repr

/-- Decode one instruction from the front of `bytes`, giving it and its length. -/
def decode (bytes : List UInt8) : Option Decoded :=
  (decodeParsed bytes).map fun parsed =>
    { instr := parsed.value, length := bytes.length - parsed.rest.length }

end Millipede.X64
