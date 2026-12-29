module

public import Millipede.Target.X64.Instr

/-!
# The x86-64 encoder

The encoder gives the bytes of one machine instruction, `MachInstr`, choosing the shortest form of
each immediate, displacement and jump offset. `encode` refuses a label, a symbolic jump or call,
and a number that no form can hold, so every instruction it accepts has exactly one encoding.
-/

namespace Millipede.X64

/-- A machine instruction: a plain instruction, never a label, jump, call or `leaSym`, or a jump,
call or address computation to an offset from the instruction's first byte. -/
public inductive MachInstr where
  /-- an instruction other than a label, jump or call -/
  | plain (instr : Instr)
  /-- `jmp` to the instruction's own address plus `offset` -/
  | jmpRel (offset : Int)
  /-- `jcc` to the instruction's own address plus `offset` -/
  | jccRel (cond : Cond) (offset : Int)
  /-- `call` to the instruction's own address plus `offset` -/
  | callRel (offset : Int)
  /-- `lea dst, [rip + disp]`, the instruction's own address plus `offset` -/
  | leaRel (dst : Reg) (offset : Int)
  deriving DecidableEq, Repr, Inhabited

/-- Whether an integer fits a two's complement field of `bits` bits. -/
@[expose]
public def fitsSigned (bits : Nat) (value : Int) : Bool :=
  -(2 ^ (bits - 1) : Int) ≤ value && value < (2 ^ (bits - 1) : Int)

/-- The low `count` bytes of a number, least significant first. -/
@[expose]
public def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | count + 1, value => UInt8.ofNat value :: leBytes count (value / 256)

/-- The two's complement bytes of an integer in a field of `count` bytes. -/
@[expose]
public def leSigned (count : Nat) (value : Int) : List UInt8 :=
  leBytes count (value % (2 ^ (8 * count) : Int)).toNat

/-- The register's high bit, which a REX prefix carries. -/
@[expose]
public def Reg.hi (reg : Reg) : Nat :=
  reg.num / 8

/-- The register's low three bits, which the ModRM byte or the opcode carries. -/
@[expose]
public def Reg.lo (reg : Reg) : Nat :=
  reg.num % 8

/-- Whether a register's low byte needs a REX prefix to be named, which holds for `spl`, `bpl`,
`sil` and `dil`, because without one their numbers name `ah`, `ch`, `dh` and `bh`. -/
@[expose]
public def Reg.byteNeedsRex (reg : Reg) : Bool :=
  4 ≤ reg.num && reg.num < 8

/-- The prefix bytes before the opcode: `0x66` when the operand is 16 bits, then a REX prefix
when any of its bits is set or `force` asks for one. -/
public structure Prefix where
  /-- whether the `0x66` operand-size prefix is present -/
  opsize : Bool := false
  /-- REX.W, a 64-bit operand -/
  w : Nat := 0
  /-- REX.R, the high bit of the ModRM reg field -/
  r : Nat := 0
  /-- REX.X, the high bit of the SIB index -/
  x : Nat := 0
  /-- REX.B, the high bit of the ModRM rm field, the SIB base or the opcode register -/
  b : Nat := 0
  /-- whether a REX prefix is emitted even when its bits are clear -/
  force : Bool := false

/-- The bytes of a prefix. -/
@[expose]
public def Prefix.bytes (pre : Prefix) : List UInt8 :=
  (if pre.opsize then [0x66] else []) ++
    (if pre.force || pre.w + pre.r + pre.x + pre.b != 0 then
      [UInt8.ofNat (0x40 + 8 * pre.w + 4 * pre.r + 2 * pre.x + pre.b)]
    else [])

/-- A ModRM byte from its three fields. -/
@[expose]
public def modrm (mode reg rm : Nat) : UInt8 :=
  UInt8.ofNat (64 * mode + 8 * reg + rm)

/-- The SIB byte that a base of `rsp` or `r12` needs, which names the base with no index. -/
@[expose]
public def sibBytes (base : Reg) : List UInt8 :=
  if base.lo = 4 then [0x24] else []

/-- The ModRM rm field of a memory operand: 4, which announces a SIB byte, for an indexed operand,
and the base's low bits otherwise. -/
@[expose]
public def Mem.rm (mem : Mem) : Nat :=
  if mem.index.isSome then 4 else mem.base.lo

/-- The SIB byte of a memory operand, if it has one: the scale, the index's low bits and the
base's low bits for an indexed operand, and `sibBytes` otherwise. -/
@[expose]
public def Mem.sib (mem : Mem) : List UInt8 :=
  match mem.index with
  | none => sibBytes mem.base
  | some (index, scale) => [UInt8.ofNat (64 * scale + 8 * index.lo + mem.base.lo)]

/-- The high bit of a memory operand's index, which REX.X carries, or 0 without an index. -/
@[expose]
public def Mem.indexHi (mem : Mem) : Nat :=
  match mem.index with
  | none => 0
  | some (index, _) => index.hi

/-- Whether a memory operand's index can be encoded: it is not `rsp`, whose SIB field means no
index, and its scale is 1, 2, 4 or 8. -/
@[expose]
public def Mem.indexOk (mem : Mem) : Bool :=
  match mem.index with
  | none => true
  | some (index, scale) => index != .rsp && scale < 4

/-- The bytes from the ModRM byte on that name the memory operand with `reg` in the reg field,
using the shortest displacement. An index, or a base of `rsp` or `r12`, needs a SIB byte, and a
base of `rbp` or `r13` always takes a displacement, because the shorter forms mean something
else. -/
@[expose]
public def memBytes (reg : Nat) (mem : Mem) : Option (List UInt8) :=
  if !mem.indexOk then none
  else
    if mem.disp = 0 && mem.base.lo != 5 then some (modrm 0 reg mem.rm :: mem.sib)
    else
      if fitsSigned 8 mem.disp then some (modrm 1 reg mem.rm :: mem.sib ++ leSigned 1 mem.disp)
      else
        if fitsSigned 32 mem.disp then some (modrm 2 reg mem.rm :: mem.sib ++ leSigned 4 mem.disp)
        else none

/-- An instruction with a register operand in the rm field: prefix, opcode, then a ModRM byte in
register-direct mode with the low bits `reg` in its reg field. The prefix `pre` gives REX.W, the
forcing of a REX prefix and in REX.R the high bit of the reg field; REX.B comes from `rm`. -/
@[expose]
public def regForm (pre : Prefix) (opcode : List UInt8) (reg : Nat) (rm : Reg) : List UInt8 :=
  Prefix.bytes { pre with b := rm.hi } ++ opcode ++ [modrm 3 reg rm.lo]

/-- An instruction with a memory operand: prefix, opcode, then the operand's bytes. -/
@[expose]
public def memForm (pre : Prefix) (opcode : List UInt8) (reg : Reg) (mem : Mem) :
    Option (List UInt8) :=
  (memBytes reg.lo mem).map fun tail =>
    Prefix.bytes
        { pre with
          r := reg.hi, x := mem.indexHi, b := mem.base.hi } ++
      opcode ++
      tail

/-- The opcode of `op r/m64, r64`. -/
@[expose]
public def AluOp.opcodeRM : AluOp → UInt8
  | .add => 0x01
  | .or => 0x09
  | .and => 0x21
  | .sub => 0x29
  | .xor => 0x31
  | .cmp => 0x39

/-- The ModRM reg field that selects the operation in the immediate forms `0x81` and `0x83`. -/
@[expose]
public def AluOp.ext : AluOp → Nat
  | .add => 0
  | .or => 1
  | .and => 4
  | .sub => 5
  | .xor => 6
  | .cmp => 7

/-- The ModRM reg field that selects the shift in the shift group. -/
@[expose]
public def ShiftOp.ext : ShiftOp → Nat
  | .shl => 4
  | .shr => 5
  | .sar => 7

/-- The condition's number, the low four bits of `jcc` and `setcc`. -/
@[expose]
public def Cond.code : Cond → Nat
  | .b => 2
  | .ae => 3
  | .e => 4
  | .ne => 5
  | .be => 6
  | .a => 7
  | .l => 12
  | .le => 14

/-- The bytes of `mov dst, imm`. An immediate below `2^32` uses the 32-bit move, which
zero-extends; one whose 64-bit value is a sign-extended 32-bit number uses `mov r/m64, imm32`;
any other immediate below `2^64` uses `movabs`. -/
@[expose]
public def encodeMovImm (dst : Reg) (imm : Nat) : Option (List UInt8) :=
  if imm < 2 ^ 32 then
    some (Prefix.bytes { b := dst.hi } ++ [UInt8.ofNat (0xB8 + dst.lo)] ++ leBytes 4 imm)
  else
    if 2 ^ 64 - 2 ^ 31 ≤ imm && imm < 2 ^ 64 then
      some (regForm { w := 1 } [0xC7] 0 dst ++ leBytes 4 imm)
    else
      if imm < 2 ^ 64 then
        some
          (Prefix.bytes { w := 1, b := dst.hi } ++ [UInt8.ofNat (0xB8 + dst.lo)] ++ leBytes 8 imm)
      else none

/-- The bytes of `op dst, imm`, with an 8-bit immediate when it fits, and otherwise the short
form for `rax` or a 32-bit immediate. -/
@[expose]
public def encodeAluImm (op : AluOp) (dst : Reg) (imm : Int) : Option (List UInt8) :=
  if fitsSigned 8 imm then some (regForm { w := 1 } [0x83] op.ext dst ++ leSigned 1 imm)
  else
    if fitsSigned 32 imm then
      if dst = .rax then some ([0x48, UInt8.ofNat (8 * op.ext + 5)] ++ leSigned 4 imm)
      else some (regForm { w := 1 } [0x81] op.ext dst ++ leSigned 4 imm)
    else none

/-- A plain instruction's bytes, or `none` for a label, symbolic jump or call, or bad operand. -/
@[expose]
public def encodeInstr : Instr → Option (List UInt8)
  | .movRR dst src => some (regForm { w := 1, r := src.hi } [0x89] src.lo dst)
  | .movRR32 dst src => some (regForm { r := src.hi } [0x89] src.lo dst)
  | .movRI dst imm => encodeMovImm dst imm
  | .load64 dst src => memForm { w := 1 } [0x8B] dst src
  | .load32 dst src => memForm {} [0x8B] dst src
  | .load16 dst src => memForm {} [0x0F, 0xB7] dst src
  | .load8 dst src => memForm {} [0x0F, 0xB6] dst src
  | .store64 dst src => memForm { w := 1 } [0x89] src dst
  | .store32 dst src => memForm {} [0x89] src dst
  | .store16 dst src => memForm { opsize := true } [0x89] src dst
  | .store8 dst src => memForm { force := src.byteNeedsRex } [0x88] src dst
  | .lea dst src => memForm { w := 1 } [0x8D] dst src
  | .aluRR op dst src => some (regForm { w := 1, r := src.hi } [op.opcodeRM] src.lo dst)
  | .aluRI op dst imm => encodeAluImm op dst imm
  | .imulRR dst src => some (regForm { w := 1, r := dst.hi } [0x0F, 0xAF] dst.lo src)
  | .div src => some ([0x31, 0xD2] ++ regForm { w := 1 } [0xF7] 6 src)
  | .idiv src => some ([0x48, 0x99] ++ regForm { w := 1 } [0xF7] 7 src)
  | .mulR src => some (regForm { w := 1 } [0xF7] 4 src)
  | .shiftCL op dst => some (regForm { w := 1 } [0xD3] op.ext dst)
  | .shiftI op dst amount =>
    if amount = 1 then some (regForm { w := 1 } [0xD1] op.ext dst)
    else
      if amount < 64 then some (regForm { w := 1 } [0xC1] op.ext dst ++ [UInt8.ofNat amount])
      else none
  | .rotl32CL dst => some (regForm {} [0xD3] 0 dst)
  | .rotl32I dst amount =>
    if amount = 1 then some (regForm {} [0xD1] 0 dst)
    else
      if 0 < amount && amount < 32 then some (regForm {} [0xC1] 0 dst ++ [UInt8.ofNat amount])
      else none
  | .notR dst => some (regForm { w := 1 } [0xF7] 2 dst)
  | .setcc c dst =>
    some
      (regForm { force := dst.byteNeedsRex } [0x0F, UInt8.ofNat (0x90 + c.code)] 0 dst ++
        regForm { r := dst.hi, force := dst.byteNeedsRex } [0x0F, 0xB6] dst.lo dst)
  | .testRR a b => some (regForm { w := 1, r := b.hi } [0x85] b.lo a)
  | .push src => some (Prefix.bytes { b := src.hi } ++ [UInt8.ofNat (0x50 + src.lo)])
  | .pop dst => some (Prefix.bytes { b := dst.hi } ++ [UInt8.ofNat (0x58 + dst.lo)])
  | .label _ => none
  | .jmp _ => none
  | .jcc _ _ => none
  | .call _ => none
  | .leaSym _ _ _ => none
  | .ret => some [0xC3]
  | .syscall => some [0x0F, 0x05]

/-- The bytes of `lea dst, [rip + disp]` before its displacement: REX.W, the opcode, and a ModRM
byte with mode 0 and rm 5, which names `rip`. -/
@[expose]
public def leaRelPrefix (dst : Reg) : List UInt8 :=
  Prefix.bytes { w := 1, r := dst.hi } ++ [0x8D, modrm 0 dst.lo 5]

/-- The length of `lea dst, [rip + disp]`, whose displacement is always four bytes. -/
@[expose]
public def leaRelLength : Nat :=
  7

/-- Whether a jump at offset `offset` from its own address fits the two-byte form. -/
@[expose]
public def shortJumpFits (offset : Int) : Bool :=
  fitsSigned 8 (offset - 2)

/-- The bytes of a machine instruction, or `none` when it has no encoding. A jump takes the
two-byte form when its target is in reach and the long form otherwise; its field holds the
offset from the end of the instruction, as the processor reads it. -/
@[expose]
public def encode : MachInstr → Option (List UInt8)
  | .plain instr => encodeInstr instr
  | .jmpRel offset =>
    if shortJumpFits offset then some (0xEB :: leSigned 1 (offset - 2))
    else if fitsSigned 32 (offset - 5) then some (0xE9 :: leSigned 4 (offset - 5)) else none
  | .jccRel c offset =>
    if shortJumpFits offset then some (UInt8.ofNat (0x70 + c.code) :: leSigned 1 (offset - 2))
    else
      if fitsSigned 32 (offset - 6) then
        some ([0x0F, UInt8.ofNat (0x80 + c.code)] ++ leSigned 4 (offset - 6))
      else none
  | .callRel offset =>
    if fitsSigned 32 (offset - 5) then some (0xE8 :: leSigned 4 (offset - 5)) else none
  | .leaRel dst offset =>
    if fitsSigned 32 (offset - leaRelLength) then
      some (leaRelPrefix dst ++ leSigned 4 (offset - leaRelLength))
    else none

end Millipede.X64
