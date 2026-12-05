module

@[expose] public section

/-!
# The modelled RV64 instruction subset

The subset holds what instruction selection needs: the RV64I base integer instructions that
compute, load, store, branch and call, the `addiw` that builds 32-bit constants, the M extension's
multiplication and division, and `ecall`. Every instruction is one 32-bit word, since the
compressed extension C is left out.

The constructors, their assembly and the operations they cover are the following:

| constructor | assembly |
|---|---|
| `lui d imm` | `lui d, imm` |
| `auipc d imm` | `auipc d, imm` |
| `opImm op d s imm` | `addi/slti/sltiu/xori/ori/andi d, s, imm` |
| `shImm op d s sh` | `slli/srli/srai d, s, sh` |
| `addiw d s imm` | `addiw d, s, imm` |
| `op op d s t` | `add/sub/sll/slt/sltu/xor/srl/sra/or/and d, s, t` |
| `mop op d s t` | `mul/mulh/mulhsu/mulhu/div/divu/rem/remu d, s, t` |
| `load w u d s imm` | `lb/lh/lw/ld/lbu/lhu/lwu d, imm(s)` |
| `store w t s imm` | `sb/sh/sw/sd t, imm(s)` |
| `jal d imm` | `jal d, pc + 2 imm` |
| `jalr d s imm` | `jalr d, imm(s)` |
| `branch c s t imm` | `beq/bne/blt/bge/bltu/bgeu s, t, pc + 2 imm` |
| `ecall` | `ecall` |

A register field is a 5-bit number. Register `x0` reads as zero and ignores writes, `x1` is the
return address `ra` by convention and `x2` the stack pointer `sp`, which the hardware treats like
any other register. Immediates are stored at their encoded width. The 12-bit field of a branch and
the 20-bit field of `jal` hold the offset divided by 2, as the encoding does, so a target is
always an even distance away. Every instruction is encodable except `ldu`, a doubleword load
marked unsigned, which the architecture does not have.
-/

namespace Millipede.RV64

/-- A register field, which names `x0` to `x31`. -/
abbrev Reg := BitVec 5

namespace Reg
/-- The zero register `x0`. -/
def zero : Reg := 0
/-- The return address `ra`, which is `x1`. -/
def ra : Reg := 1
/-- The stack pointer `sp`, which is `x2`. -/
def sp : Reg := 2
/-- The first argument and result register `a0`, which is `x10`. -/
def a0 : Reg := 10
/-- The system-call number register `a7`, which is `x17`. -/
def a7 : Reg := 17
end Reg

/-- The register-register operations of the base set. -/
inductive AluOp
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
deriving DecidableEq, Repr, Inhabited

/-- The operations of the M extension. -/
inductive MulOp
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
deriving DecidableEq, Repr, Inhabited

/-- The register-immediate operations other than the shifts. -/
inductive ImmOp
  | addi | slti | sltiu | xori | ori | andi
deriving DecidableEq, Repr, Inhabited

/-- The shifts by an immediate amount. -/
inductive ShOp
  | slli | srli | srai
deriving DecidableEq, Repr, Inhabited

/-- The conditions of the conditional branches. -/
inductive BrCond
  | beq | bne | blt | bge | bltu | bgeu
deriving DecidableEq, Repr, Inhabited

/-- The access widths of 1, 2, 4 and 8 bytes. -/
inductive Width
  | b | h | w | d
deriving DecidableEq, Repr, Inhabited

/-- The bytes an access of this width covers. -/
def Width.bytes : Width → Nat
  | .b => 1 | .h => 2 | .w => 4 | .d => 8

/-- The modelled RV64 instructions. -/
inductive Instr
  | lui (d : Reg) (imm : BitVec 20)
  | auipc (d : Reg) (imm : BitVec 20)
  | opImm (op : ImmOp) (d s : Reg) (imm : BitVec 12)
  | shImm (op : ShOp) (d s : Reg) (sh : BitVec 6)
  | addiw (d s : Reg) (imm : BitVec 12)
  | op (op : AluOp) (d s t : Reg)
  | mop (op : MulOp) (d s t : Reg)
  | load (wd : Width) (unsigned : Bool) (d s : Reg) (imm : BitVec 12)
  | store (wd : Width) (t s : Reg) (imm : BitVec 12)
  | jal (d : Reg) (imm : BitVec 20)
  | jalr (d s : Reg) (imm : BitVec 12)
  | branch (c : BrCond) (s t : Reg) (imm : BitVec 12)
  | ecall
deriving DecidableEq, Repr, Inhabited

/-- Whether an instruction is encodable, which fails only for `ldu`. -/
def Instr.valid : Instr → Bool
  | .load .d true .. => false
  | _ => true

end Millipede.RV64
