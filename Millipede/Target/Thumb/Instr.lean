module

@[expose] public section

/-!
# The modelled Thumb-2 instruction subset

The subset is the part of the ARMv7-M Thumb-2 instruction set that instruction selection needs on
a Cortex-M3 or Cortex-M4 class processor: moves and 16-bit constant halves, the integer
arithmetic and logical operations, shifts, multiplication and division, comparisons, loads and
stores of bytes, halfwords and words, branches, calls and the system call `svc #0`. The machine
has sixteen 32-bit registers, of which `r13` is the stack pointer `sp`, `r14` the link register
`lr` and `r15` the program counter, and four condition flags.

The constructors, their assembly and the operations they cover are the following:

| constructor | assembly |
|---|---|
| `dpImm op s d n imm` | `and/orr/eor/add/sub/rsb{s}.w d, n, #imm` |
| `dpReg op s d n m` | `and/orr/eor/add/sub/rsb{s}.w d, n, m` |
| `addw sub d n imm` | `addw/subw d, n, #imm` |
| `movImm s d imm` | `mov{s}.w d, #imm` |
| `movw top d imm` | `movw/movt d, #imm` |
| `shImm op s d m sh` | `lsl/lsr/asr{s}.w d, m, #sh`, and `mov{s}.w d, m` for `lsl #0` |
| `shReg op s d n m` | `lsl/lsr/asr{s}.w d, n, m` |
| `cmpImm neg n imm` | `cmp/cmn.w n, #imm` |
| `cmpReg neg n m` | `cmp/cmn.w n, m` |
| `mul s d n m` | `mul d, n, m`, and the 16-bit `muls` |
| `div signed d n m` | `udiv/sdiv d, n, m` |
| `ldst load wd t n imm` | `ldr/str{b,h}.w t, [n, #imm]` |
| `ldstReg load wd t n m sh` | `ldr/str{b,h}.w t, [n, m, lsl #sh]` |
| `b imm` | `b.w pc + 4 + brOff imm` |
| `bcond c imm` | `b<c>.w pc + 4 + 2 imm` |
| `bl imm` | `bl pc + 4 + brOff imm` |
| `bx m` | `bx m` |
| `svc` | `svc #0` |

The flag `s` makes an instruction set the condition flags. The 12-bit immediate of `dpImm`,
`movImm` and `cmpImm` is the modified-immediate field `i:imm3:imm8` of the encoding, whose value
`expandImm` computes, while `addw` and the loads and stores take a plain 12-bit value. Branch
offsets count from the address of the branch plus 4, as Thumb reads `pc`, and are even. The field
of a conditional branch is the offset divided by 2. The field of `b.w` and `bl` is the encoded
`S:J1:J2:imm10:imm11`, from which `Thumb.brOff` computes the offset divided by 2 as
`S:I1:I2:imm10:imm11` with `I1 = ¬(J1 ⊕ S)` and `I2 = ¬(J2 ⊕ S)`.

A register field is a 4-bit number. `Instr.valid` says which register fields an instruction may
name, following the ARMv7-M manual. A general operand is one of `r0` to `r12` or `lr`, and the
stack pointer is allowed only as the base of a load or store, as both operands of `add`, `sub`,
`addw` and `subw`, and in a register move. No instruction other than a branch reads or writes
`pc`. An instruction is encodable exactly when it is valid and is not a flag-setting `muls`,
which has only a 16-bit form.
-/

namespace Millipede.Thumb

/-- A register field, which names `r0` to `r15`. -/
abbrev Reg := BitVec 4

namespace Reg
/-- The stack pointer `sp`, which is `r13`. -/
def sp : Reg := 13
/-- The link register `lr`, which is `r14`. -/
def lr : Reg := 14
/-- A general operand, which is any register other than `sp` and `pc`. -/
def gen (k : Reg) : Bool := k != 13 && k != 15
end Reg

/-- The data-processing operations of the subset. -/
inductive DpOp
  | and | orr | eor | add | sub | rsb
deriving DecidableEq, Repr, Inhabited

/-- The shifts. -/
inductive ShOp
  | lsl | lsr | asr
deriving DecidableEq, Repr, Inhabited

/-- The conditions of a conditional branch, every one except "always". -/
inductive Cond
  | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
deriving DecidableEq, Repr, Inhabited

/-- The access widths of 1, 2 and 4 bytes. -/
inductive Width
  | b | h | w
deriving DecidableEq, Repr, Inhabited

/-- The bytes an access of this width covers. -/
def Width.bytes : Width → Nat
  | .b => 1 | .h => 2 | .w => 4

/-- The modelled Thumb-2 instructions. -/
inductive Instr
  | dpImm (op : DpOp) (s : Bool) (d n : Reg) (imm : BitVec 12)
  | dpReg (op : DpOp) (s : Bool) (d n m : Reg)
  | addw (sub : Bool) (d n : Reg) (imm : BitVec 12)
  | movImm (s : Bool) (d : Reg) (imm : BitVec 12)
  | movw (top : Bool) (d : Reg) (imm : BitVec 16)
  | shImm (op : ShOp) (s : Bool) (d m : Reg) (sh : BitVec 5)
  | shReg (op : ShOp) (s : Bool) (d n m : Reg)
  | cmpImm (neg : Bool) (n : Reg) (imm : BitVec 12)
  | cmpReg (neg : Bool) (n m : Reg)
  | mul (s : Bool) (d n m : Reg)
  | div (signed : Bool) (d n m : Reg)
  | ldst (load : Bool) (wd : Width) (t n : Reg) (imm : BitVec 12)
  | ldstReg (load : Bool) (wd : Width) (t n m : Reg) (sh : BitVec 2)
  | b (imm : BitVec 24)
  | bcond (c : Cond) (imm : BitVec 20)
  | bl (imm : BitVec 24)
  | bx (m : Reg)
  | svc
deriving DecidableEq, Repr, Inhabited

/-- Whether a modified-immediate field is allowed, which excludes the replicated patterns of a
zero byte. -/
def immOk (imm : BitVec 12) : Bool :=
  !(imm.toNat / 1024 == 0 && imm.toNat / 256 % 4 != 0 && imm.toNat % 256 == 0)

/-- Whether an instruction is encodable: its register fields are allowed and it is not a
flag-setting `muls`. -/
def Instr.valid : Instr → Bool
  | .dpImm op _ d n imm =>
    immOk imm && (n == 13 && (op == .add || op == .sub) && d != 15 || d.gen && n.gen)
  | .dpReg _ _ d n m => d.gen && n.gen && m.gen
  | .addw _ d n _ => n == 13 && d != 15 || d.gen && n.gen
  | .movImm _ d imm => immOk imm && d.gen
  | .movw _ d _ => d.gen
  | .shImm op s d m sh =>
    op == .lsl && sh == 0 && !s && d != 15 && m != 15 && !(d == 13 && m == 13) || d.gen && m.gen
  | .shReg _ _ d n m => d.gen && n.gen && m.gen
  | .cmpImm _ n imm => immOk imm && n.gen
  | .cmpReg _ n m => n.gen && m.gen
  | .mul s d n m => !s && d.gen && n.gen && m.gen
  | .div _ d n m => d.gen && n.gen && m.gen
  | .ldst _ _ t n _ => t.gen && n != 15
  | .ldstReg _ _ t n m _ => t.gen && n != 15 && m.gen
  | .b _ | .bcond .. | .bl _ | .svc => true
  | .bx m => m != 15

/-- Whether the instruction has a 32-bit encoding. `bx` and `svc` have only 16-bit ones. -/
def Instr.wide : Instr → Bool
  | .bx _ | .svc => false
  | _ => true

end Millipede.Thumb
