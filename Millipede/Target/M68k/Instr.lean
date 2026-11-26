module

@[expose] public section

/-!
# The modelled Motorola 68020 instruction subset

The subset is the part of the 68020 user instruction set that instruction selection for a 32-bit
target needs: moves of bytes, words and longs, the integer arithmetic and logical operations on
longs, multiple-precision addition and subtraction, shifts and rotations, 32-bit multiplication
and division, sign extension, tests, conditional sets, branches, calls and returns, frame links
and the system call `trap #0`. The model is of the 68020 rather than the 68000 because the 68020
has the 32×32 forms of `mulu.l` and `divu.l`, 32-bit branch displacements, `extb.l` and the scaled
index of the brief extension word, which a compiler for 32-bit integers needs. The machine has
eight data registers `d0` to `d7`, eight address registers `a0` to `a7`, of which `a7` is the
stack pointer `sp`, the program counter and the condition codes X, N, Z, V and C.

An operand of an instruction is an effective address `Ea`, which is one of the following
addressing modes, with its mode and register fields and the extension words that follow the
operation word:

| constructor | assembly | mode | register | extension words |
|---|---|---|---|---|
| `dr n` | `%dn` | 0 | `n` | none |
| `ar n` | `%an` | 1 | `n` | none |
| `ind n` | `(%an)` | 2 | `n` | none |
| `disp n d` | `(d,%an)` | 5 | `n` | `d` |
| `idx n x d` | `(d,%an,%xi.s*k)` | 6 | `n` | the brief extension word |
| `abs a` | `(a).l` | 7 | 1 | the two halves of `a` |
| `imm v` | `#v` | 7 | 4 | `v` in one word, or two for a long |

The constructors of `Instr`, and the assembly they stand for, are the following:

| constructor | assembly |
|---|---|
| `move sz s d` | `move.{b,w,l} s, d` |
| `movea sz s a` | `movea.{w,l} s, %aa` |
| `moveq d v` | `moveq #v, %dd` |
| `lea s a` | `lea s, %aa` |
| `alu op s d` | `add/sub/and/or/cmp.l s, %dd`, and `eor.l %ds, %dd` |
| `aluImm op v d` | `addi/subi/andi/ori/eori/cmpi.l #v, %dd` |
| `addq sub q d` | `addq/subq.l #q, d`, where `q = 0` stands for 8 |
| `addx sub s d` | `addx/subx.l %ds, %dd` |
| `neg d`, `not d`, `swap d` | `neg.l %dd`, `not.l %dd`, `swap %dd` |
| `shImm op q d` | `lsl/lsr/asr/rol/ror.l #q, %dd`, where `q = 0` stands for 8 |
| `shReg op c d` | `lsl/lsr/asr/rol/ror.l %dc, %dd` |
| `mul signed s d` | `mulu/muls.l s, %dd` |
| `divu s d` | `divu.l s, %dd` |
| `ext k d` | `ext.w`, `ext.l` or `extb.l %dd` |
| `tst sz s` | `tst.{b,w,l} s` |
| `scc c d` | `s<c> %dd` |
| `bcc c disp` | `bra` for the condition `t`, and `b<c>` |
| `bsr disp` | `bsr` |
| `jsr s`, `jmp s` | `jsr s`, `jmp s` |
| `rts` | `rts` |
| `link a d`, `unlk a` | `link.w %aa, #d`, `unlk %aa` |
| `trap` | `trap #0` |

A branch displacement `Disp` is a byte in the operation word, a word or a long, and counts from
the address of the branch plus 2. `Instr.valid` says which operands each instruction takes,
following the 68020 manual: a move writes a data register or memory, `lea`, `jsr` and `jmp` take
a memory operand that is not an immediate, a multiplication, division, `and` and `or` read no
address register, an immediate fits the size of its operation, and a byte displacement is
neither 0 nor `0xFF`, which select the longer forms. The model leaves out the postincrement and
predecrement modes, the program-counter-relative modes, the memory-indirect modes of the 68020
full extension word, and `link` and `unlk` of `a7`.
-/

namespace Millipede.M68k

/-- A register number, which names `d0` to `d7` or `a0` to `a7`. -/
abbrev Reg := BitVec 3

/-- The operation sizes of a byte, a word of 2 bytes and a long of 4 bytes. -/
inductive Size
  | b | w | l
deriving DecidableEq, Repr, Inhabited

/-- The bytes an operation of this size covers. -/
def Size.bytes : Size → Nat
  | .b => 1 | .w => 2 | .l => 4

/-- The index register of a brief extension word: `a` or `d`, its number, whether it is read as
a long or as a sign-extended word, and the scale `2 ^ scale`. -/
structure Xn where
  addr : Bool
  r : Reg
  long : Bool
  scale : BitVec 2
deriving DecidableEq, Repr, Inhabited

/-- The modelled effective addresses. -/
inductive Ea
  | dr (n : Reg)
  | ar (n : Reg)
  | ind (n : Reg)
  | disp (n : Reg) (d : BitVec 16)
  | idx (n : Reg) (x : Xn) (d : BitVec 8)
  | abs (a : BitVec 32)
  | imm (v : BitVec 32)
deriving DecidableEq, Repr, Inhabited

/-- The sixteen conditions, in the order of their field values. -/
inductive Cond
  | t | f | hi | ls | cc | cs | ne | eq | vc | vs | pl | mi | ge | lt | gt | le
deriving DecidableEq, Repr, Inhabited

/-- The two-operand operations on longs. -/
inductive AluOp
  | add | sub | and | or | eor | cmp
deriving DecidableEq, Repr, Inhabited

/-- The shifts and rotations. -/
inductive ShOp
  | lsl | lsr | asr | rol | ror
deriving DecidableEq, Repr, Inhabited

/-- The sign extensions: byte to word, word to long and byte to long. -/
inductive ExtK
  | bw | wl | bl
deriving DecidableEq, Repr, Inhabited

/-- A branch displacement held in the operation word, in a word or in a long. -/
inductive Disp
  | b (d : BitVec 8)
  | w (d : BitVec 16)
  | l (d : BitVec 32)
deriving DecidableEq, Repr, Inhabited

/-- The modelled 68020 instructions. -/
inductive Instr
  | move (sz : Size) (s d : Ea)
  | movea (sz : Size) (s : Ea) (a : Reg)
  | moveq (d : Reg) (v : BitVec 8)
  | lea (s : Ea) (a : Reg)
  | alu (op : AluOp) (s : Ea) (d : Reg)
  | aluImm (op : AluOp) (v : BitVec 32) (d : Reg)
  | addq (sub : Bool) (q : BitVec 3) (d : Ea)
  | addx (sub : Bool) (s d : Reg)
  | neg (d : Reg)
  | not (d : Reg)
  | swap (d : Reg)
  | shImm (op : ShOp) (q : BitVec 3) (d : Reg)
  | shReg (op : ShOp) (c d : Reg)
  | mul (signed : Bool) (s : Ea) (d : Reg)
  | divu (s : Ea) (d : Reg)
  | ext (k : ExtK) (d : Reg)
  | tst (sz : Size) (s : Ea)
  | scc (c : Cond) (d : Reg)
  | bcc (c : Cond) (disp : Disp)
  | bsr (disp : Disp)
  | jsr (s : Ea)
  | jmp (s : Ea)
  | rts
  | link (a : Reg) (d : BitVec 16)
  | unlk (a : Reg)
  | trap
deriving DecidableEq, Repr, Inhabited

namespace Ea

/-- Whether an immediate fits an operation of size `sz`. Every other mode fits. -/
def fits (sz : Size) : Ea → Bool
  | .imm v => decide (v.toNat < 2 ^ (8 * sz.bytes))
  | _ => true

/-- A data-alterable operand: a data register or memory other than an immediate. -/
def dataAlt : Ea → Bool
  | .dr _ | .ind _ | .disp .. | .idx .. | .abs _ => true
  | _ => false

/-- A control operand: memory other than an immediate. -/
def control : Ea → Bool
  | .ind _ | .disp .. | .idx .. | .abs _ => true
  | _ => false

/-- A data register. -/
def isDr : Ea → Bool
  | .dr _ => true
  | _ => false

/-- An immediate. -/
def isImm : Ea → Bool
  | .imm _ => true
  | _ => false

/-- A data operand: anything but an address register. -/
def data : Ea → Bool
  | .ar _ => false
  | _ => true

end Ea

/-- Whether a displacement is encodable, which a byte of 0 or `0xFF` is not. -/
def Disp.valid : Disp → Bool
  | .b d => d != 0 && d != 0xFF
  | _ => true

/-- Whether an instruction is encodable. -/
def Instr.valid : Instr → Bool
  | .move sz s d => s.fits sz && (sz != .b || s.data) && d.dataAlt
  | .movea sz s _ => sz != .b && s.fits sz
  | .lea s _ | .jsr s | .jmp s => s.control
  | .alu op s _ =>
    if op = .eor then s.isDr else if op = .and ∨ op = .or then s.data && !s.isImm else !s.isImm
  | .addq _ _ d => d.isDr || !d.data
  | .mul _ s _ | .divu s _ => s.data
  | .tst _ s => s.dataAlt
  | .bcc c d => c != .f && d.valid
  | .bsr d => d.valid
  | .link a _ | .unlk a => a != 7
  | _ => true

end Millipede.M68k
