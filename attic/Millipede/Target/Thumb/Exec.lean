module

public import Millipede.Target.Thumb.Decode
public import Millipede.Target.Machine

@[expose] public section

/-!
# Thumb-2 machine state and execution

The register file `Regs` holds the sixteen registers as one map `r : Reg → UInt32`, the program
counter `pc` and the flags `fl`. Every register is a `UInt32`, so a value never exceeds 32 bits
and no invariant is needed. The shared interface reads registers as `UInt64`, and it sees each
one zero-extended. Addresses are computed modulo 2³² and zero-extended to the 64-bit addresses
of `Memory`, so the model addresses only the low 4 GiB. The stored value of `r15` is never read
or written, since no valid instruction names `pc` as an operand.

The function `exec trap i len s` executes instruction `i` at `s.regs.pc` and returns `none` on a
fault. The fall-through address is `pc + len`, where `len` is the length the decoder found, 2 or
4. A branch target is computed from `pc + 4`, which is the value Thumb code reads as `pc` for
both lengths. An odd `pc` faults, since an odd address would select the ARM instruction set,
which a Cortex-M does not have.

Data-processing instructions follow the ARMv7-M pseudocode. `add`, `sub`, `rsb`, `cmp` and `cmn`
compute their flags by `addWithCarry`. With the flag `s`, a logical operation, a move or a shift
sets N and Z from the result and C from the shifter or the immediate expansion, and leaves V.
The 16-bit `muls` sets N and Z and leaves C and V. A shift by an immediate takes the amount
`DecodeImmShift` gives, in which a right shift by 0 means a shift by 32, and a shift by a
register takes the amount from the low byte of the register. `udiv` and `sdiv` by zero give 0,
which is what a Cortex-M does while the trap on division by zero (`CCR.DIV_0_TRP`) is clear, and
`sdiv` of the most negative value by -1 gives the dividend.

Loads and stores are little-endian, need readable or writable pages, and the loads of bytes and
halfwords zero-extend. A misaligned word or halfword access is allowed, which is what a Cortex-M
does while `CCR.UNALIGN_TRP` is clear and what Linux user mode does. `bl` writes the return
address with bit 0 set into `lr`. `bx m` continues at the value of `m` with bit 0 cleared and
faults when bit 0 is clear, which would select the ARM instruction set. `svc` hands the state to
`trap` and continues after it. The model leaves out IT blocks, the special registers, exceptions
and interrupts, and memory ordering, since a program runs as one thread.
-/

namespace Millipede.Thumb

/-- The condition flags. -/
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
deriving DecidableEq, Repr

/-- The register file, which holds `r0` to `r15`, `pc` and the flags. -/
structure Regs where
  r : Reg → UInt32
  pc : UInt32
  fl : Flags

namespace Regs

/-- Read register `k`. -/
def get (r : Regs) (k : Reg) : UInt32 := r.r k

/-- Write register `k`. -/
def set (r : Regs) (k : Reg) (v : UInt32) : Regs :=
  { r with r := fun k' => if k' = k then v else r.r k' }

/-- Write register `d` and, when `s` holds, the flags. -/
def wr (r : Regs) (d : Reg) (v : UInt32) (s : Bool) (f : Flags) : Regs :=
  { r.set d v with fl := if s then f else r.fl }

@[simp] theorem set_pc (r : Regs) (k : Reg) (v : UInt32) : (r.set k v).pc = r.pc := rfl
@[simp] theorem set_fl (r : Regs) (k : Reg) (v : UInt32) : (r.set k v).fl = r.fl := rfl
@[simp] theorem set_r (r : Regs) (k k' : Reg) (v : UInt32) :
    (r.set k v).r k' = if k' = k then v else r.r k' := rfl

end Regs

/-- The Thumb machine state. -/
abbrev State := MState Regs

/-- The value of a 32-bit word read as a signed number. -/
def sint (x : UInt32) : Int := x.toBitVec.toInt

/-- The flags N and Z of a result, with C and V given. -/
def nzcv (x : UInt32) (c v : Bool) : Flags := ⟨x ≥ 0x80000000, x == 0, c, v⟩

/-- `AddWithCarry` of the manual, which gives the sum and its flags. -/
def addWithCarry (x y : UInt32) (cin : Bool) : UInt32 × Flags :=
  let us := x.toNat + y.toNat + cin.toNat
  let res := UInt32.ofNat us
  (res, nzcv res (decide (2 ^ 32 ≤ us)) (decide (sint res ≠ sint x + sint y + cin.toNat)))

/-- A 32-bit rotation right by `k` places. -/
def ror (x k : Nat) : Nat := x / 2 ^ k + x * 2 ^ (32 - k) % 2 ^ 32

/-- `ThumbExpandImm_C` of the manual, which gives the value of a modified-immediate field and the
carry, given the carry before. -/
def expandImm (imm : BitVec 12) (c : Bool) : UInt32 × Bool :=
  let x := imm.toNat
  let b := x % 256
  if x / 1024 = 0 then
    match x / 256 % 4 with
    | 0 => (UInt32.ofNat b, c)
    | 1 => (UInt32.ofNat (b * 0x10001), c)
    | 2 => (UInt32.ofNat (b * 0x1000100), c)
    | _ => (UInt32.ofNat (b * 0x1010101), c)
  else
    let v := ror (128 + x % 128) (x / 128 % 32)
    (UInt32.ofNat v, decide (v / 2 ^ 31 % 2 = 1))

/-- `Shift_C` of the manual, which shifts `x` by `amt` places and gives the carry out, given the
carry before. -/
def shiftC (op : ShOp) (x : UInt32) (amt : Nat) (c : Bool) : UInt32 × Bool :=
  if amt = 0 then (x, c) else
  match op with
  | .lsl => (UInt32.ofNat (x.toNat * 2 ^ amt), decide (x.toNat * 2 ^ amt / 2 ^ 32 % 2 = 1))
  | .lsr => (UInt32.ofNat (x.toNat / 2 ^ amt), decide (x.toNat / 2 ^ (amt - 1) % 2 = 1))
  | .asr =>
    (UInt32.ofNat (sint x / 2 ^ amt % 2 ^ 32).toNat, decide (sint x / 2 ^ (amt - 1) % 2 = 1))

/-- `DecodeImmShift` of the manual, which gives the amount of a shift by an immediate. -/
def ShOp.amount (op : ShOp) (sh : BitVec 5) : Nat :=
  if op ≠ .lsl ∧ sh = 0 then 32 else sh.toNat

/-- A data-processing operation on two values, given the carry of the second operand, with its
result and flags. -/
def DpOp.eval (op : DpOp) (x y : UInt32) (fl : Flags) (c : Bool) : UInt32 × Flags :=
  let logic (v : UInt32) := (v, nzcv v c fl.v)
  match op with
  | .and => logic (x &&& y)
  | .orr => logic (x ||| y)
  | .eor => logic (x ^^^ y)
  | .add => addWithCarry x y false
  | .sub => addWithCarry x (~~~y) true
  | .rsb => addWithCarry (~~~x) y true

/-- Whether a condition holds of the flags. -/
def Cond.holds (c : Cond) (f : Flags) : Bool :=
  match c with
  | .eq => f.z | .ne => !f.z | .cs => f.c | .cc => !f.c | .mi => f.n | .pl => !f.n
  | .vs => f.v | .vc => !f.v | .hi => f.c && !f.z | .ls => !f.c || f.z
  | .ge => f.n == f.v | .lt => f.n != f.v | .gt => !f.z && f.n == f.v | .le => f.z || f.n != f.v

/-- Signed division rounding towards zero, with 0 for a zero divisor. -/
def sdiv (x y : UInt32) : UInt32 :=
  if y = 0 then 0 else UInt32.ofBitVec (x.toBitVec.sdiv y.toBitVec)

/-- Unsigned division, with 0 for a zero divisor. -/
def udiv (x y : UInt32) : UInt32 := if y = 0 then 0 else x / y

/-- A branch offset field as the byte offset, sign-extended and doubled. -/
def boff {k : Nat} (imm : BitVec k) : UInt32 := UInt32.ofBitVec ((imm.signExtend 32) <<< 1)

/-- The offset field `S:I1:I2:imm10:imm11` of `b.w` and `bl` from the encoded field
`S:J1:J2:imm10:imm11`, where `I1 = ¬(J1 ⊕ S)` and `I2 = ¬(J2 ⊕ S)`. -/
def brOff (imm : BitVec 24) : BitVec 24 :=
  let s := imm.toNat / 8388608
  BitVec.ofNat 24 (s * 8388608 + (imm.toNat / 4194304 % 2 + s + 1) % 2 * 4194304 +
    (imm.toNat / 2097152 % 2 + s + 1) % 2 * 2097152 + imm.toNat % 2097152)

/-- The 64-bit address of a 32-bit one. -/
def addr (a : UInt32) : UInt64 := a.toUInt64

/-- Replace the registers by `r` with `pc := a`, keeping memory and world. -/
def State.goto (s : State) (r : Regs) (a : UInt32) : State := { s with regs := { r with pc := a } }

/-- Execute instruction `i` of length `len`, with `none` for a fault. -/
def exec (trap : State → Option State) (i : Instr) (len : Nat) (s : State) : Option State :=
  let r := s.regs
  let next := r.pc + UInt32.ofNat len
  let target (off : UInt32) := r.pc + 4 + off
  let fin (r' : Regs) : Option State := some (s.goto r' next)
  if r.pc % 2 ≠ 0 then none else
  match i with
  | .dpImm op sf d n imm =>
    let e := expandImm imm r.fl.c
    let v := op.eval (r.get n) e.1 r.fl e.2
    fin (r.wr d v.1 sf v.2)
  | .dpReg op sf d n m =>
    let v := op.eval (r.get n) (r.get m) r.fl r.fl.c
    fin (r.wr d v.1 sf v.2)
  | .addw sub d n imm =>
    fin (r.set d (if sub then r.get n - UInt32.ofNat imm.toNat else r.get n + UInt32.ofNat imm.toNat))
  | .movImm sf d imm =>
    let e := expandImm imm r.fl.c
    fin (r.wr d e.1 sf (nzcv e.1 e.2 r.fl.v))
  | .movw top d imm =>
    fin (r.set d (if top then (r.get d &&& (0xFFFF : UInt32)) ||| (UInt32.ofNat imm.toNat <<< (16 : UInt32))
      else UInt32.ofNat imm.toNat))
  | .shImm op sf d m sh =>
    let v := shiftC op (r.get m) (op.amount sh) r.fl.c
    fin (r.wr d v.1 sf (nzcv v.1 v.2 r.fl.v))
  | .shReg op sf d n m =>
    let v := shiftC op (r.get n) ((r.get m).toNat % 256) r.fl.c
    fin (r.wr d v.1 sf (nzcv v.1 v.2 r.fl.v))
  | .cmpImm neg n imm =>
    let e := expandImm imm r.fl.c
    let v := (if neg then DpOp.add else DpOp.sub).eval (r.get n) e.1 r.fl e.2
    fin { r with fl := v.2 }
  | .cmpReg neg n m =>
    let v := (if neg then DpOp.add else DpOp.sub).eval (r.get n) (r.get m) r.fl r.fl.c
    fin { r with fl := v.2 }
  | .mul sf d n m =>
    let v := r.get n * r.get m
    fin (r.wr d v sf (nzcv v r.fl.c r.fl.v))
  | .div sg d n m => fin (r.set d (if sg then sdiv (r.get n) (r.get m) else udiv (r.get n) (r.get m)))
  | .ldst ld wd t n imm =>
    let a := addr (r.get n + UInt32.ofNat imm.toNat)
    if ld then (s.mem.readWord a wd.bytes).bind fun v => fin (r.set t v.toUInt32)
    else (s.mem.writeWord a wd.bytes (r.get t).toUInt64).map fun m => { s.goto r next with mem := m }
  | .ldstReg ld wd t n m sh =>
    let a := addr (r.get n + (r.get m <<< UInt32.ofNat sh.toNat))
    if ld then (s.mem.readWord a wd.bytes).bind fun v => fin (r.set t v.toUInt32)
    else (s.mem.writeWord a wd.bytes (r.get t).toUInt64).map fun m => { s.goto r next with mem := m }
  | .b imm => some (s.goto r (target (boff (brOff imm))))
  | .bcond c imm => some (s.goto r (if c.holds r.fl then target (boff imm) else next))
  | .bl imm => some (s.goto (r.set Reg.lr (next ||| 1)) (target (boff (brOff imm))))
  | .bx m => if r.get m % 2 = 1 then some (s.goto r (r.get m - 1)) else none
  | .svc => (trap s).map fun s' => s'.goto s'.regs next

end Millipede.Thumb
