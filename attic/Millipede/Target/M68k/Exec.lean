module

public import Millipede.Target.M68k.Decode
public import Millipede.Target.Machine

@[expose] public section

/-!
# 68020 machine state and execution

The register file `Regs` holds the data registers `d`, the address registers `a`, the program
counter `pc` and the condition codes `ccr`. Every register is a `UInt32`, and the shared
interface reads each one zero-extended to 64 bits. Addresses are computed modulo 2³² and
zero-extended to the 64-bit addresses of `Memory`, so the model addresses only the low 4 GiB.

The 68020 is big-endian: a word or long in memory holds its most significant byte at the lowest
address. `Memory` is a map of bytes, so the big-endian order lives in the loads and stores of this
model, `readBE` and `writeBE`, which reverse the bytes of the little-endian `readWord` and
`writeWord` of `Memory`. The language's Core layout is little-endian, so a selector for this
target has to reverse the bytes of every multi-byte value it loads or stores, which for a long
is `ror.w #8`, `swap`, `ror.w #8`.

The function `exec trap i len s` executes instruction `i` at `s.regs.pc` and returns `none` on a
fault. The fall-through address is `pc + len`, and a branch target is the address of the branch
plus 2 plus the displacement. An odd `pc` faults, as an instruction fetch from an odd address
does on the 68020. An operation of size byte or word on a data register changes only the low byte
or word of it. A move, `tst`, a logical operation, `not`, `swap`, `ext`, a multiplication or a
division sets N and Z from the result and clears V and C, and keeps X. Addition and subtraction
set X and C to the carry or borrow, and `cmp` sets the same flags except X. `addx` and `subx` add
or subtract X too, and clear Z when the result is not zero and otherwise keep it, so that Z over
a multi-word sum says whether the whole sum is zero. A shift by a count of zero clears C and
keeps X. A shift sets X and C to the last bit shifted out, while a rotation sets C to it and
keeps X. An addition to an address register changes no flag, nor do `movea`, `lea` and `scc`.
`mulu.l` and `muls.l` set V when the 64-bit product does not fit 32 bits, and `divu.l` by zero
raises the divide-by-zero exception, which the model treats as a fault.

Loads and stores need readable or writable pages, and misaligned word and long accesses are
allowed, as on the 68020. `bsr` and `jsr` push the return address on the stack below `a7`, `rts`
pops it, `link` pushes an address register and points it at the new top of the stack, and `unlk`
undoes that. `trap #0` hands the state to `trap` and continues after it. The model leaves out
the supervisor state, exceptions other than the system call, and memory ordering, since a
program runs as one thread.
-/

namespace Millipede.M68k

/-- The condition codes. -/
structure Flags where
  x : Bool
  n : Bool
  z : Bool
  v : Bool
  c : Bool
deriving DecidableEq, Repr

/-- The register file. -/
structure Regs where
  d : Reg → UInt32
  a : Reg → UInt32
  pc : UInt32
  ccr : Flags

namespace Regs

/-- Write data register `k`. -/
def setD (r : Regs) (k : Reg) (v : UInt32) : Regs :=
  { r with d := fun k' => if k' = k then v else r.d k' }

/-- Write address register `k`. -/
def setA (r : Regs) (k : Reg) (v : UInt32) : Regs :=
  { r with a := fun k' => if k' = k then v else r.a k' }

/-- Write data register `k` and the condition codes. -/
def wrD (r : Regs) (k : Reg) (v : UInt32) (f : Flags) : Regs := { r.setD k v with ccr := f }

/-- Write the condition codes, and data register `k` unless the value is `none`. -/
def wrOpt (r : Regs) (k : Reg) (v : Option UInt32) (f : Flags) : Regs :=
  { (match v with | some v => r.setD k v | none => r) with ccr := f }

end Regs

/-- The 68020 machine state. -/
abbrev State := MState Regs

/-- The 64-bit address of a 32-bit one. -/
def addr (a : UInt32) : UInt64 := a.toUInt64

/-! ## Big-endian memory -/

/-- The low `n` bytes of `v` in the reverse order. -/
def swapBytes : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, v => v % 256 * 256 ^ k + swapBytes k (v / 256)

/-- Read an `n`-byte big-endian value. -/
def readBE (m : Memory) (a : UInt64) (n : Nat) : Option UInt32 :=
  (m.readWord a n).map fun w => UInt32.ofNat (swapBytes n w.toNat)

/-- Write the low `n` bytes of `v`, big-endian. -/
def writeBE (m : Memory) (a : UInt64) (n : Nat) (v : UInt32) : Option Memory :=
  m.writeWord a n (UInt64.ofNat (swapBytes n v.toNat))

/-! ## Values of a size -/

/-- `2 ^ (8 * bytes)`, the modulus of a size. -/
def Size.mod (sz : Size) : Nat := 2 ^ (8 * sz.bytes)

/-- The value of the low part of a register as a signed number. -/
def sext (sz : Size) (x : UInt32) : Int :=
  let v := x.toNat % sz.mod
  if 2 * v < sz.mod then v else (v : Int) - sz.mod

/-- The low part of `v` written into `old`, which keeps the rest. -/
def merge (sz : Size) (old v : UInt32) : UInt32 :=
  UInt32.ofNat (old.toNat / sz.mod * sz.mod + v.toNat % sz.mod)

/-- The condition codes N and Z of a result of size `sz`, with X, V and C given. -/
def nzf (sz : Size) (v : UInt32) (x vf c : Bool) : Flags :=
  ⟨x, decide (sz.mod ≤ 2 * (v.toNat % sz.mod)), decide (v.toNat % sz.mod = 0), vf, c⟩

/-- The value of a 32-bit word read as a signed number. -/
def sint (x : UInt32) : Int := x.toBitVec.toInt

/-- The sum `x + y + cin` with its carry and overflow. -/
def addC (x y : UInt32) (cin : Bool) : UInt32 × Bool × Bool :=
  let us := x.toNat + y.toNat + cin.toNat
  let res := UInt32.ofNat us
  (res, decide (2 ^ 32 ≤ us), decide (sint res ≠ sint x + sint y + cin.toNat))

/-- The difference `y - x - bin` with its borrow and overflow. -/
def subC (y x : UInt32) (bin : Bool) : UInt32 × Bool × Bool :=
  let res := y - x - (if bin then 1 else 0)
  (res, decide (y.toNat < x.toNat + bin.toNat), decide (sint res ≠ sint y - sint x - bin.toNat))

/-! ## Operations -/

/-- Whether a condition holds of the condition codes. -/
def Cond.holds (c : Cond) (f : Flags) : Bool :=
  match c with
  | .t => true | .f => false | .hi => !f.c && !f.z | .ls => f.c || f.z | .cc => !f.c
  | .cs => f.c | .ne => !f.z | .eq => f.z | .vc => !f.v | .vs => f.v | .pl => !f.n | .mi => f.n
  | .ge => f.n == f.v | .lt => f.n != f.v | .gt => !f.z && f.n == f.v | .le => f.z || f.n != f.v

/-- A two-operand operation on the source `x` and the destination `y`, which gives the result,
or `none` for `cmp`, and the condition codes. -/
def AluOp.eval (op : AluOp) (x y : UInt32) (f : Flags) : Option UInt32 × Flags :=
  let logic (v : UInt32) := (some v, nzf .l v f.x false false)
  match op with
  | .add => let r := addC y x false; (some r.1, nzf .l r.1 r.2.1 r.2.2 r.2.1)
  | .sub => let r := subC y x false; (some r.1, nzf .l r.1 r.2.1 r.2.2 r.2.1)
  | .cmp => let r := subC y x false; (none, nzf .l r.1 f.x r.2.2 r.2.1)
  | .and => logic (y &&& x)
  | .or => logic (y ||| x)
  | .eor => logic (y ^^^ x)

/-- A 32-bit rotation left by `k < 32` places. -/
def rotl (x : Nat) (k : Nat) : Nat := x * 2 ^ k % 2 ^ 32 + x / 2 ^ (32 - k)

/-- A shift or rotation of `x` by `n` places, with its result and condition codes. -/
def ShOp.eval (op : ShOp) (x : UInt32) (n : Nat) (f : Flags) : UInt32 × Flags :=
  if n = 0 then (x, nzf .l x f.x false false) else
  let shifted (v : UInt32) (out : Bool) := (v, nzf .l v out false out)
  match op with
  | .lsl => shifted (UInt32.ofNat (x.toNat * 2 ^ n)) (decide (x.toNat * 2 ^ n / 2 ^ 32 % 2 = 1))
  | .lsr => shifted (UInt32.ofNat (x.toNat / 2 ^ n)) (decide (x.toNat / 2 ^ (n - 1) % 2 = 1))
  | .asr => shifted (UInt32.ofNat (sint x / 2 ^ n % 2 ^ 32).toNat)
      (decide (sint x / 2 ^ (n - 1) % 2 = 1))
  | .rol => let v := UInt32.ofNat (rotl x.toNat (n % 32)); (v, nzf .l v f.x false (v.toNat % 2 = 1))
  | .ror => let v := UInt32.ofNat (rotl x.toNat ((32 - n % 32) % 32))
    (v, nzf .l v f.x false (2 ^ 31 ≤ v.toNat))

/-- The displacement as a 32-bit offset. -/
def Disp.off : Disp → UInt32
  | .b d => UInt32.ofBitVec (d.signExtend 32)
  | .w d => UInt32.ofBitVec (d.signExtend 32)
  | .l d => UInt32.ofBitVec d

/-! ## Operands -/

namespace Ea

/-- The address of a memory operand, which is `none` for a register or an immediate. -/
def addr (r : Regs) : Ea → Option UInt32
  | .ind n => some (r.a n)
  | .disp n d => some (r.a n + UInt32.ofBitVec (d.signExtend 32))
  | .idx n x d =>
    let xv := if x.addr then r.a x.r else r.d x.r
    let xv := if x.long then xv else UInt32.ofInt (sext .w xv)
    some (r.a n + UInt32.ofBitVec (d.signExtend 32) + xv * UInt32.ofNat (2 ^ x.scale.toNat))
  | .abs a => some (UInt32.ofBitVec a)
  | _ => none

/-- Read an operand of size `sz`, zero-extended. -/
def read (s : State) (sz : Size) : Ea → Option UInt32
  | .dr n => some (UInt32.ofNat ((s.regs.d n).toNat % sz.mod))
  | .ar n => some (UInt32.ofNat ((s.regs.a n).toNat % sz.mod))
  | .imm v => some (UInt32.ofNat (v.toNat % sz.mod))
  | e => (e.addr s.regs).bind fun a => readBE s.mem (M68k.addr a) sz.bytes

end Ea

/-- Replace the registers by `r` with `pc := a`, keeping memory and world. -/
def State.goto (s : State) (r : Regs) (a : UInt32) : State := { s with regs := { r with pc := a } }

/-- Push `v` below `a7` and continue at `a` with the registers `r`. -/
def push (s : State) (r : Regs) (v a : UInt32) : Option State :=
  let sp := r.a 7 - 4
  (writeBE s.mem (addr sp) 4 v).map fun m => { s.goto (r.setA 7 sp) a with mem := m }

/-- Execute instruction `i` of length `len`, with `none` for a fault. -/
def exec (trap : State → Option State) (i : Instr) (len : Nat) (s : State) : Option State :=
  let r := s.regs
  let f := r.ccr
  let next := r.pc + UInt32.ofNat len
  let fin (r' : Regs) : Option State := some (s.goto r' next)
  if r.pc % 2 ≠ 0 then none else
  match i with
  | .move sz src dst =>
    (src.read s sz).bind fun v =>
      let f' := nzf sz v f.x false false
      match dst with
      | .dr n => fin (r.wrD n (merge sz (r.d n) v) f')
      | _ => (dst.addr r).bind fun a => (writeBE s.mem (addr a) sz.bytes v).map fun m =>
          { s.goto { r with ccr := f' } next with mem := m }
  | .movea sz src a =>
    (src.read s sz).bind fun v => fin (r.setA a (if sz = .w then UInt32.ofInt (sext .w v) else v))
  | .moveq d v =>
    let x := UInt32.ofBitVec (v.signExtend 32)
    fin (r.wrD d x (nzf .l x f.x false false))
  | .lea src a => (src.addr r).bind fun v => fin (r.setA a v)
  | .alu op src d =>
    (src.read s .l).bind fun x =>
      let e := op.eval x (r.d d) f
      fin (r.wrOpt d e.1 e.2)
  | .aluImm op v d =>
    let e := op.eval (UInt32.ofBitVec v) (r.d d) f
    fin (r.wrOpt d e.1 e.2)
  | .addq sub q dst =>
    let k : UInt32 := if q = 0 then 8 else UInt32.ofNat q.toNat
    match dst with
    | .dr n =>
      let e := (if sub then AluOp.sub else AluOp.add).eval k (r.d n) f
      fin (r.wrD n (e.1.getD 0) e.2)
    | .ar n => fin (r.setA n (if sub then r.a n - k else r.a n + k))
    | _ => none
  | .addx sub src d =>
    let e := if sub then subC (r.d d) (r.d src) f.x else addC (r.d d) (r.d src) f.x
    fin (r.wrD d e.1 ⟨e.2.1, 2 ^ 31 ≤ e.1.toNat, f.z && e.1 == 0, e.2.2, e.2.1⟩)
  | .neg d =>
    let e := subC 0 (r.d d) false
    fin (r.wrD d e.1 (nzf .l e.1 e.2.1 e.2.2 e.2.1))
  | .not d => fin (r.wrD d (~~~ r.d d) (nzf .l (~~~ r.d d) f.x false false))
  | .swap d =>
    let v := (r.d d <<< 16) ||| (r.d d >>> 16)
    fin (r.wrD d v (nzf .l v f.x false false))
  | .shImm op q d =>
    let e := op.eval (r.d d) (if q = 0 then 8 else q.toNat) f
    fin (r.wrD d e.1 e.2)
  | .shReg op c d =>
    let e := op.eval (r.d d) ((r.d c).toNat % 64) f
    fin (r.wrD d e.1 e.2)
  | .mul sg src d =>
    (src.read s .l).bind fun x =>
      let p : Int := if sg then sint (r.d d) * sint x else (r.d d).toNat * x.toNat
      let v := UInt32.ofInt p
      let ov := if sg then decide (p < -2 ^ 31 ∨ 2 ^ 31 ≤ p) else decide (2 ^ 32 ≤ p)
      fin (r.wrD d v (nzf .l v f.x ov false))
  | .divu src d =>
    (src.read s .l).bind fun x =>
      if x = 0 then none else
      let q := r.d d / x
      fin (r.wrD d q (nzf .l q f.x false false))
  | .ext k d =>
    let v := r.d d
    match k with
    | .bw =>
      let w := merge .w v (UInt32.ofInt (sext .b v))
      fin (r.wrD d w (nzf .w w f.x false false))
    | .wl =>
      let w := UInt32.ofInt (sext .w v)
      fin (r.wrD d w (nzf .l w f.x false false))
    | .bl =>
      let w := UInt32.ofInt (sext .b v)
      fin (r.wrD d w (nzf .l w f.x false false))
  | .tst sz src => (src.read s sz).bind fun v => fin { r with ccr := nzf sz v f.x false false }
  | .scc c d => fin (r.setD d (merge .b (r.d d) (if c.holds f then 0xFF else 0)))
  | .bcc c disp => some (s.goto r (if c.holds f then r.pc + 2 + disp.off else next))
  | .bsr disp => push s r next (r.pc + 2 + disp.off)
  | .jsr src => (src.addr r).bind fun a => push s r next a
  | .jmp src => (src.addr r).bind fun a => some (s.goto r a)
  | .rts => (readBE s.mem (addr (r.a 7)) 4).bind fun a => some (s.goto (r.setA 7 (r.a 7 + 4)) a)
  | .link a d =>
    let sp := r.a 7 - 4
    (writeBE s.mem (addr sp) 4 (r.a a)).map fun m =>
      { s.goto ((r.setA a sp).setA 7 (sp + UInt32.ofBitVec (d.signExtend 32))) next with mem := m }
  | .unlk a =>
    (readBE s.mem (addr (r.a a)) 4).bind fun v => fin ((r.setA 7 (r.a a + 4)).setA a v)
  | .trap => (trap s).map fun s' => s'.goto s'.regs next

end Millipede.M68k
