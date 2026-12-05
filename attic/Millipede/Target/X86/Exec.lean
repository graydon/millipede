module

public import Millipede.Target.X86.Decode
public import Millipede.Target.Machine

@[expose] public section

/-!
# i386 machine state and execution

The register file `Regs` holds the eight general registers, `eip` and the flags CF, ZF, SF and
OF of the x64 model. Every register is a `UInt32`, and the shared interface reads each one
zero-extended to 64 bits. Addresses are computed modulo 2³² and zero-extended to the 64-bit
addresses of `Memory`, so the model addresses only the low 4 GiB.

`exec trap i len s` executes instruction `i` of length `len` at `s.regs.eip` and returns `none`
on a fault, which leaves the machine stuck. The fall-through address is `next = eip + len`, and
branches are relative to it. Loads and stores are little-endian and need readable or writable
pages, and the byte and word loads zero-extend. A misaligned access is allowed, as on the
processor. `div` faults when the divisor is zero or the quotient does not fit in 32 bits, which
on the processor raises the divide error that Linux turns into `SIGFPE`. `int 0x80` hands the
state to `trap`, the ABI's handler, and continues at `next`.

`add`, `adc`, `sub`, `sbb` and `cmp` set CF ZF SF OF, and `and`, `or` and `xor` clear CF and OF.
`imul` and `mul` set CF and OF to whether the product does not fit in 32 bits, signed for `imul`
and unsigned for `mul`. A shift takes its count modulo 32, a count of 0 changes nothing, and
otherwise CF is the last bit shifted out. Where Intel leaves a flag undefined the model makes the
choice that `qemu-i386` makes, and compiled code must never read that flag. ZF and SF follow the
result after `imul` and the low word of the product after `mul`, the flags are unchanged after
`div`, and OF after a shift by more than 1 is `shl`'s 1-bit formula, 0 after `shr` and 0 after
`sar`. `mov`, `lea`, `setcc`, `movzx`, `push`, `pop` and the branches leave the flags unchanged.
-/

namespace Millipede.X86

open X64 (Flags Cond)

/-- The register file of general registers, the instruction pointer and the flags. -/
structure Regs where
  gpr : Reg → UInt32
  eip : UInt32
  flags : Flags

namespace Regs
/-- Writes a general register. -/
def set (s : Regs) (r : Reg) (v : UInt32) : Regs :=
  { s with gpr := fun r' => if r' = r then v else s.gpr r' }

@[simp] theorem set_gpr (s : Regs) (r r' : Reg) (v : UInt32) :
    (s.set r v).gpr r' = if r' = r then v else s.gpr r' := rfl
@[simp] theorem set_eip (s : Regs) (r : Reg) (v : UInt32) : (s.set r v).eip = s.eip := rfl
@[simp] theorem set_flags (s : Regs) (r : Reg) (v : UInt32) : (s.set r v).flags = s.flags := rfl

/-- The byte register that the byte-register field `k` names, zero-extended. -/
def byte (s : Regs) (k : Reg) : UInt32 :=
  if k.high then (s.gpr k.byteBase >>> 8) &&& (0xFF : UInt32) else s.gpr k.byteBase &&& (0xFF : UInt32)

/-- Writes the low byte of `v` to the byte register that the field `k` names. -/
def setByte (s : Regs) (k : Reg) (v : UInt32) : Regs :=
  s.set k.byteBase (if k.high then (s.gpr k.byteBase &&& 0xFFFF00FF) ||| ((v &&& (0xFF : UInt32)) <<< (8 : UInt32))
    else (s.gpr k.byteBase &&& 0xFFFFFF00) ||| (v &&& 0xFF))
end Regs

/-- The i386 machine state. -/
abbrev State := MState Regs

/-- Bit 31. -/
def msb (x : UInt32) : Bool := x >>> 31 == 1

/-- The value of a 32-bit word read as a signed number. -/
def sint (x : UInt32) : Int := x.toBitVec.toInt

/-- The 64-bit address of a 32-bit one. -/
def addr (a : UInt32) : UInt64 := a.toUInt64

/-- A branch displacement of 8 bits, sign-extended. -/
def sext8 (x : UInt8) : UInt32 := UInt32.ofBitVec (x.toBitVec.signExtend 32)

/-- The effective address of a memory operand. -/
def Mem.addr (r : Regs) : Mem → UInt32
  | .base b d => r.gpr b + d
  | .sib b i sc d => r.gpr b + r.gpr i.1 * sc.factor + d
  | .abs d => d

/-- ZF and SF of a result, with the given CF and OF. -/
def flagsOf (res : UInt32) (cf of : Bool) : Flags := ⟨cf, res == 0, msb res, of⟩

/-- The result and flags of a two-operand ALU operation, given the carry flag before it. `cmp`
computes as `sub` does. -/
def Alu.eval (op : Alu) (a b : UInt32) (c : Bool) : UInt32 × Flags :=
  let ci : Nat := if c then 1 else 0
  match op with
  | .add => let r := a + b
    (r, flagsOf r (decide (r < a)) (msb a == msb b && msb r != msb a))
  | .adc => let r := a + b + UInt32.ofNat ci
    (r, flagsOf r (decide (2 ^ 32 ≤ a.toNat + b.toNat + ci)) (msb a == msb b && msb r != msb a))
  | .sub | .cmp => let r := a - b
    (r, flagsOf r (decide (a < b)) (msb a != msb b && msb r != msb a))
  | .sbb => let r := a - b - UInt32.ofNat ci
    (r, flagsOf r (decide (a.toNat < b.toNat + ci)) (msb a != msb b && msb r != msb a))
  | .and => let r := a &&& b; (r, flagsOf r false false)
  | .or => let r := a ||| b; (r, flagsOf r false false)
  | .xor => let r := a ^^^ b; (r, flagsOf r false false)

/-- Whether the operation writes its destination, which every operation but `cmp` does. -/
def Alu.writes : Alu → Bool
  | .cmp => false
  | _ => true

/-- The result and flags of a shift by `c ∈ [1, 31]`. -/
def Shift.eval : Shift → UInt32 → UInt32 → UInt32 × Flags
  | .shl, a, c => let r := a <<< c
    let cf := (a >>> (32 - c)) &&& 1 == 1
    (r, flagsOf r cf (msb r != cf))
  | .shr, a, c => let r := a >>> c
    (r, flagsOf r ((a >>> (c - 1)) &&& 1 == 1) (c == 1 && msb a))
  | .sar, a, c => let r := UInt32.ofBitVec (a.toBitVec.sshiftRight c.toNat)
    (r, flagsOf r ((a >>> (c - 1)) &&& 1 == 1) false)

/-- Signed overflow of a 32-bit multiplication. -/
def imulOverflow (a b : UInt32) : Bool := sint a * sint b != sint (a * b)

/-- Sets `eip` and leaves the rest of the state alone. -/
def State.jump (s : State) (a : UInt32) : State := { s with regs := { s.regs with eip := a } }

/-- Replaces the registers. -/
def State.withRegs (s : State) (r : Regs) : State := { s with regs := r }

/-- Executes instruction `i` of length `len`, returning `none` on a fault. -/
def exec (trap : State → Option State) (i : Instr) (len : Nat) (s : State) : Option State :=
  let r := s.regs
  let next := r.eip + UInt32.ofNat len
  let fin (r' : Regs) : Option State := some (s.withRegs { r' with eip := next })
  let st (a : UInt32) (n : Nat) (v : UInt32) : Option State :=
    (s.mem.writeWord (addr a) n v.toUInt64).map fun mem' =>
      { s with mem := mem', regs := { r with eip := next } }
  let ld (a : UInt32) (n : Nat) (d : Reg) : Option State :=
    (s.mem.readWord (addr a) n).bind fun v => fin (r.set d v.toUInt32)
  let shift (op : Shift) (d : Reg) (c : UInt32) : Option State :=
    if c = 0 then fin r
    else
      let (v, f) := op.eval (r.gpr d) c
      fin { r.set d v with flags := f }
  match i with
  | .movRR d src => fin (r.set d (r.gpr src))
  | .movRI d imm => fin (r.set d imm)
  | .load d m => ld (m.addr r) 4 d
  | .store m src => st (m.addr r) 4 (r.gpr src)
  | .load8 d m => ld (m.addr r) 1 d
  | .load16 d m => ld (m.addr r) 2 d
  | .store8 m src => st (m.addr r) 1 (r.byte src)
  | .store16 m src => st (m.addr r) 2 (r.gpr src)
  | .lea d m => fin (r.set d (m.addr r))
  | .aluRR op d src =>
    let (v, f) := op.eval (r.gpr d) (r.gpr src) r.flags.cf
    fin { (if op.writes then r.set d v else r) with flags := f }
  | .aluRI op d imm =>
    let (v, f) := op.eval (r.gpr d) imm r.flags.cf
    fin { (if op.writes then r.set d v else r) with flags := f }
  | .aluRM op d m =>
    (s.mem.readWord (addr (m.addr r)) 4).bind fun w =>
      let (v, f) := op.eval (r.gpr d) w.toUInt32 r.flags.cf
      fin { (if op.writes then r.set d v else r) with flags := f }
  | .imul d src =>
    let v := r.gpr d * r.gpr src
    let o := imulOverflow (r.gpr d) (r.gpr src)
    fin { r.set d v with flags := flagsOf v o o }
  | .imulI d src imm =>
    let v := r.gpr src * imm
    let o := imulOverflow (r.gpr src) imm
    fin { r.set d v with flags := flagsOf v o o }
  | .mul src =>
    let p := (r.gpr .eax).toNat * (r.gpr src).toNat
    let lo := UInt32.ofNat p
    let o := decide (2 ^ 32 ≤ p)
    fin { (r.set .eax lo).set .edx (UInt32.ofNat (p / 2 ^ 32)) with flags := flagsOf lo o o }
  | .div src =>
    let dv := (r.gpr src).toNat
    let n := (r.gpr .edx).toNat * 2 ^ 32 + (r.gpr .eax).toNat
    if dv = 0 then none
    else if n / dv < 2 ^ 32 then
      fin ((r.set .eax (UInt32.ofNat (n / dv))).set .edx (UInt32.ofNat (n % dv)))
    else none
  | .shiftI op d k => shift op d (k.toUInt32 &&& 31)
  | .shiftCL op d => shift op d (r.gpr .ecx &&& 31)
  | .setcc c d => fin (r.setByte d (if c.eval r.flags then 1 else 0))
  | .movzx d src => fin (r.set d (r.byte src))
  | .jcc c rel => some (s.jump (if c.eval r.flags then next + rel else next))
  | .jcc8 c rel => some (s.jump (if c.eval r.flags then next + sext8 rel else next))
  | .jmp rel => some (s.jump (next + rel))
  | .jmp8 rel => some (s.jump (next + sext8 rel))
  | .call rel =>
    let sp := r.gpr .esp - 4
    (s.mem.writeWord (addr sp) 4 next.toUInt64).map fun mem' =>
      { s with mem := mem', regs := { r.set .esp sp with eip := next + rel } }
  | .ret =>
    (s.mem.readWord (addr (r.gpr .esp)) 4).map fun a =>
      s.withRegs { r.set .esp (r.gpr .esp + 4) with eip := a.toUInt32 }
  | .push src =>
    let sp := r.gpr .esp - 4
    (s.mem.writeWord (addr sp) 4 (r.gpr src).toUInt64).map fun mem' =>
      { s with mem := mem', regs := { r.set .esp sp with eip := next } }
  | .pop d =>
    (s.mem.readWord (addr (r.gpr .esp)) 4).bind fun v =>
      fin ((r.set .esp (r.gpr .esp + 4)).set d v.toUInt32)
  | .int80 => (trap s).map fun s' => s'.withRegs { s'.regs with eip := next }

end Millipede.X86
