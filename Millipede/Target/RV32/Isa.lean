module

public import Millipede.Target.RV32.Laws
public import Millipede.Target.Abi

@[expose] public section

/-!
# RV32 as an ISA, and its Linux ABI

`isa b` packages the RV32 model in base configuration `b` as an instance of the shared ISA
interface. Its instructions are `Instr`, its register file is `Regs` with `sp` as register `x2`,
and every instruction is 4 bytes long. It encodes an instruction valid in `b` as `bytes i` and
refuses the others, decodes with `decode b`, executes with `exec`, and gives the frame law over the
register locations `Loc`. The theorem `laws b` proves the laws of the interface for both
configurations.

`linux` is the Linux ABI on RV32I, under which `qemu-riscv32` runs the model's programs. A system
call takes its number in `a7` and its arguments in `a0` to `a5` and returns its result in `a0`,
truncated to 32 bits, with the numbers of the generic table, 63 for `read`, 64 for `write` and 93
for `exit`, while 94 for `exit_group` is also accepted as `exit`, since a single-threaded process
ends the same way under both. At process entry every register except `sp` is zero, the stack lies
below `rv32LinuxStackTop`, and segments are laid out in pages of 4 KiB. RV32E has no Linux ABI,
since its call number register `a7` is `x17`, which RV32E lacks.
-/

namespace Millipede.RV32

open Millipede.RV64 (Reg)

/-- The RV32 ISA model in base configuration `b`. -/
def isa (b : Base) : Isa where
  Instr := Instr
  Regs := Regs
  pc r := r.pc.toUInt64
  sp r := (r.x Reg.sp).toUInt64
  maxLen := 4
  encode i := if i.valid b then some (bytes i) else none
  decode := decode b
  exec := exec
  Loc := Loc
  get := Loc.get
  regWrites := Instr.regWrites
  memWrites := Instr.memWrites
  isTrap := Instr.isTrap

theorem isa_encode {b : Base} {i : Instr} {bs : List UInt8} (h : (isa b).encode i = some bs) :
    i.valid b = true ∧ bs = bytes i := by
  simp only [isa] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-- The RV32 model satisfies the laws of the ISA interface in both base configurations. -/
theorem laws (b : Base) : (isa b).Laws where
  call_sp _ _ _ _ _ _ hc _ := by cases hc
  decode_encode i bs rest h := by
    obtain ⟨hv, rfl⟩ := isa_encode h
    exact (bytes_length (i : Instr)) ▸ decode_encode hv rest
  encode_length i bs h := by
    obtain ⟨-, rfl⟩ := isa_encode h
    exact (bytes_length (i : Instr)) ▸ ⟨by decide, Nat.le_refl 4⟩
  decode_length _ _ _ h := decode_length h
  exec_respects trap i n s s' ht h := exec_respects trap i n s s' ht h
  get_ext _ _ h := regs_ext h
  exec_regs _ _ n _ _ hi h := exec_regs (n := n) hi h
  exec_bytes _ _ n _ _ hi h := exec_bytes (n := n) hi h
  exec_world _ _ n _ _ hi h := exec_world (n := n) hi h
  exec_trap _ _ n _ _ hi h := exec_trap (n := n) hi h

/-! ## The Linux system-call ABI -/

/-- The RV32 Linux stack top of the model, `0x7F000000`, which lies below the end of user space
of RV32 Linux. As on the other targets, address randomisation is not modelled, and compiled code
never observes addresses. -/
def rv32LinuxStackTop : UInt64 := 0x7F000000

/-- The registers at process entry, which are zero except `sp` and `pc`. -/
def entryRegs (entry sp : UInt64) : Regs :=
  ⟨fun k => if k = Reg.sp then sp.toUInt32 else 0, entry.toUInt32⟩

/-- The registers of a Linux system call: the number in `a7`, argument `i` in `a0 + i` and the
result in `a0`. -/
def linuxRegs : LinuxRegs (isa .i) :=
  ⟨fun r => (r.get Reg.a7).toUInt64, fun i r => (r.get (BitVec.ofNat 5 (10 + i))).toUInt64,
    fun v r => r.set Reg.a0 v.toUInt32⟩

/-- The RV32 Linux ABI. `exit_group`, number 94, is read as `exit`. -/
def linux : Abi (isa .i) :=
  let base := Abi.linux 12 rv32LinuxStackTop entryRegs LinuxNums.a64 linuxRegs
  { base with
    sysCall := fun s =>
      if s.regs.get Reg.a7 = 94 then some (⟨"exit", [(s.regs.get Reg.a0).toUInt64], [], []⟩, true)
      else base.sysCall s }

end Millipede.RV32
