module

public import Millipede.Target.Thumb.Laws
public import Millipede.Target.Abi

@[expose] public section

/-!
# Thumb-2 as an ISA, and its Linux ABI

`isa` packages the Thumb-2 model as an instance of the shared ISA interface. Its instructions are
`Instr`, its register file is `Regs` with `sp` as `r13`, and an instruction is 2 or 4 bytes long.
It encodes a valid instruction as `bytes i` and refuses the others, decodes with `decode`,
executes with `exec`, and gives the frame law over the register locations `Loc`. The theorem
`laws` proves the laws of the interface for this model.

`linux` is the Linux ABI of 32-bit ARM with the EABI system-call convention, under which
`qemu-arm` runs the model's programs. A system call takes its number in `r7` and its arguments
in `r0` to `r6` and returns its result in `r0`, with the numbers 3 for `read`, 4 for `write`,
and 1 for `exit`, while 248 for `exit_group` is also accepted as `exit`, since a single-threaded
process ends the same way under both. A result is truncated to 32 bits. At process entry every
register except `sp` is zero, the flags are clear, and `pc` is the entry address with bit 0
flipped, so an entry address with bit 0 set starts Thumb code at the even address below it,
while one with bit 0 clear, which would start ARM code, gives an odd `pc` on which the machine is
stuck. The stack lies below `thumbLinuxStackTop`, and segments are laid out in pages of 4 KiB.
-/

namespace Millipede.Thumb

/-- The Thumb-2 ISA model. -/
def isa : Isa where
  Instr := Instr
  Regs := Regs
  pc r := r.pc.toUInt64
  sp r := (r.r Reg.sp).toUInt64
  maxLen := 4
  encode i := if i.valid then some (bytes i) else none
  decode := decode
  exec := exec
  Loc := Loc
  get := Loc.get
  regWrites := Instr.regWrites
  memWrites := Instr.memWrites
  isTrap := Instr.isTrap

theorem isa_encode {i : Instr} {bs : List UInt8} (h : isa.encode i = some bs) :
    i.valid = true ∧ bs = bytes i := by
  simp only [isa] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem bytes_bounds (i : Instr) : 0 < (bytes i).length ∧ (bytes i).length ≤ 4 := by
  rw [bytes_length]; unfold Instr.len; split <;> decide

/-- The Thumb-2 model satisfies the laws of the ISA interface. -/
theorem laws : isa.Laws where
  call_sp _ _ _ _ _ _ hc _ := by cases hc
  decode_encode i bs rest h := by
    obtain ⟨hv, rfl⟩ := isa_encode h
    exact (bytes_length i) ▸ decode_encode hv rest
  encode_length i bs h := by
    obtain ⟨-, rfl⟩ := isa_encode h
    exact bytes_bounds i
  decode_length _ _ _ h := decode_length h
  exec_respects trap i n s s' ht h := exec_respects trap i n s s' ht h
  get_ext _ _ h := regs_ext h
  exec_regs _ _ n _ _ hi h := exec_regs (n := n) hi h
  exec_bytes _ _ n _ _ hi h := exec_bytes (n := n) hi h
  exec_world _ _ n _ _ hi h := exec_world (n := n) hi h
  exec_trap _ _ n _ _ hi h := exec_trap (n := n) hi h

/-! ## The Linux system-call ABI -/

/-- The 32-bit ARM Linux stack top of the model, `0x7F000000`, which lies below the end of user
space under the 3G/1G and 2G/2G splits of the kernel's address space. As on the other targets,
address randomisation is not modelled, and compiled code never observes addresses. -/
def thumbLinuxStackTop : UInt64 := 0x7F000000

/-- The registers at process entry, which are zero except `sp`, with clear flags and `pc` the
entry address with bit 0 flipped. -/
def entryRegs (entry sp : UInt64) : Regs :=
  ⟨fun k => if k = Reg.sp then sp.toUInt32 else 0, entry.toUInt32 ^^^ 1, ⟨false, false, false, false⟩⟩

/-- The EABI registers of a Linux system call. -/
def linuxRegs : LinuxRegs isa :=
  ⟨fun r => (r.r 7).toUInt64, fun i r => (r.r (BitVec.ofNat 4 i)).toUInt64,
    fun v r => r.set 0 v.toUInt32⟩

/-- The 32-bit ARM Linux ABI with the EABI convention. `exit_group`, number 248, is read as
`exit`. -/
def linux : Abi isa :=
  let base := Abi.linux 12 thumbLinuxStackTop entryRegs ⟨3, 4, 1⟩ linuxRegs
  { base with
    sysCall := fun s =>
      if (s.regs.r 7) = 248 then some (⟨"exit", [(s.regs.r 0).toUInt64], [], []⟩, true)
      else base.sysCall s }

end Millipede.Thumb
