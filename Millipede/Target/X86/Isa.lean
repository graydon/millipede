module

public import Millipede.Target.X86.Laws
public import Millipede.Target.Abi

@[expose] public section

/-!
# i386 as an ISA, and its Linux ABI

`isa` packages the i386 model as an instance of the shared ISA interface, with `eip` as the
program counter and `esp` as the stack pointer, both read zero-extended, instructions of at most
15 bytes, the encoder `some ∘ encode` because every instruction of the subset is encodable, the
decoder and `exec`, and the register locations and write sets of the frame law. The theorem
`laws` proves the laws of the interface for this model.

`linux` is the Linux ABI of i386 with the system-call instruction `int 0x80`, under which
`qemu-i386` runs the model's programs. A system call takes its number in `eax` and its arguments
in `ebx`, `ecx`, `edx`, `esi`, `edi` and `ebp`, and returns its result in `eax`, with the
numbers 3 for `read`, 4 for `write` and 1 for `exit`, while 252 for `exit_group` is also
accepted as `exit`, since a single-threaded process ends the same way under both. A result is
truncated to 32 bits. At process entry every register except `esp` is zero, the flags are clear
and `eip` is the entry address. The stack lies below `x86LinuxStackTop`, and segments are laid
out in pages of 4 KiB.
-/

namespace Millipede.X86

/-- The i386 ISA model. -/
def isa : Isa where
  Instr := Instr
  Regs := Regs
  pc r := r.eip.toUInt64
  sp r := (r.gpr .esp).toUInt64
  maxLen := 15
  encode i := some (encode i)
  decode := decode
  exec := exec
  Loc := Loc
  get := Loc.get
  regWrites := Instr.regWrites
  memWrites := Instr.memWrites
  isTrap := Instr.isTrap

/-- The i386 model satisfies the laws of the ISA interface. -/
theorem laws : isa.Laws where
  call_sp _ _ _ _ _ _ hc _ := by cases hc
  decode_encode i bs rest h := by
    cases h; exact decode_encode i rest
  encode_length i bs h := by
    cases h; exact encode_length i
  decode_length _ _ _ h := decode_length h
  exec_respects trap i n s s' ht h := exec_respects trap i n s s' ht h
  get_ext _ _ h := regs_ext h
  exec_regs _ _ _ _ _ hi h := exec_regs hi h
  exec_bytes _ _ _ _ _ hi h := exec_bytes hi h
  exec_world _ _ _ _ _ hi h := exec_world hi h
  exec_trap _ _ _ _ _ hi h := exec_trap hi h

/-! ## The Linux system-call ABI -/

/-- The i386 Linux stack top of the model, `0x7F000000`, which lies below the end of user space
under every split of the kernel's address space. As on the other targets, address randomisation
is not modelled, and compiled code never observes addresses. -/
def x86LinuxStackTop : UInt64 := 0x7F000000

/-- The registers at process entry, which are zero except `esp`, with clear flags and `eip` the
entry address. -/
def entryRegs (entry sp : UInt64) : Regs :=
  ⟨fun k => if k = .esp then sp.toUInt32 else 0, entry.toUInt32, ⟨false, false, false, false⟩⟩

/-- The argument registers of a system call, in order. -/
def argRegs : List Reg := [.ebx, .ecx, .edx, .esi, .edi, .ebp]

/-- The registers of an i386 Linux system call. -/
def linuxRegs : LinuxRegs isa :=
  ⟨fun r => (r.gpr .eax).toUInt64, fun i r => (r.gpr (argRegs.getD i .ebp)).toUInt64,
    fun v r => r.set .eax v.toUInt32⟩

/-- The i386 Linux ABI. `exit_group`, number 252, is read as `exit`. -/
def linux : Abi isa :=
  let base := Abi.linux 12 x86LinuxStackTop entryRegs ⟨3, 4, 1⟩ linuxRegs
  { base with
    sysCall := fun s =>
      if s.regs.gpr .eax = 252 then some (⟨"exit", [(s.regs.gpr .ebx).toUInt64], [], []⟩, true)
      else base.sysCall s }

end Millipede.X86
