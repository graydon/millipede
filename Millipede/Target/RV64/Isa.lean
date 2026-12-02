module

public import Millipede.Target.RV64.Laws
public import Millipede.Target.Abi

@[expose] public section

/-!
# RV64 as an ISA, and its Linux ABI

`isa` packages the RV64 model as an instance of the shared ISA interface. Its instructions are
`Instr`, its register file is `Regs` with `sp` as register `x2`, and every instruction is 4 bytes
long. It encodes an encodable instruction as `bytes i` and refuses the others, decodes with
`decode`, executes with `exec`, and gives the frame law over the register locations `Loc`. The
theorem `laws` proves the laws of the interface for this model.

`linux` is the Linux ABI on RV64. A system call takes its number in `a7` and its arguments in
`a0` to `a5` and returns its result in `a0`, with the numbers of the generic table that arm64
also uses, 63 for `read`, 64 for `write` and 93 for `exit`. At process entry every register
except `sp` is zero, the stack lies below `rv64LinuxStackTop`, and segments are laid out in pages
of 4 KiB.
-/

namespace Millipede.RV64

/-- The RV64 ISA model. -/
def isa : Isa where
  Instr := Instr
  Regs := Regs
  pc r := r.pc
  sp r := r.x Reg.sp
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

/-- The RV64 model satisfies the laws of the ISA interface. -/
theorem laws : isa.Laws where
  call_sp _ _ _ _ _ _ hc _ := by cases hc
  decode_encode i bs rest h := by
    obtain ⟨hv, rfl⟩ := isa_encode h
    exact (bytes_length (i : Instr)) ▸ decode_encode hv rest
  encode_length i bs h := by
    obtain ⟨-, rfl⟩ := isa_encode h
    exact (bytes_length (i : Instr)) ▸ ⟨by decide, by decide⟩
  decode_length _ _ _ h := decode_length h
  exec_respects trap i n s s' ht h := exec_respects trap i n s s' ht h
  get_ext _ _ h := regs_ext h
  exec_regs _ _ n _ _ hi h := exec_regs (n := n) hi h
  exec_bytes _ _ n _ _ hi h := exec_bytes (n := n) hi h
  exec_world _ _ n _ _ hi h := exec_world (n := n) hi h
  exec_trap _ _ n _ _ hi h := exec_trap (n := n) hi h

/-! ## The Linux system-call ABI -/

/-- The RV64 Linux stack top of the model, `2^38 - 2^12`, which is the end of the 38-bit user
address space of Sv39, the smallest configuration, less one page. As on the other targets,
address randomisation is not modelled, and compiled code never observes addresses. -/
def rv64LinuxStackTop : UInt64 := 0x3ffffff000

/-- The registers at process entry, which are zero except `sp` and `pc`. -/
def entryRegs (entry sp : UInt64) : Regs := ⟨fun k => if k = Reg.sp then sp else 0, entry⟩

/-- The RV64 Linux ABI. A system call takes its number in `a7` and its arguments in `a0` to `a5`,
returns its result in `a0`, and keeps every other register. -/
def linux : Abi isa :=
  Abi.linux 12 rv64LinuxStackTop entryRegs LinuxNums.a64
    ⟨fun r => r.get Reg.a7, fun i r => r.get (BitVec.ofNat 5 (10 + i)), fun v r => r.set Reg.a0 v⟩

end Millipede.RV64
