module

public import Millipede.Target.M68k.Laws
public import Millipede.Target.Abi

@[expose] public section

/-!
# The 68020 as an ISA, and its Linux ABI

`isa` packages the 68020 model as an instance of the shared ISA interface. Its instructions are
`Instr`, its register file is `Regs` with `sp` as `a7`, and an instruction is 2 to 10 bytes long.
It encodes a valid instruction as `bytes i` and refuses the others, decodes with `decode`,
executes with `exec`, and gives the frame law over the register locations `Loc`. The theorem
`laws` proves the laws of the interface for this model.

`linux` is the Linux ABI of m68k, under which `qemu-m68k` runs the model's programs. A system
call takes its number in `d0` and its arguments in `d1` to `d5` and returns its result in `d0`,
with the numbers 3 for `read`, 4 for `write` and 1 for `exit`, while 247 for `exit_group` is also
accepted as `exit`, since a single-threaded process ends the same way under both. A result is
truncated to 32 bits. At process entry every register except `a7` is zero, the condition codes
are clear and `pc` is the entry address. The stack lies below `m68kLinuxStackTop`, and segments
are laid out in pages of 4 KiB.
-/

namespace Millipede.M68k

/-- The 68020 ISA model. -/
def isa : Isa where
  Instr := Instr
  Regs := Regs
  pc r := r.pc.toUInt64
  sp r := (r.a 7).toUInt64
  maxLen := 10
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

/-- An instruction is one to five words long. -/
theorem words_length (i : Instr) : 0 < (words i).length ∧ (words i).length ≤ 5 := by
  have hext (e : Ea) (sz : Size) : (e.ext sz).length ≤ 2 := by
    cases e <;> simp only [Ea.ext] <;> (try split) <;> simp
  have hd (d : Disp) : d.enc.2.length ≤ 2 := by cases d <;> simp [Disp.enc]
  simp only [words, List.length_cons]
  cases i <;> simp only [extWords] <;> (try split) <;>
    (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
    grind

/-- The 68020 model satisfies the laws of the ISA interface. -/
theorem laws : isa.Laws where
  call_sp _ _ _ _ _ _ hc _ := by cases hc
  decode_encode i bs rest h := by
    obtain ⟨hv, rfl⟩ := isa_encode h
    exact decode_encode hv rest
  encode_length i bs h := by
    obtain ⟨-, rfl⟩ := isa_encode h
    have := words_length (i : Instr)
    have := bytes_length (i : Instr)
    show 0 < (bytes (i : Instr)).length ∧ (bytes (i : Instr)).length ≤ 10
    omega
  decode_length _ _ _ h := decode_length h
  exec_respects trap i n s s' ht h := exec_respects trap i n s s' ht h
  get_ext _ _ h := regs_ext h
  exec_regs _ _ n _ _ hi h := exec_regs (n := n) hi h
  exec_bytes _ _ n _ _ hi h := exec_bytes (n := n) hi h
  exec_world _ _ n _ _ hi h := exec_world (n := n) hi h
  exec_trap _ _ n _ _ hi h := exec_trap (n := n) hi h

/-! ## The Linux system-call ABI -/

/-- The m68k Linux stack top of the model, `0x7F000000`, which lies well below the end of user
space. As on the other targets, address randomisation is not modelled, and compiled code never
observes addresses. -/
def m68kLinuxStackTop : UInt64 := 0x7F000000

/-- The registers at process entry, which are zero except `a7`, with clear condition codes and
`pc` the entry address. -/
def entryRegs (entry sp : UInt64) : Regs :=
  ⟨fun _ => 0, fun k => if k = 7 then sp.toUInt32 else 0, entry.toUInt32,
    ⟨false, false, false, false, false⟩⟩

/-- The registers of a Linux system call. -/
def linuxRegs : LinuxRegs isa :=
  ⟨fun r => (r.d 0).toUInt64, fun i r => (r.d (BitVec.ofNat 3 (i + 1))).toUInt64,
    fun v r => r.setD 0 v.toUInt32⟩

/-- The m68k Linux ABI. `exit_group`, number 247, is read as `exit`. -/
def linux : Abi isa :=
  let base := Abi.linux 12 m68kLinuxStackTop entryRegs ⟨3, 4, 1⟩ linuxRegs
  { base with
    sysCall := fun s =>
      if (s.regs.d 0) = 247 then some (⟨"exit", [(s.regs.d 1).toUInt64], [], []⟩, true)
      else base.sysCall s }

end Millipede.M68k
