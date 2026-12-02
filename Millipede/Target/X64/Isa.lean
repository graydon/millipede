module

public import Millipede.Target.X64.Laws
public import Millipede.Target.Isa

@[expose] public section

/-!
# x64 as an `Isa`

`X64.isa` packages the x64 model as an `Isa`, with `rip` as the program counter, `rsp` as the
stack pointer, instructions of at most 15 bytes, the encoder `some ∘ encode` because every
instruction of the subset is encodable, the decoder and `exec`, and the register locations and
write sets of the frame law. `X64.laws` proves the generic laws for it, the frame law included.
-/

namespace Millipede.X64

/-- The x64 ISA model. -/
def isa : Isa where
  Instr := Instr
  Regs := Regs
  pc r := r.rip
  sp r := r.gpr .rsp
  maxLen := 15
  encode i := some (encode i)
  decode := decode
  exec := exec
  Loc := XLoc
  get := XLoc.get
  regWrites := Instr.regWrites
  memWrites := Instr.memWrites
  isTrap := Instr.isTrap
  callTarget i n r := match i with
    | .call rel => some (r.rip + UInt64.ofNat n + sext32 rel)
    | _ => none

/-- Pushing a word moves `rsp`. -/
theorem push_rsp_ne (r : Regs) : (r.set .rsp (r.gpr .rsp - 8)).gpr .rsp ≠ r.gpr .rsp := by
  rw [Regs.set_gpr_same]; intro h
  have := congrArg (· + 8) h; simp at this

/-- The x64 model satisfies the ISA laws. -/
theorem laws : isa.Laws where
  decode_encode i bs rest h := by
    cases h; exact decode_encode i rest
  encode_length i bs h := by
    cases h; exact encode_length i
  decode_length _ _ _ h := decode_length h
  exec_respects trap i n s s' ht h := exec_respects trap i n s s' ht h
  get_ext _ _ h := regs_ext h
  exec_regs _ _ _ _ _ hi h := exec_regs hi h
  exec_bytes _ _ _ _ _ hi h := exec_bytes hi h
  exec_world _ _ _ _ _ hi h := exec_world (ne_syscall hi) h
  exec_trap _ _ _ _ _ hi h := exec_trap hi h
  call_sp trap i n s s' t hc h := by
    cases i <;> simp [isa] at hc
    simp only [isa, exec] at h
    cases hm : store64 s.mem (s.regs.gpr .rsp - 8) (s.regs.rip + UInt64.ofNat n) <;>
      simp only [hm, Option.map_none, Option.map_some] at h <;> cases h
    exact push_rsp_ne s.regs

/-- `call rel32` moves `rip` to its target. -/
theorem callLaws : isa.CallLaws where
  exec_call trap i n s s' t hc h := by
    cases i <;> simp [isa] at hc
    simp only [isa, exec] at h
    cases hm : store64 s.mem (s.regs.gpr .rsp - 8) (s.regs.rip + UInt64.ofNat n) <;>
      simp only [hm, Option.map_none, Option.map_some] at h <;> cases h
    simpa [isa] using hc

end Millipede.X64
