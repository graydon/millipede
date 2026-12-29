module

public import Millipede.Target.X64.AsmRuns
public import Millipede.Backend.FixedAsmRuns
public import Millipede.Backend.SelRuns

/-!
# Runs of the machine over selected code

The facts about x86-64's steps that the laws of selection use: a machine step keeps the code
(`MemKept.of_step`), and a plain instruction does not read `rip` (`execPlain_withRip`).
-/

namespace Millipede.X64

open Millipede.Backend

/-! ## Code stays placed -/

/-- A change of memory that keeps the code, as `SelTarget.MemKept` says. -/
public abbrev MemKept :=
  SelTarget.MemKept

/-- A store, defined or not, keeps the code, the exit status, and the world. -/
public theorem MemKept.of_storeAt {state next : MachState} {count addr : Nat}
    {value : Option (BitVec 64)} (hstore : state.storeAt count addr value = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus ∧ next.world = state.world := by
  unfold MachState.storeAt storeWord at hstore
  split at hstore <;> (try split at hstore) <;>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, reduceCtorEq] at hstore
  all_goals
    first
    | ( obtain ⟨_, rfl, rfl⟩ := hstore
        exact
          ⟨SelTarget.MemKept.of_writeBytes _ (by assumption) (by simp [Memory.natBytes]), rfl, rfl⟩)
    | ( obtain ⟨_, h, _⟩ := hstore
        exact h.elim)
    | ( subst hstore
        exact ⟨SelTarget.MemKept.refl _, rfl, rfl⟩)

/-- A push keeps the code, the exit status, and the world. -/
public theorem MemKept.of_pushOpt {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus ∧ next.world = state.world := by
  simp only [MachState.pushOpt, bind, Option.bind_eq_some_iff] at hpush
  obtain ⟨_, -, hstored⟩ := hpush
  have kept := MemKept.of_storeAt hstored
  exact kept

/-- A plain instruction keeps the code, the exit status, and the world. -/
public theorem MemKept.of_execPlain {state next : MachState} {nextRip : BitVec 64} {instr : Instr}
    (hexec : execPlain state nextRip instr = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus ∧ next.world = state.world := by
  cases instr <;>
    simp only [execPlain, MachState.store, MachState.pop, MachState.setReg, MachState.setRegOpt,
      bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hexec
  case div src =>
    split at hexec
    · cases hrax : state.regs .rax <;> simp [hrax] at hexec
    · cases hsrc : state.regs src <;> simp [hsrc] at hexec
      cases hrax : state.regs .rax <;> simp [hrax] at hexec
      obtain ⟨_, rfl⟩ := hexec
      exact ⟨SelTarget.MemKept.refl _, rfl, rfl⟩
  all_goals grind [SelTarget.MemKept.refl, MemKept.of_storeAt, MemKept.of_pushOpt]

/-- Inputs to `SyscallSpec.perform` at word width `width`. This is data. -/
private structure PerformInput (width : Nat) where
  /-- system call specification -/
  spec : SyscallSpec
  /-- oracle answering external calls -/
  oracle : Oracle
  /-- event log before the call -/
  world : World
  /-- memory before the call -/
  mem : Memory
  /-- system call number and argument words -/
  args : List (Word width)

/-- A system call as the shared model makes it keeps the code. -/
private theorem MemKept.of_perform {width : Nat} {inp : PerformInput width}
    {out : CallOutcome width}
    (hperform : inp.spec.perform inp.oracle inp.world inp.mem inp.args = some out) :
    MemKept inp.mem out.mem := by
  unfold SyscallSpec.perform at hperform
  split at hperform
  · cases hperform
  · simp only at hperform
    split at hperform
    · rename_i haccess
      cases hperform
      split
      · exact SelTarget.MemKept.refl _
      · rename_i buf hout
        exact
          SelTarget.MemKept.of_writeBytes _
            (SyscallBuffers.writes_writable haccess buf (by simp [SyscallBuffers.writes, hout]))
            (List.length_take_le _ _)
    · cases hperform

/-- Inputs to `linuxSyscall` on x86-64. This is data. -/
public structure SyscallInput where
  /-- system call specification -/
  spec : SyscallSpec
  /-- oracle answering external calls -/
  oracle : Oracle
  /-- event log before the system call -/
  world : World
  /-- memory before the system call -/
  mem : Memory
  /-- register file before the system call -/
  regs : Reg → Option (BitVec 64)

/-- A system call on the machine keeps the code. -/
public theorem MemKept.of_linuxSyscall {inp : SyscallInput} {effect : SyscallEffect}
    (hcall : linuxSyscall inp.spec inp.oracle inp.world inp.mem inp.regs = some effect) :
    MemKept inp.mem effect.mem := by
  simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hcall
  obtain ⟨_, _, h1⟩ := hcall
  obtain ⟨_, _, h2⟩ := h1
  obtain ⟨_, _, h3⟩ := h2
  obtain ⟨out, hout, h4⟩ := h3
  obtain ⟨_, _, rfl⟩ := h4
  exact MemKept.of_perform (inp := ⟨inp.spec, inp.oracle, inp.world, inp.mem, _⟩) hout

/-- Writing the answer of a call of C over buffers that may be written keeps the code. -/
private theorem MemKept.of_writeBuffers (args : List Nat) :
    ∀ (bufs : List Buffer) (state : MachState) (out : List UInt8),
      (∀ buf ∈ bufs, state.mem.writable (buf.addr args) buf.len = true) →
        MemKept state.mem (state.writeBuffers args bufs out).mem
  | [], _, _, _ => SelTarget.MemKept.refl _
  | buf :: bufs, state, out, hwritable => by
    simp only [MachState.writeBuffers]
    have hfirst :=
      SelTarget.MemKept.of_writeBytes (out.take buf.len) (hwritable buf (List.mem_cons_self ..))
        (List.length_take_le _ _)
    refine
      hfirst.trans
        (MemKept.of_writeBuffers args bufs
          { state.markBytes (buf.addr args) buf.len false with
            mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) }
          _ fun other hother => ?_)
    rw [(SelTarget.access_of_regions hfirst.regions _ _).2]
    exact hwritable other (List.mem_cons_of_mem _ hother)

/-- A call of C keeps the code. -/
private theorem MemKept.of_callC {env : MachEnv} {state next : MachState} {entry : CEntry}
    {nextRip : BitVec 64} (hcall : callC env state entry nextRip = some next) :
    MemKept state.mem next.mem := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at hcall
  obtain ⟨rsp, -, h1⟩ := hcall
  obtain ⟨regArgs, -, h2⟩ := h1
  obtain ⟨stackArgs, -, h3⟩ := h2
  obtain ⟨pushed, hpushed, hrest⟩ := h3
  split at hrest
  · cases hrest
  · rename_i hok
    simp only [Option.some.injEq] at hrest
    subst hrest
    have hpush := (MemKept.of_pushOpt hpushed).1
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
      Bool.not_eq_false] at hok
    refine hpush.trans ?_
    have hwritable := fun buf hbuf =>
      (SelTarget.access_of_regions hpush.regions _ _).2.trans
        (SyscallBuffers.writes_writable hok.1.2 buf hbuf)
    split <;> (try split) <;> exact MemKept.of_writeBuffers _ _ pushed _ hwritable

/-- A step of the machine keeps the code. -/
public theorem MemKept.of_step {env : MachEnv} {state next : MachState}
    (hstep : step env state = some next) : MemKept state.mem next.mem := by
  simp only [step, bind] at hstep
  split at hstep
  · simp at hstep
  simp only [Option.bind_eq_some_iff] at hstep
  obtain ⟨_, _, hexec⟩ := hstep
  unfold exec at hexec
  split at hexec <;> try simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hexec
  · obtain ⟨effect, heffect, hrest⟩ := hexec
    split at hrest <;> cases hrest
    exact
      MemKept.of_linuxSyscall (inp :=
        ⟨env.syscalls, env.oracle, state.world, state.mem, state.regs⟩) heffect
  · exact (MemKept.of_execPlain hexec).1
  all_goals
    first
    | ( subst hexec
        exact SelTarget.MemKept.refl _)
    | ( obtain ⟨_, _, rfl⟩ := hexec
        exact SelTarget.MemKept.refl _)
    | skip
  split at hexec
  · exact MemKept.of_callC hexec
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hexec
    obtain ⟨_, hpushed, rfl⟩ := hexec
    exact (MemKept.of_pushOpt hpushed).1

/-! ## Selected code on the machine -/

/-- A plain instruction does not read `rip`, only the next address it is given. -/
public theorem execPlain_withRip (state : MachState) (rip next : BitVec 64) (instr : Instr) :
    execPlain { state with rip } next instr = execPlain state next instr := by
  cases instr
  case push
    src =>
    simp only [execPlain, MachState.pushOpt, MachState.storeAt, MachState.setReg, bind,
      Option.bind_assoc]
    cases state.regs .rsp <;> cases state.regs src <;>
      simp only [Option.bind_none, Option.bind_some, Option.bind_assoc] <;>
      first
      | rfl
      |
        (split <;> rename_i hwrite <;>
            simp only [hwrite, ↓reduceIte, Option.bind_some, Option.bind_none] <;>
            rfl)
  all_goals
    first
    | rfl
    | ( simp only [execPlain, MachState.store, MachState.storeAt, MachState.pop, MachState.addr,
          bind, Option.bind_assoc]
        rfl)
    | ( simp only [execPlain, bind]
        congr 1
        funext a
        congr 1
        funext b
        split <;> rfl)
    | ( simp only [execPlain, bind]
        congr 1
        funext a
        split <;> rfl)

/-- A push keeps the exit status. -/
public theorem MachState.pushOpt_exitStatus {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) : next.exitStatus = state.exitStatus :=
  (MemKept.of_pushOpt hpush).2.1

end Millipede.X64
