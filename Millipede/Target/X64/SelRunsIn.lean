module

public import Millipede.Target.X64.SelSim

/-!
# Runs of selected code on the machine

`CodeStepsIn.machine` turns a run of `stepCode` over the selected instructions of a function into
a run of the machine over its placed bytes, which keeps `rsp` within the bounds the run keeps it in.
It applies `assembledRuns` at each step, and the two facts that let it go on are proved here: a
machine step writes no byte that may not be written and keeps the regions, so placed code stays
placed, `CodeIn.of_kept`, and a plain instruction keeps the exit status, so the process keeps
running. `stepCode_withRip` shows that `stepCode` does not read `rip`, so each step may start at
the address of its instruction.

The file also joins runs of the machine, `stepN_add`, and their bounds on `rsp`,
`RspWithin.append`.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

/-! ## Runs of the machine -/

/-- Running `first` steps and then `second` more is running `first + second` steps. -/
theorem stepN_add (env : MachEnv) (first second : Nat) (state : MachState) :
    stepN env (first + second) state = (stepN env first state).bind (stepN env second) := by
  induction first generalizing state with
  | zero => simp [stepN]
  | succ first ih =>
    rw [Nat.succ_add]
    simp only [stepN]
    cases step env state <;> simp [ih]

/-- `rsp` holds a value in `[low, high]`. -/
def RspIn (low high : Nat) (state : MachState) : Prop :=
  ∃ rsp : BitVec 64, state.regs .rsp = some rsp ∧ low ≤ rsp.toNat ∧ rsp.toNat ≤ high

/-- A run of no steps keeps `rsp` in bounds when its state does. -/
theorem RspWithin.zero {env : MachEnv} {state : MachState} {low high : Nat}
    (hin : RspIn low high state) : RspWithin env state 0 low high := by
  intro k reached hk hstep
  obtain rfl : k = 0 := by omega
  simp only [stepN, Option.some.injEq] at hstep
  exact hstep ▸ hin

/-- Two runs that keep `rsp` in bounds join into one. -/
theorem RspWithin.append {env : MachEnv} {state middle : MachState} {first second low high : Nat}
    (hfirst : RspWithin env state first low high) (hmiddle : stepN env first state = some middle)
    (hsecond : RspWithin env middle second low high) :
    RspWithin env state (first + second) low high := by
  intro k reached hk hstep
  by_cases hle : k ≤ first
  · exact hfirst k reached hle hstep
  · obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
    rw [stepN_add, hmiddle, Option.bind_some] at hstep
    exact hsecond rest reached (by omega) hstep

/-! ## Code stays placed -/

/-- A change of memory that keeps the accessible regions and every byte that may not be written,
so code placed in memory stays placed. This is a `Prop`. -/
structure MemKept (before after : Memory) : Prop where
  /-- the regions are the same -/
  regions : after.regions = before.regions
  /-- a byte that may not be written keeps its value -/
  bytes : ∀ addr, before.writable addr 1 = false → after.bytes addr = before.bytes addr

/-- Memory left as it is keeps the code. -/
theorem MemKept.refl (mem : Memory) : MemKept mem mem := ⟨rfl, fun _ _ => rfl⟩

/-- Two steps that keep the code make one. -/
theorem MemKept.trans {first middle last : Memory} (hfirst : MemKept first middle)
    (hsecond : MemKept middle last) : MemKept first last := by
  refine ⟨hsecond.regions.trans hfirst.regions, fun addr hnot => ?_⟩
  have hmid : middle.writable addr 1 = false := by
    simpa [Memory.writable, hfirst.regions] using hnot
  rw [hsecond.bytes addr hmid, hfirst.bytes addr hnot]

/-- Writing bytes into memory that may be written keeps the code. -/
theorem MemKept.of_writeBytes {mem : Memory} {addr count : Nat} (data : List UInt8)
    (hwritable : mem.writable addr count = true) (hlen : data.length ≤ count) :
    MemKept mem (mem.writeBytes addr data) := by
  refine ⟨rfl, fun a hnot => ?_⟩
  simp only [Memory.writeBytes]
  split
  · rename_i hin
    simp only [Memory.writable, List.all_eq_true, List.mem_range] at hwritable hnot
    have := hwritable (a - addr) (by omega)
    rw [show addr + (a - addr) = a by omega] at this
    simp [this] at hnot
  · rfl

/-- A store of a word keeps the code. -/
theorem MemKept.of_storeWord {mem mem' : Memory} {count addr : Nat} {value : BitVec 64}
    (hstore : storeWord mem count addr value = some mem') : MemKept mem mem' := by
  unfold storeWord at hstore
  split at hstore
  · cases hstore
    exact MemKept.of_writeBytes _ (by assumption) (by simp [Memory.natBytes])
  · cases hstore

/-- A store, defined or not, keeps the code. -/
theorem MemKept.of_storeAt {state next : MachState} {count addr : Nat} {value : Option (BitVec 64)}
    (hstore : state.storeAt count addr value = some next) : MemKept state.mem next.mem := by
  unfold MachState.storeAt at hstore
  split at hstore
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hstore
    obtain ⟨mem', hword, rfl⟩ := hstore
    exact MemKept.of_storeWord hword
  · split at hstore
    · cases hstore
      exact MemKept.refl _
    · cases hstore

/-- A push keeps the code. -/
theorem MemKept.of_pushOpt {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) : MemKept state.mem next.mem := by
  simp only [MachState.pushOpt, bind, Option.bind_eq_some_iff] at hpush
  obtain ⟨rsp, -, hstored⟩ := hpush
  have hkept := MemKept.of_storeAt hstored
  exact hkept

/-- A plain instruction keeps the code. -/
theorem MemKept.of_execPlain {state next : MachState} {nextRip : BitVec 64} {instr : Instr}
    (hexec : execPlain state nextRip instr = some next) : MemKept state.mem next.mem := by
  cases instr <;> simp only [execPlain, MachState.store, MachState.pop, MachState.setReg,
    MachState.setRegOpt, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hexec
  case div =>
    split at hexec <;> simp only [Option.bind_eq_some_iff] at hexec <;>
      obtain ⟨_, _, _, _, hif⟩ := hexec <;> split at hif <;> cases hif <;> exact MemKept.refl _
  all_goals grind [MemKept.refl, MemKept.of_storeAt, MemKept.of_pushOpt]

/-- Two memories with the same regions may write the same addresses. -/
theorem writable_of_regions {mem mem' : Memory} (hregions : mem'.regions = mem.regions)
    (addr count : Nat) : mem'.writable addr count = mem.writable addr count := by
  simp [Memory.writable, hregions]

/-- Every buffer a call writes may be written when its buffers are accessible. -/
theorem SyscallBuffers.writes_writable {buffers : SyscallBuffers} {args : List Nat}
    {mem : Memory} (haccess : buffers.accessible args mem = true) :
    ∀ buf ∈ buffers.writes, mem.writable (buf.addr args) buf.len = true := by
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at haccess
  exact haccess.2

/-- A system call as the shared model makes it keeps the code. -/
theorem MemKept.of_perform {width : Nat} {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {mem : Memory} {args : List (Word width)} {out : CallOutcome width}
    (hperform : spec.perform oracle world mem args = some out) : MemKept mem out.mem := by
  unfold SyscallSpec.perform at hperform
  split at hperform
  · cases hperform
  · simp only at hperform
    split at hperform
    · rename_i haccess
      cases hperform
      simp only
      split
      · exact MemKept.refl _
      · rename_i buf hout
        exact MemKept.of_writeBytes _ (SyscallBuffers.writes_writable haccess buf
          (by simp [SyscallBuffers.writes, hout])) (List.length_take_le _ _)
    · cases hperform

/-- A system call on the machine keeps the code. -/
theorem MemKept.of_linuxSyscall {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {mem : Memory} {regs : Reg → Option (BitVec 64)} {effect : SyscallEffect}
    (hcall : linuxSyscall spec oracle world mem regs = some effect) : MemKept mem effect.mem := by
  simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hcall
  obtain ⟨_, _, _, _, _, _, out, hout, _, _, rfl⟩ := hcall
  exact MemKept.of_perform hout

/-- Writing the answer of a call of C over buffers that may be written keeps the code. -/
theorem MemKept.of_writeBuffers (args : List Nat) :
    ∀ (bufs : List Buffer) (state : MachState) (out : List UInt8),
      (∀ buf ∈ bufs, state.mem.writable (buf.addr args) buf.len = true) →
      MemKept state.mem (state.writeBuffers args bufs out).mem
  | [], _, _, _ => MemKept.refl _
  | buf :: bufs, state, out, hwritable => by
    simp only [MachState.writeBuffers]
    have hfirst := MemKept.of_writeBytes (out.take buf.len)
      (hwritable buf (List.mem_cons_self ..)) (List.length_take_le _ _)
    refine hfirst.trans (MemKept.of_writeBuffers args bufs
      { state.markBytes (buf.addr args) buf.len false with
        mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) } _ fun other hother => ?_)
    rw [writable_of_regions hfirst.regions]
    exact hwritable other (List.mem_cons_of_mem _ hother)

/-- A call of C keeps the code. -/
theorem MemKept.of_callC {env : MachEnv} {state next : MachState} {entry : CEntry}
    {nextRip : BitVec 64} (hcall : callC env state entry nextRip = some next) :
    MemKept state.mem next.mem := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at hcall
  obtain ⟨rsp, -, regArgs, -, stackArgs, -, pushed, hpushed, hrest⟩ := hcall
  split at hrest
  · cases hrest
  · rename_i hok
    simp only [Option.some.injEq] at hrest
    subst hrest
    have hpush := MemKept.of_pushOpt hpushed
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      not_or, Bool.not_eq_false] at hok
    refine hpush.trans ?_
    have hwritable := fun buf hbuf => (writable_of_regions hpush.regions _ _).trans
      (SyscallBuffers.writes_writable hok.1.2 buf hbuf)
    split
    · exact MemKept.of_writeBuffers _ _ pushed _ hwritable
    · split
      · exact MemKept.of_writeBuffers _ _ pushed _ hwritable
      · exact MemKept.of_writeBuffers _ _ pushed _ hwritable

/-- A machine instruction keeps the code. -/
theorem MemKept.of_exec {env : MachEnv} {state next : MachState} {nextRip : BitVec 64}
    {instr : MachInstr} (hexec : exec env state nextRip instr = some next) :
    MemKept state.mem next.mem := by
  unfold exec at hexec
  split at hexec
  · simp only [bind, Option.bind_eq_some_iff, pure] at hexec
    obtain ⟨effect, heffect, hrest⟩ := hexec
    split at hrest
    · cases hrest
    · simp only [Option.some.injEq] at hrest
      subst hrest
      exact MemKept.of_linuxSyscall heffect
  · exact MemKept.of_execPlain hexec
  · cases hexec
    exact MemKept.refl _
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hexec
    obtain ⟨_, _, rfl⟩ := hexec
    exact MemKept.refl _
  · simp only at hexec
    split at hexec
    · exact MemKept.of_callC hexec
    · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hexec
      obtain ⟨pushed, hpushed, rfl⟩ := hexec
      have hkept := MemKept.of_pushOpt hpushed
      exact hkept
  · cases hexec
    exact MemKept.refl _

/-- A step of the machine keeps the code. -/
theorem MemKept.of_step {env : MachEnv} {state next : MachState}
    (hstep : step env state = some next) : MemKept state.mem next.mem := by
  simp only [step, bind] at hstep
  split at hstep
  · simp at hstep
  · simp only [Option.bind_eq_some_iff] at hstep
    obtain ⟨_, _, hexec⟩ := hstep
    exact MemKept.of_exec hexec

/-- A run of the machine keeps the code. -/
theorem MemKept.of_stepN {env : MachEnv} :
    ∀ (steps : Nat) {state next : MachState}, stepN env steps state = some next →
      MemKept state.mem next.mem
  | 0, _, _, hrun => by
    simp only [stepN, Option.some.injEq] at hrun
    exact hrun ▸ MemKept.refl _
  | steps + 1, state, _, hrun => by
    simp only [stepN, Option.bind_eq_some_iff] at hrun
    obtain ⟨middle, hstep, hrest⟩ := hrun
    exact (MemKept.of_step hstep).trans (MemKept.of_stepN steps hrest)

/-- Code placed in memory stays placed when the memory keeps the code. -/
theorem CodeIn.of_kept {env : MachEnv} {mem mem' : Memory} {code : List CodePiece}
    (hcode : CodeIn env mem code) (hkept : MemKept mem mem') : CodeIn env mem' code := by
  intro piece hpiece
  have hplaced := hcode piece hpiece
  refine ⟨?_, hplaced.fetchable, fun i hi => ?_, hplaced.noWrap⟩
  · refine Eq.trans ?_ hplaced.bytesAt
    simp only [Memory.readBytes]
    apply List.map_congr_left
    intro i hi
    exact hkept.bytes _ (hplaced.readOnly i (by simpa using hi))
  · rw [writable_of_regions hkept.regions]
    exact hplaced.readOnly i hi

/-! ## Selected code on the machine -/

/-- A plain instruction does not read `rip` from the state, only the address of the next
instruction it is given. -/
theorem execPlain_withRip (state : MachState) (rip next : BitVec 64) (instr : Instr) :
    execPlain { state with rip } next instr = execPlain state next instr := by
  cases instr
  case push src =>
    simp only [execPlain, MachState.pushOpt, MachState.storeAt, MachState.setReg, bind,
      Option.bind_assoc]
    cases state.regs .rsp <;> cases state.regs src <;>
      simp only [Option.bind_none, Option.bind_some, Option.bind_assoc] <;> first
        | rfl
        | (split <;> rename_i hwrite <;>
            simp only [hwrite, ↓reduceIte, Option.bind_some, Option.bind_none] <;> rfl)
  all_goals first
    | rfl
    | (simp only [execPlain, MachState.store, MachState.storeAt, MachState.pop, MachState.addr,
        bind, Option.bind_assoc]; rfl)
    | (simp only [execPlain, bind]; congr 1; funext a; congr 1; funext b; split <;> rfl)
    | (simp only [execPlain, bind]; congr 1; funext a; split <;> rfl)

/-- A store keeps the exit status. -/
theorem MachState.storeAt_exitStatus {state next : MachState} {count addr : Nat}
    {value : Option (BitVec 64)} (hstore : state.storeAt count addr value = some next) :
    next.exitStatus = state.exitStatus := by
  unfold MachState.storeAt at hstore
  split at hstore
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hstore
    obtain ⟨_, _, rfl⟩ := hstore
    rfl
  · split at hstore
    · cases hstore
      rfl
    · cases hstore

/-- A push keeps the exit status. -/
theorem MachState.pushOpt_exitStatus {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) : next.exitStatus = state.exitStatus := by
  simp only [MachState.pushOpt, bind, Option.bind_eq_some_iff] at hpush
  obtain ⟨_, -, hstored⟩ := hpush
  have hsame := MachState.storeAt_exitStatus hstored
  exact hsame

/-- A plain instruction keeps the exit status. -/
theorem execPlain_exitStatus {state next : MachState} {nextRip : BitVec 64} {instr : Instr}
    (hexec : execPlain state nextRip instr = some next) : next.exitStatus = state.exitStatus := by
  cases instr <;> simp only [execPlain, MachState.store, MachState.pop, MachState.setReg,
    MachState.setRegOpt, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hexec
  case div =>
    split at hexec <;> simp only [Option.bind_eq_some_iff] at hexec <;>
      obtain ⟨_, _, _, _, hif⟩ := hexec <;> split at hif <;> cases hif <;> rfl
  all_goals grind [MachState.storeAt_exitStatus, MachState.pushOpt_exitStatus]

/-- `stepCode` does not read `rip`, and leaves it as it was. -/
theorem stepCode_withRip (code : List Instr) (pc : Nat) (state : MachState) (rip : BitVec 64) :
    stepCode code pc { state with rip } =
      (stepCode code pc state).map fun next => { next with state := { next.state with rip } } := by
  unfold stepCode
  split
  · rfl
  · rfl
  · simp only [Option.map_map]
    rfl
  · cases Cond.eval _ state.flags
    · rfl
    · simp only [Option.bind_some]
      split
      · simp only [Option.map_map]
        rfl
      · rfl
  · rfl
  · rename_i instr _ _ _ hret _
    rw [execPlain_withRip, execPlain_rip state rip state.rip instr hret,
      execPlain_rip state state.rip rip instr hret]
    simp only [Option.map_map]
    rfl

/-- `stepCode` keeps the exit status. -/
theorem stepCode_exitStatus {code : List Instr} {pc : Nat} {state : MachState} {next : CodeStep}
    (hstep : stepCode code pc state = some next) : next.state.exitStatus = state.exitStatus := by
  unfold stepCode at hstep
  split at hstep
  · cases hstep
  · cases hstep
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep
    rfl
  · cases hholds : Cond.eval _ state.flags <;> rw [hholds] at hstep
    · cases hstep
    · simp only [Option.bind_some] at hstep
      split at hstep
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep
        rfl
      · cases hstep
        rfl
  · cases hstep
  · obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact execPlain_exitStatus hafter

/-- A run of at most one step whose two states have `rsp` in bounds keeps it in bounds. -/
theorem RspWithin.upToOne {env : MachEnv} {state next : MachState} {steps low high : Nat}
    (hstart : RspIn low high state) (hrun : stepN env steps state = some next) (hle : steps ≤ 1)
    (hnext : RspIn low high next) : RspWithin env state steps low high := by
  intro k reached hk hreached
  cases k with
  | zero =>
    simp only [stepN, Option.some.injEq] at hreached
    exact hreached ▸ hstart
  | succ k =>
    obtain rfl : k = 0 := by omega
    obtain rfl : steps = 1 := by omega
    rw [hrun, Option.some.injEq] at hreached
    exact hreached ▸ hnext

/-- The address of the instruction of index `pc` of an assembled function in placed code. -/
def codeAddr (placement : Placement) (asm : AsmOut) (pc : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD pc 0)

/-- **A run of the selected instructions is a run of the machine.** When the patched bytes of an
assembled function are a placed piece of code, a run of `stepCode` over its instructions that
keeps `rsp` in `[low, high]` before each step, ending in a state whose `rsp` is in bounds too,
is a run of the machine from the address of its first instruction to the address of its last,
which keeps `rsp` in bounds in every state.

The proof takes the steps one at a time. `assembledRuns` runs each on the machine, which needs
the code placed and the process running, and both hold all along: a machine step keeps every byte
that may not be written, and a plain instruction keeps the exit status. -/
theorem CodeStepsIn.machine {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {bytes : List UInt8} {low high : Nat}
    (hasm : assemble instrs = .ok asm) (hpatch : patchedBytes placement asm = some bytes)
    (hpiece : ⟨placement.codeBase, bytes⟩ ∈ placement.code)
    {pc : Nat} {state : MachState} {pc' : Nat} {state' : MachState}
    (run : CodeStepsIn instrs low high pc state pc' state') :
    CodeIn env state.mem placement.code → state.exitStatus = none → RspIn low high state' →
    ∃ steps : Nat, stepN env steps { state with rip := codeAddr placement asm pc } =
        some { state' with rip := codeAddr placement asm pc' } ∧
      RspWithin env { state with rip := codeAddr placement asm pc } steps low high := by
  induction run with
  | refl pc state =>
    intro _ _ hend
    exact ⟨0, rfl, RspWithin.zero hend⟩
  | step pc state next pc' state' hin hstep _ ih =>
    intro hcode hrun hend
    -- the first step, on the machine, from the address of its instruction
    have hstepAt := stepCode_withRip instrs pc state (codeAddr placement asm pc)
    rw [hstep, Option.map_some] at hstepAt
    have hplaced := hcode _ hpiece
    have hassembled : AssembledAt env placement instrs asm bytes state.mem :=
      ⟨hasm, hpatch, ⟨hplaced.1, hplaced.2, hplaced.3, hplaced.4⟩, hplaced.4⟩
    obtain ⟨first, hle, hfirst⟩ := assembledRuns env placement instrs asm bytes
      { state with rip := codeAddr placement asm pc } pc _ hassembled hrun rfl hstepAt
    -- the rest, from a state where the code is still placed and the process still runs
    have hkept := MemKept.of_stepN first hfirst
    obtain ⟨rest, hrest, hwithin⟩ :=
      ih (CodeIn.of_kept hcode hkept) ((stepCode_exitStatus hstep).trans hrun) hend
    refine ⟨first + rest, ?_, ?_⟩
    · rw [stepN_add, hfirst, Option.bind_some]
      exact hrest
    · refine RspWithin.append (RspWithin.upToOne hin hfirst hle ?_) hfirst hwithin
      exact hwithin 0 _ (Nat.zero_le _) rfl

end Millipede.X64
