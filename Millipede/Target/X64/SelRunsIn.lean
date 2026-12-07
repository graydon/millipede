module

public import Millipede.Target.X64.AsmRuns
public import Millipede.Backend.FixedAsmRuns
public import Millipede.Backend.SelRuns

/-!
# Runs of the machine over selected code

The facts about runs of x86-64's machine that the linker's proofs use: runs join (`stepN_add`,
`RspWithin.append`), a machine step keeps every byte that may not be written (`MemKept.of_step`),
so placed code stays placed (`CodeIn.of_kept`), and `stepCode` neither reads `rip` nor changes the
exit status.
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
  | succ first ih => rw [Nat.succ_add]; simp only [stepN]; cases step env state <;> simp [ih]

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
as `SelTarget.MemKept` says, so code placed in memory stays placed. -/
abbrev MemKept := SelTarget.MemKept

/-- A store, defined or not, keeps the code and the exit status. -/
theorem MemKept.of_storeAt {state next : MachState} {count addr : Nat} {value : Option (BitVec 64)}
    (hstore : state.storeAt count addr value = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus := by
  unfold MachState.storeAt storeWord at hstore
  split at hstore <;> (try split at hstore) <;>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, reduceCtorEq] at hstore
  all_goals first
    | (obtain ⟨_, rfl, rfl⟩ := hstore
       exact ⟨SelTarget.MemKept.of_writeBytes _ (by assumption) (by simp [Memory.natBytes]), rfl⟩)
    | (obtain ⟨_, h, _⟩ := hstore; exact h.elim)
    | (subst hstore; exact ⟨SelTarget.MemKept.refl _, rfl⟩)

/-- A push keeps the code and the exit status. -/
theorem MemKept.of_pushOpt {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus := by
  simp only [MachState.pushOpt, bind, Option.bind_eq_some_iff] at hpush
  obtain ⟨_, -, hstored⟩ := hpush
  have kept := MemKept.of_storeAt hstored
  exact kept

/-- A plain instruction keeps the code and the exit status. -/
theorem MemKept.of_execPlain {state next : MachState} {nextRip : BitVec 64} {instr : Instr}
    (hexec : execPlain state nextRip instr = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus := by
  cases instr <;> simp only [execPlain, MachState.store, MachState.pop, MachState.setReg,
    MachState.setRegOpt, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hexec
  case div =>
    split at hexec <;> simp only [Option.bind_eq_some_iff] at hexec <;>
      obtain ⟨_, _, _, _, hif⟩ := hexec <;> split at hif <;> cases hif <;>
      exact ⟨SelTarget.MemKept.refl _, rfl⟩
  all_goals grind [SelTarget.MemKept.refl, MemKept.of_storeAt, MemKept.of_pushOpt]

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
      split
      · exact SelTarget.MemKept.refl _
      · rename_i buf hout
        exact SelTarget.MemKept.of_writeBytes _ (SyscallBuffers.writes_writable haccess buf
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
  | [], _, _, _ => SelTarget.MemKept.refl _
  | buf :: bufs, state, out, hwritable => by
    simp only [MachState.writeBuffers]
    have hfirst := SelTarget.MemKept.of_writeBytes (out.take buf.len)
      (hwritable buf (List.mem_cons_self ..)) (List.length_take_le _ _)
    refine hfirst.trans (MemKept.of_writeBuffers args bufs
      { state.markBytes (buf.addr args) buf.len false with
        mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) } _ fun other hother => ?_)
    rw [(SelTarget.access_of_regions hfirst.regions _ _).2]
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
    have hpush := (MemKept.of_pushOpt hpushed).1
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      not_or, Bool.not_eq_false] at hok
    refine hpush.trans ?_
    have hwritable := fun buf hbuf => (SelTarget.access_of_regions hpush.regions _ _).2.trans
      (SyscallBuffers.writes_writable hok.1.2 buf hbuf)
    split <;> (try split) <;> exact MemKept.of_writeBuffers _ _ pushed _ hwritable

/-- A step of the machine keeps the code. -/
theorem MemKept.of_step {env : MachEnv} {state next : MachState}
    (hstep : step env state = some next) : MemKept state.mem next.mem := by
  simp only [step, bind] at hstep
  split at hstep
  · simp at hstep
  simp only [Option.bind_eq_some_iff] at hstep
  obtain ⟨_, _, hexec⟩ := hstep
  unfold exec at hexec
  split at hexec <;> try
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hexec
  · obtain ⟨effect, heffect, hrest⟩ := hexec
    split at hrest <;> cases hrest
    exact MemKept.of_linuxSyscall heffect
  · exact (MemKept.of_execPlain hexec).1
  all_goals first
    | (subst hexec; exact SelTarget.MemKept.refl _)
    | (obtain ⟨_, _, rfl⟩ := hexec; exact SelTarget.MemKept.refl _)
    | skip
  split at hexec
  · exact MemKept.of_callC hexec
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hexec
    obtain ⟨_, hpushed, rfl⟩ := hexec
    exact (MemKept.of_pushOpt hpushed).1

/-- A run of the machine keeps the code. -/
theorem MemKept.of_stepN {env : MachEnv} :
    ∀ (steps : Nat) {state next : MachState}, stepN env steps state = some next →
      MemKept state.mem next.mem
  | 0, _, _, hrun => by
    simp only [stepN, Option.some.injEq] at hrun
    exact hrun ▸ SelTarget.MemKept.refl _
  | steps + 1, state, _, hrun => by
    simp only [stepN, Option.bind_eq_some_iff] at hrun
    obtain ⟨middle, hstep, hrest⟩ := hrun
    exact (MemKept.of_step hstep).trans (MemKept.of_stepN steps hrest)

/-- Code placed in memory stays placed when the memory keeps the code. -/
theorem CodeIn.of_kept {env : MachEnv} {mem mem' : Memory} {code : List CodePiece}
    (hcode : CodeIn env mem code) (hkept : MemKept mem mem') : CodeIn env mem' code := by
  intro piece hpiece
  have hplaced := hcode piece hpiece
  refine ⟨Eq.trans (List.map_congr_left fun i hi => ?_) hplaced.bytesAt, hplaced.fetchable,
    fun i hi => ?_, hplaced.noWrap⟩
  · exact hkept.bytes _ (hplaced.readOnly i (by simpa using hi))
  · rw [(SelTarget.access_of_regions hkept.regions _ _).2]; exact hplaced.readOnly i hi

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

/-- A push keeps the exit status. -/
theorem MachState.pushOpt_exitStatus {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) : next.exitStatus = state.exitStatus :=
  (MemKept.of_pushOpt hpush).2

/-- A plain instruction keeps the exit status. -/
theorem execPlain_exitStatus {state next : MachState} {nextRip : BitVec 64} {instr : Instr}
    (hexec : execPlain state nextRip instr = some next) : next.exitStatus = state.exitStatus :=
  (MemKept.of_execPlain hexec).2

/-- `stepCode` does not read `rip`, and leaves it as it was. -/
theorem stepCode_withRip (code : List Instr) (pc : Nat) (state : MachState) (rip : BitVec 64) :
    stepCode code pc { state with rip } =
      (stepCode code pc state).map fun next => { next with state := { next.state with rip } } := by
  unfold stepCode
  split
  any_goals (simp only [Option.map_map]; rfl)
  · cases Cond.eval _ state.flags
    · rfl
    · simp only [Option.bind_some]; split <;> (try simp only [Option.map_map]) <;> rfl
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
  any_goals (cases hstep; done)
  any_goals (cases hstep; rfl)
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep; rfl
  · cases hholds : Cond.eval _ state.flags <;> rw [hholds] at hstep
    · cases hstep
    · simp only [Option.bind_some] at hstep
      split at hstep
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep; rfl
      · cases hstep; rfl
  · obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact execPlain_exitStatus hafter

/-- A run of at most one step whose two states have `rsp` in bounds keeps it in bounds. -/
theorem RspWithin.upToOne {env : MachEnv} {state next : MachState} {steps low high : Nat}
    (hstart : RspIn low high state) (hrun : stepN env steps state = some next) (hle : steps ≤ 1)
    (hnext : RspIn low high next) : RspWithin env state steps low high := by
  intro k reached hk hreached
  cases k with
  | zero => simp only [stepN, Option.some.injEq] at hreached; exact hreached ▸ hstart
  | succ k =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ steps = 1 := by omega
    rw [hrun, Option.some.injEq] at hreached
    exact hreached ▸ hnext

/-- The address of the instruction of index `pc` of an assembled function in placed code. -/
def codeAddr (placement : Placement) (asm : AsmOut) (pc : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD pc 0)

end Millipede.X64
