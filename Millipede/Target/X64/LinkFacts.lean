module

public import Millipede.Link.Target
public import Millipede.Target.X64.SelProof
public import Millipede.Target.X64.SelRunsIn
public import Millipede.Target.X64.Toolchain
public import Millipede.Target.X64.AsmLayout

/-!
# What the composition needs of x86-64

`link_facts` proves `LinkTarget.Facts` for `X64.link`. Selection is correct by `select_correct`,
a call pushes eight bytes, an ended process takes no step, and `step_events` shows that a step adds
at most one event, the event of a system call, which ends the process exactly when Linux's `exit`
or `exit_group` does.
-/

@[expose] public section

namespace Millipede.X64

/-- A push keeps the world. -/
theorem MachState.pushOpt_world {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) : next.world = state.world := by
  simp only [MachState.pushOpt, bind, Option.bind_eq_some_iff] at hpush
  obtain ⟨_, -, hstored⟩ := hpush
  unfold MachState.storeAt at hstored
  split at hstored
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hstored
    obtain ⟨_, _, rfl⟩ := hstored
    rfl
  · split at hstored
    · cases hstored; rfl
    · cases hstored

/-- A store keeps the world. -/
theorem MachState.storeAt_world {state next : MachState} {count addr : Nat}
    {value : Option (BitVec 64)} (hstore : state.storeAt count addr value = some next) :
    next.world = state.world := by
  unfold MachState.storeAt at hstore
  split at hstore
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hstore
    obtain ⟨_, _, rfl⟩ := hstore
    rfl
  · split at hstore
    · cases hstore; rfl
    · cases hstore

/-- A plain instruction keeps the world. -/
theorem execPlain_world {state next : MachState} {nextRip : BitVec 64} {instr : Instr}
    (hexec : execPlain state nextRip instr = some next) : next.world = state.world := by
  cases instr <;> simp only [execPlain, MachState.store, MachState.pop, MachState.setReg,
    MachState.setRegOpt, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hexec
  case div =>
    split at hexec <;> simp only [Option.bind_eq_some_iff] at hexec <;>
      obtain ⟨_, _, _, _, hif⟩ := hexec <;> split at hif <;> cases hif <;> rfl
  all_goals grind [MachState.storeAt_world, MachState.pushOpt_world]

/-- A step that keeps the world and the exit status adds no event. -/
theorem stepEvents_nil {next : MachState} (running : next.exitStatus = none) :
    Link.StepEvents [] next.exitStatus.isSome := by
  simp [Link.StepEvents, Link.Reactor.cutAtExit, running]

/-- **A step adds at most one event, which ends the process exactly when the step does.** On a
machine without C entries, a step from a running state either keeps the world and the exit
status, or makes a system call, whose one event ends the process when the call is `exit` or
`exit_group`, and the step then records the exit status. -/
theorem step_events {env : MachEnv} (noC : env.cEntries = []) {state next : MachState}
    (stepped : step env state = some next) :
    state.exitStatus = none ∧
      ∃ events, next.world = state.world ++ events ∧
        Link.StepEvents events next.exitStatus.isSome := by
  unfold step at stepped
  cases running : state.exitStatus with
  | some _ => simp [running] at stepped
  | none =>
  refine ⟨rfl, ?_⟩
  simp only [running, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind,
    Option.bind_eq_some_iff] at stepped
  obtain ⟨decoded, -, executed⟩ := stepped
  generalize decoded.instr = instr at executed
  cases instr with
  | plain instr =>
    by_cases isSyscall : instr = .syscall
    · subst isSyscall
      simp only [exec, bind, Option.bind_eq_some_iff] at executed
      obtain ⟨effect, effectOk, rest⟩ := executed
      split at rest
      · cases rest
      · simp only [pure, Option.some.injEq] at rest
        subst rest
        simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at effectOk
        obtain ⟨number, -, arity, -, args, -, outcome, performed, result, -, rfl⟩ := effectOk
        unfold SyscallSpec.perform at performed
        split at performed
        · cases performed
        · rename_i same
          simp only [List.cons.injEq] at same
          obtain ⟨rfl, rfl⟩ := same
          simp only at performed
          split at performed
          · simp only [Option.some.injEq] at performed
            subst performed
            refine ⟨_, rfl, ?_⟩
            -- the event's number is the number in `rax`, whose exit the step records
            cases hexit : linuxSyscallExits number.toNat <;>
              simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hexit]
          · cases performed
    · have plain : exec env state (state.rip + BitVec.ofNat 64 decoded.length) (.plain instr) =
          execPlain state (state.rip + BitVec.ofNat 64 decoded.length) instr := by
        cases instr <;> first | rfl | exact absurd rfl isSyscall
      rw [plain] at executed
      refine ⟨[], by rw [execPlain_world executed, List.append_nil], stepEvents_nil ?_⟩
      rw [execPlain_exitStatus executed, running]
  | jmpRel offset =>
    simp only [exec, pure, Option.some.injEq] at executed
    subst executed
    exact ⟨[], by simp, stepEvents_nil running⟩
  | jccRel cond offset =>
    simp only [exec, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at executed
    obtain ⟨_, -, rfl⟩ := executed
    exact ⟨[], by simp, stepEvents_nil running⟩
  | callRel offset =>
    simp only [exec, noC, List.find?_nil, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at executed
    obtain ⟨pushed, hpush, rfl⟩ := executed
    exact ⟨[], by simp [MachState.pushOpt_world hpush],
      stepEvents_nil (by rw [MachState.pushOpt_exitStatus hpush, running])⟩
  | leaRel dst offset =>
    simp only [exec, pure, Option.some.injEq] at executed
    subst executed
    exact ⟨[], by simp [MachState.setReg], stepEvents_nil running⟩


/-! ## The assembled code and its patch -/

/-- The relocations of assembled x86-64 code are relative fields of four bytes inside the code. -/
theorem assemble_relocs {instrs : List Instr} {asm : AsmOut}
    (assembled : assemble instrs = .ok asm) :
    ∀ reloc ∈ asm.relocs, reloc.kind = .pc32 ∧ reloc.offset + 4 ≤ asm.bytes.length := by
  intro reloc member
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm assembled)
  obtain ⟨_, instr, -, placed, -, -⟩ := layout.reloc_field reloc member
  refine ⟨?_, layout.reloc_fit reloc member⟩
  cases instr <;> simp only [relocAt, reduceCtorEq, Option.some.injEq] at placed <;>
    exact placed ▸ rfl

/-- A fold of steps that agree on the items of the list gives the same result. -/
theorem foldlM_congr {α β : Type} {f g : β → α → Option β} :
    ∀ (items : List α) (init : β), (∀ item ∈ items, ∀ b, f b item = g b item) →
      items.foldlM f init = items.foldlM g init
  | [], _, _ => rfl
  | item :: items, init, agree => by
    simp only [List.foldlM_cons, agree item List.mem_cons_self init]
    cases g init item with
    | none => rfl
    | some next =>
      exact foldlM_congr items next fun other member => agree other (List.mem_cons_of_mem _ member)

/-- The x86-64 patch of assembled code is the linker's, because every relocation is a relative
field of four bytes. -/
theorem patchedBytes_eq {instrs : List Instr} {asm : AsmOut} (placement : Backend.Placement)
    (assembled : assemble instrs = .ok asm) :
    patchedBytes placement asm = Backend.patchedBytes placement asm := by
  refine foldlM_congr _ _ fun reloc member bytes => ?_
  obtain ⟨pc32, -⟩ := assemble_relocs assembled reloc member
  cases placement.symbolAddr reloc.symbol with
  | none => rfl
  | some target =>
    simp only [bind, Option.bind, pc32, Linker.relocField, fitsSigned, Int.natCast_add]
    by_cases inRange : -2 ^ 31 ≤ (target : Int) + reloc.addend - (placement.codeBase + reloc.offset) ∧
        (target : Int) + reloc.addend - (placement.codeBase + reloc.offset) < 2 ^ 31
    · have inRange' := inRange
      simp only [Int.reducePow, Int.reduceNeg] at inRange'
      simp [inRange', Except.toOption, Linker.patch]
      rfl
    · have outside := inRange
      simp only [Int.reducePow, Int.reduceNeg] at outside
      simp [outside, Except.toOption, throw, throwThe, MonadExceptOf.throw]

@[simp] theorem target_assemble : target.assemble = assemble := rfl
@[simp] theorem target_patch : target.patch = patchedBytes := rfl
@[simp] theorem link_reactorInstrs : link.reactorInstrs = reactorInstrs := rfl
@[simp] theorem link_retBytes : link.retBytes = 8 := rfl
@[simp] theorem link_mem : link.mem = MachState.mem := rfl
@[simp] theorem link_world : link.world = MachState.world := rfl
@[simp] theorem link_undef : link.undef = MachState.undef := rfl
@[simp] theorem link_exitStatus : link.exitStatus = MachState.exitStatus := rfl
@[simp] theorem link_stepN (env : MachEnv) (steps : Nat) (state : MachState) :
    link.stepN env steps state = stepN env steps state := (Sel.stepN_eq env steps state).symm
@[simp] theorem link_stubStack : link.stubStack = reactorStack := rfl
@[simp] theorem link_stubSteps : link.stubSteps = reactorSteps := rfl

/-- The memory after the answer's bytes are written over buffers keeps its regions. -/
theorem Memory.writeBuffers_regions (args : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8) (mem : Memory),
      (mem.writeBuffers args bufs out).regions = mem.regions
  | [], _, _ => rfl
  | buf :: bufs, out, mem => by
    simp only [Memory.writeBuffers]
    exact (Memory.writeBuffers_regions args bufs _ _).trans (Memory.writeBytes_regions _ _ _)

/-- The call of a C entry on the machine appends one event to the world and keeps the regions. -/
theorem cCall_outcome {env : MachEnv} {addr : Nat} {meaning}
    (isC : target.cCall env addr = some meaning) {world args mem outcome}
    (called : meaning world args mem = some outcome) :
    world <+: outcome.world ∧ outcome.mem.regions = mem.regions := by
  obtain ⟨entry, -, rfl⟩ := Option.map_eq_some_iff.mp isC
  unfold cCallMeaning at called
  simp only at called
  split at called
  · simp only [Option.some.injEq] at called
    subst called
    exact ⟨⟨_, rfl⟩, Memory.writeBuffers_regions _ _ _ _⟩
  · cases called

/-- **x86-64 gives the composition what it needs.** -/
theorem link_facts : link.Facts where
  select := Backend.select_correct target Sel.laws Sel.patterns
  retBytes_le := by decide
  ended := fun env state halted => by
    have halted : state.exitStatus.isSome = true := halted
    show step env state = none
    simp [step, halted]
  stepEvents _ _ _ _ stepped := step_events rfl stepped
  codeKept env steps _ _ _ ran codeIn :=
    codeIn_iff.mp (CodeIn.of_kept (codeIn_iff.mpr codeIn) (MemKept.of_stepN steps
      ((Sel.stepN_eq env steps _).trans ran)))
  loadEnv_oracle _ _ := rfl
  loadEnv_syscalls _ _ := rfl
  loadEnv_executable _ _ _ _ := rfl
  loadEnv_noC _ _ _ := rfl
  cCall_appends _ _ _ isC _ _ _ _ called := (cCall_outcome isC called).1
  cCall_keepsRegions _ _ _ isC _ _ _ _ called := (cCall_outcome isC called).2
  offset_zero := Sel.laws.offset_zero
  relocs _ _ assembled reloc member :=
    let ⟨pc32, fits⟩ := assemble_relocs assembled reloc member
    ⟨by rw [pc32]; decide, by rw [pc32]; exact fits⟩
  patch_eq _ _ placement assembled := patchedBytes_eq placement assembled
  fnAlign_pos := by decide
  fnAlign_dvd_page := by decide
  codeAlign_dvd := Nat.one_dvd _

end Millipede.X64
