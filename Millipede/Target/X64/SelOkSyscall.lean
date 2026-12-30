module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's system call for generic selection

`setup_runs` and `trap_step` prove the system-call fields of `SelTarget.Patterns`. `setup_runs`
compiles the staging parallel move via `run_regMoves` (`StraightRun`) and conditionally copies
`rcx` into `r10` via `StraightHoare.ifCode`. `trap_step` steps an assembled `syscall` instruction
from the shared `StepAt`/`StepAtReady` site.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes codeAddr)
open Millipede.Lin (Loc)

/-! ## Moves into registers -/

/-- Outcome of running a straight-line register-move sequence writing only `saveOrder` and
`scratchRegs`. This is proof-only evidence. -/
private structure RegMoveRuns (code : List Instr) (state final : MachState) : Prop where
  /-- `code` executes straight-line writing only `saveOrder` and `scratchRegs` -/
  ran :
    ∃ regs : List Reg,
      StraightRun target code (.ofRegs regs) state final ∧
        ∀ r ∈ regs, r ∈ saveOrder ∨ r ∈ scratchRegs

/-- Moves into registers run as `execMoves` says, writing only `saveOrder` and `scratchRegs`. -/
private theorem run_regMoves :
    ∀ (known : List Spot) (seq : List (Backend.Move Spot)) (state : MachState)
      (store : Spot → BitVec 64),
      (∀ m ∈ seq, ∃ d, m.dst = .reg d ∧ (d ∈ saveOrder ∨ d ∈ scratchRegs)) →
        SpotsKnown known seq →
        (∀ s ∈ known, target.spotValue state s = some (store s)) →
        (∀ a, state.undef a = false) →
        ∃ final,
          RegMoveRuns (moves.movesCode seq) state final ∧
            ∀ s ∈ known ++ seq.map (·.dst), target.spotValue final s = some (execMoves store seq s)
  | known, [], state, store, _, _, holds, _ =>
    ⟨state, ⟨[], StraightRun.refl target state, by simp⟩, by simpa [execMoves] using holds⟩
  | known, ⟨dst, src⟩ :: rest, state, store, regsOk, spotsKnown, holds, defined => by
    obtain ⟨srcKnown, restKnown⟩ := spotsKnown
    obtain ⟨d, hd, saved⟩ := regsOk _ (List.mem_cons_self ..)
    cases hd
    have notRsp : d ≠ .rsp := by
      rintro rfl
      revert saved
      decide
    have srcValue : target.srcValue state src = some (src.eval store) := by
      cases src <;>
        first
        | rfl
        | exact holds _ (srcKnown _ rfl)
    obtain ⟨mid, r1, hHeld⟩ := hoare_moveTo_reg d notRsp src state srcValue
    obtain ⟨final, tailRuns, tailHolds⟩ :=
      run_regMoves (.reg d :: known) rest mid (Move.exec store ⟨.reg d, src⟩)
        (fun m hm => regsOk m (List.mem_cons_of_mem _ hm)) restKnown
        (fun s hs => by
          by_cases same : s = .reg d
          · subst same
            simp only [Move.exec, ite_true]
            exact hHeld
          · simp only [Move.exec, same, ite_false]
            exact
              (r1.srcValue_kept (.loc s) defined fun r e hm =>
                    same
                      (by
                        cases e
                        exact congrArg Backend.Spot.reg (List.mem_singleton.mp hm))).trans
                (holds s (by simpa [same] using hs)))
        (r1.writes.defined defined)
    obtain ⟨regs, rTail, which⟩ := tailRuns.ran
    refine
      ⟨final, ⟨d :: regs, r1.append rTail, by simpa [saved] using which⟩, fun s hs =>
        tailHolds s
          (by
            simp only [List.mem_append, List.mem_cons, List.map_cons] at hs ⊢
            grind)⟩

/-! ## The setup of a system call -/

/-- A modelled system call's number is below `2^64` and it takes at most six arguments. -/
private theorem linuxSyscallArity_lt {number arity : Nat}
    (h : linuxSyscallArity number = some arity) : number < 2 ^ 64 ∧ arity ≤ 6 := by
  have hb := linuxSyscallArity_bounds h
  omega

/-- What `syscallSetup` checked: a modelled call's number, its arguments, the parallel move, and
the copy into `r10` after it. This is a mix: `number` and `argCode` are data, and the remaining
fields are proofs. -/
public structure SyscallSetupOut (srcs : List Src) (code : List Instr) where
  /-- syscall number decoded from `srcs.head?` -/
  number : Nat
  /-- code emitted by the parallel move into staging registers -/
  argCode : List Instr
  /-- the first source is the immediate syscall number -/
  head : srcs.head? = some (.imm number)
  /-- `number` has the arity matching the remaining arguments -/
  arity : linuxSyscallArity number = some (srcs.length - 1)
  /-- `moves.parallelMove` succeeded with `argCode` -/
  moved : moves.parallelMove .r11 (regMoves syscallStageRegs srcs) = .ok argCode
  /-- the setup code is `argCode` followed by `r10Copy srcs` -/
  codeEq : code = argCode ++ r10Copy srcs

/-- `syscallSetup` returning `.ok code` yields `SyscallSetupOut srcs code`. -/
public theorem syscallSetup_ok {ctx : SelCtx} {srcs : List Src} {code : List Instr}
    (h : syscallSetup ctx srcs = .ok code) : Nonempty (SyscallSetupOut srcs code) := by
  unfold syscallSetup at h
  simp only [bind, Except.bind, pure, Except.pure, Backend.SelCtx.refuse] at h
  cases hhead : srcs.head? with
  | none => simp [hhead] at h
  | some head =>
    cases head with
    | loc _ => simp [hhead] at h
    | imm number =>
      simp only [hhead] at h
      split at h
      · simp at h
      · rename_i harity
        cases hmv : moves.parallelMove .r11 (regMoves syscallStageRegs srcs) with
        | error _ => simp [hmv] at h
        | ok argCode =>
          simp only [hmv, Except.ok.injEq] at h
          exact ⟨⟨number, argCode, hhead, by simpa using harity, hmv, h.symm⟩⟩

/-- Every move in `regMoves syscallStageRegs srcs` targets a staging register. -/
private theorem regMoves_dst {srcs : List Src} {m : Backend.Move Spot}
    (hm : m ∈ regMoves syscallStageRegs srcs) : ∃ r, r ∈ syscallStageRegs ∧ m.dst = .reg r := by
  obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hm
  exact ⟨pair.1, (List.of_mem_zip hp).1, rfl⟩

/-- Every move in `regMoves syscallStageRegs srcs` reads a source from `srcs`. -/
private theorem regMoves_src {srcs : List Src} {m : Backend.Move Spot}
    (hm : m ∈ regMoves syscallStageRegs srcs) : m.src ∈ srcs := by
  obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm
  exact (List.of_mem_zip hp).2

/-- Staging register destinations of `regMoves syscallStageRegs srcs` are distinct. -/
private theorem regMoves_nodup (srcs : List Src) :
    ((regMoves syscallStageRegs srcs).map (·.dst)).Nodup := by
  rcases srcs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [regMoves, syscallStageRegs]

/-- Every staging register belongs to `saveOrder` or `scratchRegs` and is not `r11`. -/
private theorem syscallStageRegs_ok :
    ∀ r ∈ syscallStageRegs, (r ∈ saveOrder ∨ r ∈ scratchRegs) ∧ r ≠ .r11 := by decide

/-- No move in `regMoves syscallStageRegs srcs` targets the temporary register `r11`. -/
private theorem regMoves_noTemp {srcs : List Src} {m : Backend.Move Spot}
    (hm : m ∈ regMoves syscallStageRegs srcs) : m.dst ≠ .reg .r11 := fun e => by
  obtain ⟨r, hmem, hdst⟩ := regMoves_dst hm
  cases hdst.symm.trans e
  exact (syscallStageRegs_ok .r11 hmem).2 rfl

/-- Running a lowered parallel-move sequence for `regMoves syscallStageRegs srcs` leaves every
staging destination holding its entry source word. -/
private theorem regMoves_runs {state : MachState} {srcs : List Src} {code : List Instr}
    (defined : ∀ a, state.undef a = false)
    (held : ∀ src ∈ srcs, ∃ value, target.srcValue state src = some value)
    (ran : moves.parallelMove .r11 (regMoves syscallStageRegs srcs) = .ok code) :
    ∃ final,
      RegMoveRuns code state final ∧
        ∀ m ∈ regMoves syscallStageRegs srcs,
          target.spotValue final m.dst = target.srcValue state m.src := by
  obtain ⟨seq, hgo, rfl⟩ :=
    SelTarget.parallelMove_seq (t := { target with kit := { kit with temp := .r11 } }) ran
  have distinct := regMoves_nodup srcs
  let kept := (regMoves syscallStageRegs srcs).filter fun move => !move.src.reads move.dst
  let known : List Spot :=
    srcs.filterMap fun
      | .loc s => some s
      | .imm _ => none
  have hknown : ∀ s, s ∈ known ↔ .loc s ∈ srcs := fun s => by
    simp only [known, List.mem_filterMap]
    constructor <;> grind
  let store : Spot → BitVec 64 := fun s => (target.spotValue state s).getD 0
  have values : ∀ src ∈ srcs, target.srcValue state src = some (src.eval store) := fun src hs => by
    obtain ⟨value, hv⟩ := held src hs
    cases src <;>
      first
      | rfl
      | exact hv.trans (congrArg some (congrArg (Option.getD · 0) hv).symm)
  have done :=
    parallelMoveGo_correct (.reg .r11) _ kept seq store
      (distinct.sublist (List.filter_sublist.map _))
      (fun m hm => regMoves_noTemp (List.mem_filter.mp hm).1) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ :=
    parallelMoveGo_reads (.reg .r11) _ kept seq known hgo fun m hm s hs =>
      (hknown s).mpr
        (by
          rw [← hs]
          exact regMoves_src (List.mem_filter.mp hm).1)
  have seqRegs : ∀ m ∈ seq, ∃ d, m.dst = .reg d ∧ (d ∈ saveOrder ∨ d ∈ scratchRegs) := fun m hm =>
    (dstsSeq m hm).elim
      (fun h => by
        obtain ⟨m', hm', e⟩ := List.mem_map.mp h
        obtain ⟨r, hmem, hdst⟩ := regMoves_dst (List.mem_filter.mp hm').1
        exact ⟨r, e.symm.trans hdst, (syscallStageRegs_ok r hmem).1⟩)
      fun h => ⟨.r11, h, .inr (by decide)⟩
  obtain ⟨final, outRuns, outHolds⟩ :=
    run_regMoves known seq state store seqRegs knownSeq
      (fun s hs => values (.loc s) ((hknown s).mp hs)) defined
  refine ⟨final, outRuns, fun m hm => (Eq.trans · (values m.src (regMoves_src hm)).symm) ?_⟩
  by_cases self : m.src.reads m.dst = true
  · have srcIs := (Src.reads_iff _ _).mp self
    have notKept : m.dst ∉ kept.map (·.dst) := fun h => by
      obtain ⟨m', hm', e⟩ := List.mem_map.mp h
      cases nodup_map_inj distinct (List.mem_filter.mp hm').1 hm e
      simp [kept, self] at hm'
    have hmem : m.dst ∈ known :=
      (hknown _).mpr
        (by
          rw [← srcIs]
          exact regMoves_src hm)
    erw [outHolds m.dst (by simp [hmem]), done.others m.dst notKept (regMoves_noTemp hm), srcIs]
    rfl
  · have hk : m ∈ kept := List.mem_filter.mpr ⟨hm, by simpa using self⟩
    exact (outHolds m.dst (by simp [writtenSeq m hk])).trans (by erw [done.dsts m hk])

/-- Preconditions for `setup_trapReady` combining the staging parallel move and `r10` copy. This is
proof-only evidence. -/
private structure TrapSetupPre (srcs : List Src) (vals : List (BitVec 64))
    (state final next : MachState) : Prop where
  /-- syscall number and arity decoded from `srcs` -/
  head :
    ∃ number, srcs.head? = some (.imm number) ∧ linuxSyscallArity number = some (srcs.length - 1)
  /-- all entry sources evaluate to `vals` -/
  held : srcs.mapM (target.srcValue state) = some vals
  /-- when more than 4 sources are given, `r10` copies `final`'s `rcx` -/
  r10 : 4 < srcs.length → next.regs .r10 = final.regs .rcx
  /-- every register other than `r10` is preserved from `final` to `next` -/
  kept : ∀ r, r ≠ .r10 → next.regs r = final.regs r
  /-- every staging register holds its corresponding entry word in `final` -/
  atIndex :
    ∀ j (_hj : j < srcs.length) (hv : j < vals.length) (_ : j < 7),
      final.regs syscallStageRegs[j] = some vals[j]

/-- Combining the staging parallel move and `r10` copy establishes `trapReady` for the syscall. -/
private theorem setup_trapReady {srcs : List Src} {vals : List (BitVec 64)}
    {state final next : MachState} (pre : TrapSetupPre srcs vals state final next) :
    trapReady next vals := by
  obtain ⟨number, hhead, arity⟩ := pre.head
  obtain ⟨len, each⟩ := mapM_some_iff (α := Src).mp pre.held
  rcases srcs with _ | ⟨src, tail⟩
  · simp at hhead
  obtain rfl : src = .imm number := Option.some.inj hhead
  rcases vals with _ | ⟨word, rest⟩
  · simp at len
  have hword : word = BitVec.ofNat 64 number := by
    have h0 :=
      each 0 (Nat.zero_lt_succ _)
        (by
          rw [← len]
          exact Nat.zero_lt_succ _)
    erw [SelTarget.srcValue] at h0
    cases h0
    rfl
  obtain ⟨small, few⟩ := linuxSyscallArity_lt arity
  have hlen : tail.length = rest.length := by
    have hl := len
    erw [List.length_cons, List.length_cons] at hl
    exact Nat.add_right_cancel hl
  simp only [List.length_cons] at few arity
  refine
    ⟨word, rest, rfl, ?_, by
      rw [pre.kept .rax (by decide)]
      exact pre.atIndex 0 (by simp) (by simp) (by decide), fun i h h' => ?_⟩
  · rw [hword, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, ← hlen]
    simpa using arity
  · have h6 : i < 6 := by simpa [syscallArgRegs] using h'
    have at' :=
      pre.atIndex (i + 1)
        (by
          simp
          omega)
        (by
          simp
          omega)
        (by omega)
    rcases i with _ | _ | _ | _ | _ | _ | i
    all_goals
      first
      | omega
      | ( simp only [syscallArgRegs, syscallStageRegs, List.getElem_cons_succ,
            List.getElem_cons_zero] at at' ⊢
          first
          | ( rw [pre.kept _ (by decide)]
              exact at')
          | ( rw [pre.r10
                  (by
                    simp
                    omega)]
              exact at'))

/-- Conditionally copying `rcx` to `r10` when `4 < srcs.length` satisfies `StraightHoare`. -/
private theorem hoare_r10Copy (srcs : List Src) (ref : Option (BitVec 64)) :
    StraightHoare target (r10Copy srcs) (.reg .r10)
      (fun s => 4 < srcs.length → ∃ v, ref = some v ∧ s.regs .rcx = some v)
      (fun s => 4 < srcs.length → s.regs .r10 = ref) := by
  rw [show
      (r10Copy srcs : List target.Instr) =
        if decide (4 < srcs.length) = true then moveTo (.reg .r10) (.loc (.reg .rcx)) else []
      by simp [r10Copy]]
  exact
    StraightHoare.ifCode (t := target) (cond := decide (4 < srcs.length)) (code :=
      moveTo (.reg .r10) (.loc (.reg .rcx))) (fp := .reg .r10) (pre := fun s =>
      4 < srcs.length → ∃ v, ref = some v ∧ s.regs .rcx = some v) (post := fun s =>
      4 < srcs.length → s.regs .r10 = ref)
      ⟨fun hmore s hrcx => by
        obtain ⟨v, hf, hv⟩ := hrcx (of_decide_eq_true hmore)
        obtain ⟨nxt, rCp, h10⟩ := hoare_moveTo_reg .r10 (by decide) (.loc (.reg .rcx)) s hv
        exact ⟨nxt, rCp, fun _ => h10.trans hf.symm⟩, fun hle _ _ hmore =>
        absurd (decide_eq_true hmore)
          (by
            rw [hle]
            decide)⟩

/-- The setup of a system call puts its number and arguments where `syscall` reads them. -/
public theorem setup_runs : target.SetupRunsFor target.trapReady := by
  intro (ctx : SelCtx) (base : BitVec 64) (state : MachState) (args : List (Lin.Operand (Loc Reg)))
    (code : List Instr) (vals : List (BitVec 64)) _ selected body _ held
  let srcs : List Src := args.map ctx.src
  obtain ⟨ok⟩ := syscallSetup_ok (srcs := srcs) selected
  rw [ok.codeEq]
  obtain ⟨len, each⟩ := mapM_some_iff (α := Src).mp held
  have hlen : srcs.length = vals.length := len
  obtain ⟨final, pmRuns, pmDsts⟩ :=
    regMoves_runs body.defined
      (fun _ hs => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        exact ⟨_, each j hj (Nat.lt_of_lt_of_eq hj hlen)⟩)
      ok.moved
  have atIndex :
    ∀ j (h : j < srcs.length) (hv : j < vals.length) (_ : j < 7),
      final.regs syscallStageRegs[j] = some vals[j] := by
    intro j h hv h7
    have hdst :=
      pmDsts _
        (List.getElem_mem (l := regMoves syscallStageRegs srcs) (n := j)
          (by
            simp [regMoves, syscallStageRegs]
            omega))
    simp only [regMoves, List.getElem_map, List.getElem_zip] at hdst
    exact hdst.trans (each j h hv)
  obtain ⟨next, rCp, hR10⟩ :=
    hoare_r10Copy srcs (final.regs .rcx) final
      (fun more =>
        ⟨_, atIndex 4 more (Nat.lt_of_lt_of_eq more hlen) (by decide),
          atIndex 4 more (Nat.lt_of_lt_of_eq more hlen) (by decide)⟩)
  obtain ⟨regs, rPm, which⟩ := pmRuns.ran
  have rAll := rPm.append rCp
  refine
    ⟨next, rAll.straight,
      setup_trapReady ⟨⟨ok.number, ok.head, ok.arity⟩, held, hR10, keptReg rCp, atIndex⟩,
      ((SelFootprint.ofRegs regs).append (.reg .r10)).regs, rAll.writes, fun (r : Reg) hr =>
      (List.mem_append.mp hr).elim (which r) fun hr => by
        rw [List.mem_singleton.mp hr]
        exact .inr r10_r11_scratch.1⟩

/-! ## The trap -/

/-- Post-copy state reached by `mov r11, rax` after a non-exiting `syscall`. This is proof-only
evidence. -/
public structure TrapReturnCopy (site : StepAt) (outcome : CallOutcome 64)
    (next final : MachState) : Prop where
  /-- `mov r11, rax` runs straight from `next` to `final` -/
  straight : target.Straight [.movRR .r11 .rax] next final
  /-- `r11` holds the syscall's result word -/
  r11 : final.regs .r11 = outcome.results.head?
  /-- every register outside `saveOrder` and `scratchRegs` is preserved -/
  keptRegs : ∀ r, r ∉ saveOrder → r ∉ scratchRegs → final.regs r = site.state.regs r
  /-- every register defined before the syscall remains defined -/
  defRegs : ∀ r, (site.state.regs r).isSome → (final.regs r).isSome
  /-- memory equals `outcome.mem` -/
  mem : final.mem = outcome.mem
  /-- no byte is undefined -/
  defined : ∀ a, final.undef a = false
  /-- world equals `outcome.world` -/
  world : final.world = outcome.world
  /-- the machine remains running -/
  running : final.exitStatus = none

/-- Non-exiting return outcome of stepping an assembled `syscall` trap. This is proof-only
evidence. -/
public structure TrapReturnOut (site : StepAt) (outcome : CallOutcome 64) (next : MachState) :
    Prop where
  /-- the machine remains running after the trap -/
  running : next.exitStatus = none
  /-- `rip` advances to `site.pc + 1` -/
  rip : next.rip = codeAddr site.placement site.asm (site.pc + 1)
  /-- `mov r11, rax` copies the return word into `r11` and satisfies `TrapReturnCopy` -/
  copied : ∃ final, TrapReturnCopy site outcome next final

/-- Outcome of stepping an assembled `syscall` trap, matching `SelTarget.Patterns.trap_step`. This
is proof-only evidence. -/
public structure TrapOut (site : StepAt) (vals : List (BitVec 64)) (outcome : CallOutcome 64)
    (next : MachState) : Prop where
  /-- one machine step reaches `next` -/
  stepped : step site.env site.state = some next
  /-- `rsp` is unchanged -/
  rsp : next.regs .rsp = site.state.regs .rsp
  /-- world equals `outcome.world` -/
  world : next.world = outcome.world
  /-- exiting syscalls set `exitStatus` -/
  onExit : linuxSyscallExits (vals.headD 0).toNat = true → next.exitStatus.isSome
  /-- non-exiting syscalls continue at `site.pc + 1` and copy the return value into `r11` -/
  onReturn : linuxSyscallExits (vals.headD 0).toNat = false → TrapReturnOut site outcome next

/-- Preconditions for `trap_step` at an assembled `syscall`. This is proof-only evidence. -/
public structure TrapReady (site : StepAt) (vals : List (BitVec 64)) (outcome : CallOutcome 64) :
    Prop where
  /-- the syscall number and arguments sit in their ABI registers -/
  ready : trapReady site.state vals
  /-- no byte is undefined -/
  defined : ∀ a, site.state.undef a = false
  /-- the syscall specification performs `vals` yielding `outcome` -/
  perform :
    site.env.syscalls.perform site.env.oracle site.state.world site.state.mem vals = some outcome

/-- The trap makes the system call in one step at an assembled `syscall`. -/
public theorem trap_step {site : StepAt} {vals : List (BitVec 64)} {outcome : CallOutcome 64}
    (ready : StepAtReady site .syscall) (trap : TrapReady site vals outcome) :
    ∃ next, TrapOut site vals outcome next := by
  have hdef := trap.defined
  have hperform := trap.perform
  obtain ⟨number, rest, hfields⟩ := trap.ready
  obtain ⟨hvalsEq, harity, hrax⟩ := hfields
  obtain ⟨hraxEq, hargs⟩ := hrax
  rw [hvalsEq] at hperform
  obtain ⟨result, results⟩ : ∃ result, outcome.results = [result] := by
    simp only [SyscallSpec.perform] at hperform
    split at hperform
    · exact ⟨_, congrArg CallOutcome.results (Option.some.inj hperform).symm⟩
    · simp at hperform
  have few := (linuxSyscallArity_lt harity).2
  have regs : (syscallArgRegs.take rest.length).mapM site.state.regs = some rest :=
    mapM_some_iff.mpr
      ⟨by
        simp [syscallArgRegs]
        omega, fun i h h' => by
        simp only [List.getElem_take]
        exact
          hargs i h'
            (by
              simp [syscallArgRegs] at h ⊢
              omega)⟩
  have defIn : ∀ (buffers : SyscallBuffers) args, buffers.definedIn args site.state = true := by
    simp [SyscallBuffers.definedIn, MachState.anyUndef, hdef]
  have hstep :=
    step_at
      ⟨site.env, site.placement, site.instrs, site.asm, site.state, site.pc, .syscall,
        .plain .syscall⟩
      ⟨ready.placed, ready.running, ready.rip, ready.get, (fun _ h => by cases h), rfl, rfl⟩
  simp only [exec, linuxSyscall, hraxEq, harity, regs, hperform, results, defIn,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at hstep
  refine
    ⟨_, hstep, by
      cases (site.env.syscalls.buffers number.toNat (rest.map (·.toNat))).output <;>
        simp [MachState.setReg, MachState.forgetRegs, MachState.markBytes],
      rfl, fun exits => by
      rw [hvalsEq] at exits
      simp only [List.headD_cons] at exits
      simp [exits], fun exits => ?_⟩
  rw [hvalsEq] at exits
  simp only [List.headD_cons] at exits
  cases hbuf : (site.env.syscalls.buffers number.toNat (rest.map (·.toNat))).output <;>
    exact
      ⟨by simp [exits], rfl, _,
        ⟨(StraightRun.setReg (instr := .movRR .r11 .rax) (r := .r11) (val := result) (fl :=
              site.state.flags)
              ⟨by simp [keepsRsp], by
                simp [execPlain, MachState.setReg, MachState.forgetRegs,
                  MachState.markBytes]⟩).straight,
          by simp [results, MachState.setReg], fun r => by
          cases r <;>
            simp [saveOrder, scratchRegs, MachState.setReg, MachState.forgetRegs,
              MachState.markBytes],
          fun r h => by
          cases r <;> simp_all [MachState.setReg, MachState.forgetRegs, MachState.markBytes], by
          simp [MachState.setReg], fun a => by
          simp [MachState.setReg, MachState.forgetRegs, MachState.markBytes, hdef], rfl, by
          simp [exits, MachState.setReg]⟩⟩

end Millipede.X64.Sel
