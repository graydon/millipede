module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's system call for generic selection

`setup_runs` and `trap_step` prove the system-call fields of `SelTarget.Patterns`. `setup_runs`
runs the staging parallel move and conditionally copies `rcx` into `r10` via `hoare_condCopy`.
`trap_step` steps an assembled `syscall` instruction using `mapM_regs_take` and
`StraightRun.of_plain1`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes codeAddr)
open Millipede.Lin (Loc)

/-! ## Moves into registers -/

/-- Outcome of running a straight-line register-move sequence writing only `saveOrder` and
`scratchRegs`. -/
private abbrev RegMoveRuns (code : List Instr) (state final : MachState) : Prop :=
  ∃ regs : List Reg,
    StraightRun target code (.ofRegs regs) state final ∧ ∀ r ∈ regs, r ∈ saveOrder ∨ r ∈ scratchRegs

/-- Preconditions for `run_regMoves` over a lowered move sequence `seq`. This is proof-only
evidence. -/
private structure RegMovesReady (known : List Spot) (seq : List (Backend.Move Spot))
    (state : MachState) (store : Spot → BitVec 64) : Prop where
  /-- every move targets a register in `saveOrder` or `scratchRegs` -/
  regsOk : ∀ m ∈ seq, ∃ d, m.dst = .reg d ∧ (d ∈ saveOrder ∨ d ∈ scratchRegs)
  /-- every move source is known before it executes -/
  spotsKnown : SpotsKnown known seq
  /-- every known spot holds its `store` value in `state` -/
  holds : ∀ s ∈ known, target.spotValue state s = some (store s)
  /-- no byte is undefined in `state` -/
  defined : ∀ a, state.undef a = false

/-- Moves into registers run as `execMoves` says, writing only `saveOrder` and `scratchRegs`. -/
private theorem run_regMoves :
    ∀ {known : List Spot} {seq : List (Backend.Move Spot)} {state : MachState}
      {store : Spot → BitVec 64},
      RegMovesReady known seq state store →
        ∃ final,
          RegMoveRuns (moves.movesCode seq) state final ∧
            ∀ s ∈ known ++ seq.map (·.dst), target.spotValue final s = some (execMoves store seq s)
  | _, [], state, _, ready =>
    ⟨state, ⟨[], StraightRun.refl target state, fun _ h => nomatch h⟩, by
      simpa [execMoves] using ready.holds⟩
  | known, m :: rest, state, store, ready => by
    obtain ⟨d, hd, saved⟩ := ready.regsOk m (List.mem_cons_self ..)
    have notRsp : d ≠ .rsp := by
      rintro rfl
      revert saved
      decide
    have srcValue : target.srcValue state m.src = some (m.src.eval store) := by
      cases hsrc : m.src with
      | imm _ => rfl
      | loc sp => exact ready.holds sp (ready.spotsKnown.1 sp hsrc)
    obtain ⟨mid, r1, hHeld⟩ := hoare_moveTo_reg d notRsp m.src state srcValue
    have midHolds (s : Spot) (hs : s ∈ m.dst :: known) :
      target.spotValue mid s = some (m.exec store s) := by
      by_cases same : s = .reg d
      · subst same
        simp only [Move.exec, hd, ↓reduceIte]
        exact hHeld
      · simp only [Move.exec, hd, same, ↓reduceIte]
        have hmem : s ∈ known := (List.mem_cons.mp hs).resolve_left (by simpa [hd] using same)
        refine
          (r1.srcValue_kept (.loc s) ready.defined fun r e hm => same ?_).trans (ready.holds s hmem)
        cases e
        exact congrArg Backend.Spot.reg (List.mem_singleton.mp hm)
    obtain ⟨final, rRuns, hfinal⟩ :=
      run_regMoves
        ⟨fun m' hm' => ready.regsOk m' (List.mem_cons_of_mem _ hm'), ready.spotsKnown.2, midHolds,
          r1.writes.defined ready.defined⟩
    obtain ⟨regs, rTail, hregs⟩ := rRuns
    have rAll :=
      (by simpa [hd] using r1 : StraightRun target (moveTo m.dst m.src) (.reg d) state mid).append
        rTail
    refine
      ⟨final,
        ⟨d :: regs, rAll, fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact saved
          · exact hregs r hr⟩,
        fun s hs =>
        hfinal s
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

/-- Properties of every staging move in `regMoves syscallStageRegs srcs`: source membership,
avoidance of `r11`, and destination register class. This is proof-only evidence. -/
private structure StageMoveProps (srcs : List Src) (m : Backend.Move Spot) : Prop where
  /-- the move reads from an operand in `srcs` -/
  srcMem : m.src ∈ srcs
  /-- the destination is not the scratch register `r11` -/
  neR11 : m.dst ≠ .reg .r11
  /-- the destination is a register in `saveOrder` or `scratchRegs` -/
  dstReg : ∃ r, m.dst = .reg r ∧ (r ∈ saveOrder ∨ r ∈ scratchRegs)

/-- Every move in `regMoves syscallStageRegs srcs` reads from `srcs`, avoids `r11`, and targets a
register in `saveOrder` or `scratchRegs`. -/
private theorem regMoves_mem_props {srcs : List Src} {m : Backend.Move Spot}
    (hm : m ∈ regMoves syscallStageRegs srcs) : StageMoveProps srcs m := by
  obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hm
  have h1 := (List.of_mem_zip hp).1
  exact
    ⟨(List.of_mem_zip hp).2, fun e =>
      (by decide : ∀ r ∈ syscallStageRegs, r ≠ .r11) pair.1 h1 (Backend.Spot.reg.inj e), pair.1,
      rfl, (by decide : ∀ r ∈ syscallStageRegs, r ∈ saveOrder ∨ r ∈ scratchRegs) pair.1 h1⟩

/-- Staging register destinations of `regMoves syscallStageRegs srcs` are distinct. -/
private theorem regMoves_nodup (srcs : List Src) :
    ((regMoves syscallStageRegs srcs).map (·.dst)).Nodup := by
  rcases srcs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [regMoves, syscallStageRegs]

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
  have hknown (s : Spot) : s ∈ known ↔ .loc s ∈ srcs := by
    simp only [known, List.mem_filterMap]
    constructor <;> grind
  let store : Spot → BitVec 64 := fun s => (target.spotValue state s).getD 0
  have values (src : Src) (hs : src ∈ srcs) :
    target.srcValue state src = some (src.eval store) := by
    obtain ⟨_, hv⟩ := held src hs
    cases src with
    | imm _ => rfl
    | loc _ => exact hv.trans (congrArg some (congrArg (Option.getD · 0) hv).symm)
  have done :=
    parallelMoveGo_correct (.reg .r11) _ kept seq store
      (distinct.sublist (List.filter_sublist.map _))
      (fun m hm => (regMoves_mem_props (List.mem_filter.mp hm).1).neR11) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ :=
    parallelMoveGo_reads (.reg .r11) _ kept seq known hgo fun m hm s hs =>
      (hknown s).mpr
        (by
          rw [← hs]
          exact (regMoves_mem_props (List.mem_filter.mp hm).1).srcMem)
  have seqRegs (m : Backend.Move Spot) (hm : m ∈ seq) :
    ∃ d, m.dst = .reg d ∧ (d ∈ saveOrder ∨ d ∈ scratchRegs) :=
    (dstsSeq m hm).elim
      (fun h => by
        obtain ⟨m', hm', e⟩ := List.mem_map.mp h
        obtain ⟨r, hdst, hmem⟩ := (regMoves_mem_props (List.mem_filter.mp hm').1).dstReg
        exact ⟨r, e.symm.trans hdst, hmem⟩)
      fun h => ⟨.r11, h, .inr (by decide)⟩
  obtain ⟨final, outRuns, outHolds⟩ :=
    run_regMoves ⟨seqRegs, knownSeq, fun s hs => values (.loc s) ((hknown s).mp hs), defined⟩
  refine
    ⟨final, outRuns, fun m hm => (Eq.trans · (values m.src (regMoves_mem_props hm).srcMem).symm) ?_⟩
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
          exact (regMoves_mem_props hm).srcMem)
    erw [outHolds m.dst (by simp [hmem]), done.others m.dst notKept (regMoves_mem_props hm).neR11,
      srcIs]
    rfl
  · have hk : m ∈ kept := List.mem_filter.mpr ⟨hm, by simpa using self⟩
    exact (outHolds m.dst (by simp [writtenSeq m hk])).trans (by erw [done.dsts m hk])

/-- Preconditions for `setup_trapReady` combining the staging parallel move and the conditional
`rcx → r10` copy. This is proof-only evidence. -/
private structure TrapSetupPre (srcs : List Src) (vals : List (BitVec 64))
    (final next : MachState) : Prop where
  /-- when more than 4 sources are passed, `r10` copies `rcx` -/
  r10Copy : 4 < srcs.length → next.regs .r10 = final.regs .rcx
  /-- every register other than `r10` is preserved by the copy -/
  otherRegs : ∀ r, r ≠ .r10 → next.regs r = final.regs r
  /-- staging register `j` holds `vals[j]` after the parallel move -/
  atStage :
    ∀ j (_hj : j < srcs.length) (hv : j < vals.length) (_ : j < 7),
      final.regs syscallStageRegs[j] = some vals[j]

/-- Combining the staging parallel move and `r10` copy establishes `trapReady` for the syscall. -/
private theorem setup_trapReady {srcs : List Src} {vals : List (BitVec 64)}
    {state final next : MachState}
    (hhead :
      ∃ number, srcs.head? = some (.imm number) ∧ linuxSyscallArity number = some (srcs.length - 1))
    (held : srcs.mapM (target.srcValue state) = some vals)
    (hregs : TrapSetupPre srcs vals final next) : trapReady next vals := by
  obtain ⟨number, hhead, arity⟩ := hhead
  obtain ⟨len, each⟩ := mapM_some_iff (α := Src).mp held
  rcases srcs with _ | ⟨src, tail⟩
  · simp at hhead
  obtain rfl : src = .imm number := Option.some.inj hhead
  rcases vals with _ | ⟨word, rest⟩
  · simp at len
  have hword : word = BitVec.ofNat 64 number := by
    cases each 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    rfl
  obtain ⟨small, few⟩ := linuxSyscallArity_lt arity
  have hlen : tail.length = rest.length := Nat.add_right_cancel len
  simp only [List.length_cons] at few arity
  refine
    ⟨word, rest, rfl, ?_,
      (hregs.otherRegs .rax (by decide)).trans (hregs.atStage 0 (by simp) (by simp) (by decide)),
      fun i h h' => ?_⟩
  · rw [hword, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, ← hlen]
    simpa using arity
  · have h6 : i < 6 := by simpa [syscallArgRegs] using h'
    have at' :=
      hregs.atStage (i + 1)
        (by
          simp
          omega)
        (by
          simp
          omega)
        (by omega)
    by_cases h3 : i = 3
    · subst h3
      exact
        (hregs.r10Copy
              (by
                simp
                omega)).trans
          at'
    · have hmatch :
        syscallArgRegs[i] =
            syscallStageRegs[i + 1]'(by
                simp [syscallStageRegs]
                omega) ∧
          syscallArgRegs[i] ≠ .r10 := by
        rcases i with _ | _ | _ | _ | _ | _ | i
        · simp [syscallArgRegs, syscallStageRegs]
        · simp [syscallArgRegs, syscallStageRegs]
        · simp [syscallArgRegs, syscallStageRegs]
        · omega
        · simp [syscallArgRegs, syscallStageRegs]
        · simp [syscallArgRegs, syscallStageRegs]
        · omega
      refine (hregs.otherRegs syscallArgRegs[i] hmatch.2).trans ?_
      rw [hmatch.1]
      exact at'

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
  obtain ⟨regs, rPm, which⟩ := pmRuns
  have atIndex (j : Nat) (h : j < srcs.length) (hv : j < vals.length) (h7 : j < 7) :
    final.regs syscallStageRegs[j] = some vals[j] := by
    have hlenM : j < (regMoves syscallStageRegs srcs).length := by
      simp [regMoves, syscallStageRegs]
      omega
    have hdst := pmDsts _ (List.getElem_mem hlenM)
    simp only [regMoves, List.getElem_map, List.getElem_zip] at hdst
    exact hdst.trans (each j h hv)
  obtain ⟨next, rCp, hR10⟩ :=
    hoare_condCopy (cond := decide (4 < srcs.length)) (dst := .r10) (src := .rcx) (ref :=
      final.regs .rcx) (by decide)
      (fun hmore => by
        have hm := of_decide_eq_true hmore
        have hrcx : final.regs .rcx = some vals[4] :=
          atIndex 4 hm (Nat.lt_of_lt_of_eq hm hlen) (by decide)
        simp [hrcx])
      final (fun _ => rfl)
  rw [show
      (r10Copy srcs : List target.Instr) =
        if decide (4 < srcs.length) then [.movRR .r10 .rcx] else []
      by simp [r10Copy, moveTo]]
  have rAll := rPm.append rCp
  exact
    ⟨next, rAll.straight,
      setup_trapReady ⟨ok.number, ok.head, ok.arity⟩ held
        ⟨fun hm => hR10 (decide_eq_true hm), keptReg rCp, atIndex⟩,
      ((SelFootprint.ofRegs regs).append (.reg .r10)).regs, rAll.writes, fun (r : Reg) hr =>
      (List.mem_append.mp hr).elim (which r) fun hr => by
        rw [List.mem_singleton.mp hr]
        exact .inr r10_r11_scratch.1⟩

/-! ## The trap -/

/-- Non-exiting return outcome of stepping an assembled `syscall` trap, including the post-copy
state `final` reached by `mov r11, rax`. This is a mix: `final` is data, and the remaining fields
are proofs. -/
public structure TrapReturnOut (site : StepAt) (outcome : CallOutcome 64) (next : MachState) where
  /-- state reached after `mov r11, rax` copies the return word into `r11` -/
  final : MachState
  /-- the machine remains running after the trap -/
  running : next.exitStatus = none
  /-- `rip` advances to `site.pc + 1` -/
  rip : next.rip = codeAddr site.placement site.asm (site.pc + 1)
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
  /-- the machine remains running after the copy -/
  finalRunning : final.exitStatus = none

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
  onReturn :
    linuxSyscallExits (vals.headD 0).toNat = false → Nonempty (TrapReturnOut site outcome next)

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

/-- Decoded syscall invocation data for `trapNext` and `trap_return_copy`. This is data. -/
private structure TrapCallData where
  /-- syscall number word -/
  number : BitVec 64
  /-- single result word returned by the syscall -/
  result : BitVec 64
  /-- syscall argument words -/
  rest : List (BitVec 64)
  /-- full syscall outcome -/
  outcome : CallOutcome 64

/-- Builds the post-syscall machine state from `site` and `call`. -/
private def trapNext (site : StepAt) (call : TrapCallData) : MachState :=
  let retAddr := codeAddr site.placement site.asm (site.pc + 1)
  let marked : MachState :=
    match (site.env.syscalls.buffers call.number.toNat (call.rest.map BitVec.toNat)).output with
    | none => site.state
    | some buf => site.state.markBytes (buf.addr (call.rest.map BitVec.toNat)) buf.len false
  let regsState : MachState :=
    ((marked.setReg .rax call.result).setReg .rcx retAddr).forgetRegs [.r11]
  { regsState with
    rip := retAddr, mem := call.outcome.mem, world := call.outcome.world
    exitStatus :=
      if linuxSyscallExits call.number.toNat then some ((call.rest.headD 0).toNat % 256) else none }

/-- Non-exiting `trapNext` runs `mov r11, rax` to satisfy `TrapReturnOut`. -/
private theorem trap_return_copy {site : StepAt} {call : TrapCallData}
    (hdef : ∀ a, site.state.undef a = false) (hres : call.outcome.results = [call.result])
    (hexits : linuxSyscallExits call.number.toNat = false) :
    Nonempty (TrapReturnOut site call.outcome (trapNext site call)) := by
  let next := trapNext site call
  have hrun : next.exitStatus = none := by simp [next, trapNext, hexits]
  have hrax : next.regs .rax = some call.result := by
    simp [next, trapNext, MachState.forgetRegs, MachState.setReg]
  have rCopy :=
    StraightRun.of_plain1 (instr := .movRR .r11 .rax) (rs := [.r11]) (src := next) (dst :=
      { next.setReg .r11 call.result with rip := next.rip }) rfl (by simp [execPlain, hrax])
  have hmarked :
    (match (site.env.syscalls.buffers call.number.toNat (call.rest.map BitVec.toNat)).output with
        | none => site.state
        | some buf =>
          site.state.markBytes (buf.addr (call.rest.map BitVec.toNat)) buf.len false).regs =
      site.state.regs := by
    cases (site.env.syscalls.buffers call.number.toNat (call.rest.map BitVec.toNat)).output <;>
      simp [MachState.markBytes]
  refine
    ⟨⟨_, hrun, rfl, rCopy.straight, by simp [hres, MachState.setReg], fun r hns hsc => ?_,
        fun r h => ?_, rfl, fun a => by
        dsimp only [next, trapNext]
        cases (site.env.syscalls.buffers call.number.toNat (call.rest.map BitVec.toNat)).output <;>
          simp [MachState.forgetRegs, MachState.setReg, MachState.markBytes, hdef],
        rfl, hrun⟩⟩
  · have hne : r ≠ .r11 ∧ r ≠ .rcx ∧ r ≠ .rax := by cases r <;> simp_all [saveOrder, scratchRegs]
    simp [next, trapNext, MachState.forgetRegs, MachState.setReg, hmarked, hne]
  · simp only [next, trapNext, MachState.forgetRegs, MachState.setReg, hmarked]
    cases r <;> simp_all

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
    mapM_regs_take
      (by
        simp [syscallArgRegs]
        omega)
      fun i h h' => hargs i h' h
  have defIn (buffers : SyscallBuffers) (args : List Nat) :
    buffers.definedIn args site.state = true := by
    simp [SyscallBuffers.definedIn, MachState.anyUndef, hdef]
  have hstep :=
    step_at
      ⟨site.env, site.placement, site.instrs, site.asm, site.state, site.pc, .syscall,
        .plain .syscall⟩
      ⟨ready.placed, ready.running, ready.rip, ready.get, (fun _ h => by cases h), rfl, rfl⟩
  simp only [exec, linuxSyscall, hraxEq, harity, regs, hperform, results, defIn, List.head?_cons,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at hstep
  let call : TrapCallData := ⟨number, result, rest, outcome⟩
  refine
    ⟨trapNext site call, hstep, ?_, rfl, fun exits => by
      simp only [hvalsEq, List.headD_cons] at exits
      simp [trapNext, call, exits], fun exits => by
      simp only [hvalsEq, List.headD_cons] at exits
      exact trap_return_copy (call := call) hdef results exits⟩
  dsimp only [trapNext, call]
  cases (site.env.syscalls.buffers number.toNat (rest.map BitVec.toNat)).output <;>
    simp [MachState.forgetRegs, MachState.setReg, MachState.markBytes]

end Millipede.X64.Sel
