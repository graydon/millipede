module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's system call for generic selection

`setup_runs` and `trap_step` prove the fields of the same names of `SelTarget.Patterns`. The setup
is one parallel move through `r11` (`regMoves_runs`), and the trap one step at a `syscall`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes codeAddr)
open Millipede.Lin (Loc)

/-! ## Moves into registers -/

/-- Where a sequence of moves into registers starts. This is proof-only evidence. -/
private structure RegMovesStart (known : List Spot) (seq : List (Backend.Move Spot))
    (state : MachState) (store : Spot → BitVec 64) : Prop where
  /-- every destination is a register of the save order or a scratch register -/
  regs : ∀ m ∈ seq, ∃ d, m.dst = .reg d ∧ (d ∈ saveOrder ∨ d ∈ scratchRegs)
  /-- every spot a move reads is known or written before -/
  spotsKnown : SpotsKnown known seq
  /-- every known spot holds its word -/
  holds : ∀ s ∈ known, target.spotValue state s = some (store s)
  /-- every byte is defined -/
  defined : ∀ a, state.undef a = false

/-- Outcome of running a sequence of moves into registers. This is proof-only evidence. -/
private structure RegMovesOut (known : List Spot) (seq : List (Backend.Move Spot))
    (state final : MachState) (store : Spot → BitVec 64) : Prop where
  /-- the move code executes straight-line -/
  straight : target.Straight (moves.movesCode seq) state final
  /-- every known spot and every destination holds its `execMoves` value -/
  holds : ∀ s ∈ known ++ seq.map (·.dst), target.spotValue final s = some (execMoves store seq s)
  /-- only registers in `saveOrder` or `scratchRegs` are written -/
  writes :
    ∃ regs : List Reg,
      target.Writes regs [] state final ∧ ∀ r ∈ regs, r ∈ saveOrder ∨ r ∈ scratchRegs

/-- Moves into registers run as `execMoves` says, writing only the destinations. -/
private theorem run_regMoves :
    ∀ (known : List Spot) (seq : List (Backend.Move Spot)) (state : MachState)
      (store : Spot → BitVec 64),
      RegMovesStart known seq state store → ∃ final, RegMovesOut known seq state final store
  | known, [], state, store, start =>
    ⟨state, .nil _, by simpa [execMoves] using start.holds, [], Writes.refl _, by simp⟩
  | known, ⟨dst, src⟩ :: rest, state, store, start => by
    obtain ⟨srcKnown, restKnown⟩ := start.spotsKnown
    obtain ⟨d, hd, saved⟩ := start.regs _ (List.mem_cons_self ..)
    cases hd
    have notRsp : d ≠ .rsp := by
      rintro rfl
      revert saved
      decide
    have srcValue : target.srcValue state src = some (src.eval store) := by
      cases src <;>
        first
        | rfl
        | exact start.holds _ (srcKnown _ rfl)
    obtain ⟨mid, mOut⟩ := run_moveTo_reg d src srcValue
    obtain ⟨final, tail⟩ :=
      run_regMoves (.reg d :: known) rest mid (Move.exec store ⟨.reg d, src⟩)
        ⟨fun m hm => start.regs m (List.mem_cons_of_mem _ hm), restKnown, fun s hs => by
          by_cases same : s = .reg d
          · subst same
            simp only [Move.exec, ite_true]
            exact mOut.held
          · simp only [Move.exec, same, ite_false]
            exact
              (srcValue_kept (src := .loc s) mOut.writes
                    { defined := start.defined
                      notSrc := fun r e h =>
                        same
                          (by
                            cases e
                            simpa using h)
                      notRsp := by simpa using notRsp.symm }).trans
                (start.holds s (by simpa [same] using hs)),
          mOut.writes.defined start.defined⟩
    obtain ⟨regs, writesRest, which⟩ := tail.writes
    exact
      ⟨final,
        (straight_of_run
              (moveTo_keepsRsp _ _ fun _ e => by
                cases e
                exact notRsp)
              mOut.ran).append
          tail.straight,
        fun s hs =>
        tail.holds s
          (by
            simp only [List.mem_append, List.mem_cons, List.map_cons] at hs ⊢
            grind),
        d :: regs, writes_trans mOut.writes writesRest, by simpa [saved] using which⟩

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

/-- Metadata for a move in `regMoves syscallStageRegs srcs`. This is proof-only evidence. -/
private structure StageMoveInfo (srcs : List Src) (m : Backend.Move Spot) (r : Reg) : Prop where
  /-- the destination register belongs to `syscallStageRegs` -/
  mem : r ∈ syscallStageRegs
  /-- the move's destination is `.reg r` -/
  dst : m.dst = .reg r
  /-- the move's source belongs to `srcs` -/
  src : m.src ∈ srcs

/-- Every move in `regMoves syscallStageRegs srcs` targets a staging register from `srcs`. -/
private theorem regMoves_mem {srcs : List Src} {m : Backend.Move Spot}
    (hm : m ∈ regMoves syscallStageRegs srcs) : ∃ r, StageMoveInfo srcs m r := by
  obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hm
  exact ⟨pair.1, (List.of_mem_zip hp).1, rfl, (List.of_mem_zip hp).2⟩

/-- Outcome of running the compiled parallel-move code `code` for `srcs`. This is proof-only
evidence. -/
private structure ParallelMoveOut (srcs : List Src) (code : List Instr) (state final : MachState) :
    Prop where
  /-- `code` runs straight-line from `state` to `final` -/
  straight : target.Straight code state final
  /-- every staging move destination holds its source's entry value -/
  dsts :
    ∀ m ∈ regMoves syscallStageRegs srcs, target.spotValue final m.dst = target.srcValue state m.src
  /-- only registers in `saveOrder` or `scratchRegs` are written -/
  writes :
    ∃ regs : List Reg,
      target.Writes regs [] state final ∧ ∀ r ∈ regs, r ∈ saveOrder ∨ r ∈ scratchRegs

/-- Every move emitted by `parallelMoveGo` for `regMoves syscallStageRegs srcs` targets a register
in `saveOrder` or `scratchRegs`. -/
private theorem parallelMoveSeq_regs {srcs : List Src} {seq : List (Backend.Move Spot)}
    (dstsSeq :
      ∀ m ∈ seq,
        m.dst ∈
            ((regMoves syscallStageRegs srcs).filter fun move => !move.src.reads move.dst).map
              (·.dst) ∨
          m.dst = .reg .r11) :
    ∀ m ∈ seq, ∃ d, m.dst = .reg d ∧ (d ∈ saveOrder ∨ d ∈ scratchRegs) := by
  have regsOk : ∀ r ∈ syscallStageRegs, (r ∈ saveOrder ∨ r ∈ scratchRegs) ∧ r ≠ .r11 := by decide
  intro m hm
  rcases dstsSeq m hm with h | h
  · obtain ⟨m', hm', e⟩ := List.mem_map.mp h
    obtain ⟨r, info⟩ := regMoves_mem (List.mem_filter.mp hm').1
    exact ⟨r, e.symm.trans info.dst, (regsOk r info.mem).1⟩
  · exact ⟨.r11, h, .inr (by decide)⟩

/-- Running a lowered move sequence `seq` produced by `parallelMoveGo` for `moveList` leaves every
move's destination holding its entry value. -/
private theorem parallelMoveSeq_runs {state : MachState} {srcs : List Src}
    {seq : List (Backend.Move Spot)} (defined : ∀ a, state.undef a = false)
    (held : ∀ src ∈ srcs, ∃ value, target.srcValue state src = some value)
    (hgo :
      parallelMoveGo (.reg .r11)
          (2 *
              ((regMoves syscallStageRegs srcs).filter fun move =>
                  !move.src.reads move.dst).length +
            1)
          ((regMoves syscallStageRegs srcs).filter fun move => !move.src.reads move.dst) =
        .ok seq) :
    ∃ final, ParallelMoveOut srcs (moves.movesCode seq) state final := by
  have distinct : ((regMoves syscallStageRegs srcs).map (·.dst)).Nodup := by
    rcases srcs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [regMoves, syscallStageRegs]
  let moveList := regMoves syscallStageRegs srcs
  let kept := moveList.filter fun move => !move.src.reads move.dst
  have regsOk : ∀ r ∈ syscallStageRegs, (r ∈ saveOrder ∨ r ∈ scratchRegs) ∧ r ≠ .r11 := by decide
  have keptIn : ∀ m ∈ kept, m ∈ moveList := fun m hm => (List.mem_filter.mp hm).1
  have noTemp : ∀ m ∈ moveList, m.dst ≠ .reg .r11 := fun m hm e => by
    obtain ⟨r, info⟩ := regMoves_mem hm
    cases info.dst.symm.trans e
    exact (regsOk .r11 info.mem).2 rfl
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
      (distinct.sublist (List.filter_sublist.map _)) (fun m hm => noTemp m (keptIn m hm)) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ :=
    parallelMoveGo_reads (.reg .r11) _ kept seq known hgo fun m hm s hs =>
      (hknown s).mpr
        (by
          obtain ⟨_, info⟩ := regMoves_mem (keptIn m hm)
          rw [← hs]
          exact info.src)
  obtain ⟨final, out⟩ :=
    run_regMoves known seq state store
      ⟨parallelMoveSeq_regs dstsSeq, knownSeq, fun s hs => values (.loc s) ((hknown s).mp hs),
        defined⟩
  refine ⟨final, out.straight, fun m hm => ?_, out.writes⟩
  obtain ⟨_, info⟩ := regMoves_mem hm
  refine Eq.trans ?_ (values m.src info.src).symm
  by_cases self : m.src.reads m.dst = true
  · have srcIs := (Src.reads_iff _ _).mp self
    have notKept : m.dst ∉ kept.map (·.dst) := fun h => by
      obtain ⟨m', hm', e⟩ := List.mem_map.mp h
      cases nodup_map_inj distinct (keptIn m' hm') hm e
      simp [kept, self] at hm'
    have hmem : m.dst ∈ known :=
      (hknown _).mpr
        (by
          rw [← srcIs]
          exact info.src)
    erw [out.holds m.dst (by simp [hmem]), done.others m.dst notKept (noTemp m hm), srcIs]
    rfl
  · have hk : m ∈ kept := List.mem_filter.mpr ⟨hm, by simpa using self⟩
    exact (out.holds m.dst (by simp [writtenSeq m hk])).trans (by erw [done.dsts m hk])

/-- The parallel move of a system call's setup runs, leaving each word in its register. -/
private theorem regMoves_runs {state : MachState} {srcs : List Src} {code : List Instr}
    (defined : ∀ a, state.undef a = false)
    (held : ∀ src ∈ srcs, ∃ value, target.srcValue state src = some value)
    (ran : moves.parallelMove .r11 (regMoves syscallStageRegs srcs) = .ok code) :
    ∃ final, ParallelMoveOut srcs code state final := by
  obtain ⟨seq, hgo, rfl⟩ :=
    SelTarget.parallelMove_seq (t := { target with kit := { kit with temp := .r11 } }) ran
  exact parallelMoveSeq_runs defined held hgo

/-- Outcome of running `r10Copy srcs` after the staging parallel move. This is proof-only
evidence. -/
private structure R10CopyOut (srcs : List Src) (final next : MachState) : Prop where
  /-- `r10Copy srcs` runs straight-line -/
  straight : target.Straight (r10Copy srcs) final next
  /-- `r10` holds what `rcx` held when there is a fourth argument -/
  r10 : 4 < srcs.length → next.regs .r10 = final.regs .rcx
  /-- only `r10` is written -/
  writes : target.Writes [.r10] [] final next

/-- The copy into `r10` runs, after which `r10` holds what `rcx` held when the call has a fourth
argument. It writes only `r10`. -/
private theorem r10Copy_runs (srcs : List Src) (final : MachState)
    (rcx : 4 < srcs.length → ∃ v, final.regs .rcx = some v) :
    ∃ next, R10CopyOut srcs final next := by
  by_cases more : 4 < srcs.length
  · obtain ⟨v, hv⟩ := rcx more
    obtain ⟨next, mOut⟩ := run_moveTo_reg .r10 (.loc (.reg .rcx)) (state := final) hv
    exact
      ⟨next, by
        simp only [r10Copy, more, ite_true]
        exact
          straight_of_run
            (moveTo_keepsRsp _ _ fun _ e => by
              cases e
              decide)
            mOut.ran,
        fun _ => mOut.held.trans hv.symm, mOut.writes⟩
  · refine ⟨final, ?_, fun h => absurd h more, (Writes.refl _).mono (by simp) (by simp)⟩
    simp only [r10Copy, more, ite_false]
    exact .nil _

/-- Preconditions for `setup_trapReady`, bundling the staging-register values after the parallel
move and `r10` copy. This is proof-only evidence. -/
private structure SetupTrapData (srcs : List Src) (vals : List (BitVec 64))
    (state final next : MachState) : Prop where
  /-- the leading source is the immediate syscall number with matching arity -/
  head :
    ∃ number, srcs.head? = some (.imm number) ∧ linuxSyscallArity number = some (srcs.length - 1)
  /-- `srcs` evaluated to `vals` at `state` -/
  held : srcs.mapM (target.srcValue state) = some vals
  /-- `r10` holds `final.regs .rcx` when there is a fourth argument -/
  r10 : 4 < srcs.length → next.regs .r10 = final.regs .rcx
  /-- every register other than `r10` is kept from `final` to `next` -/
  kept : ∀ r, r ≠ .r10 → next.regs r = final.regs r
  /-- staging register `j` holds `vals[j]` in `final` -/
  atIndex :
    ∀ j (h : j < srcs.length) (_ : j < 7),
      final.regs syscallStageRegs[j] =
        some
          (vals[j]'(by
              have hlen : srcs.length = vals.length := (mapM_some_iff (α := Src).mp held).1
              omega))

/-- Combining the staging parallel move and `r10` copy establishes `trapReady` for the syscall. -/
private theorem setup_trapReady {srcs : List Src} {vals : List (BitVec 64)}
    {state final next : MachState} (d : SetupTrapData srcs vals state final next) :
    trapReady next vals := by
  obtain ⟨number, hhead, arity⟩ := d.head
  obtain ⟨len, each⟩ := mapM_some_iff (α := Src).mp d.held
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
      rw [d.kept .rax (by decide)]
      exact d.atIndex 0 (by simp) (by decide), fun i h h' => ?_⟩
  · rw [hword, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, ← hlen]
    simpa using arity
  · have h6 : i < 6 := by simpa [syscallArgRegs] using h'
    have at' :=
      d.atIndex (i + 1)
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
          | ( rw [d.kept _ (by decide)]
              exact at')
          | ( rw [d.r10
                  (by
                    simp
                    omega)]
              exact at'))

/-- The setup of a system call puts its number and arguments where `syscall` reads them. -/
public theorem setup_runs : target.SetupRunsFor target.trapReady := by
  intro (ctx : SelCtx) (base : BitVec 64) (state : MachState) (args : List (Lin.Operand (Loc Reg)))
    (code : List Instr) (vals : List (BitVec 64)) _ selected body _ held
  let srcs : List Src := args.map ctx.src
  obtain ⟨ok⟩ := syscallSetup_ok (srcs := srcs) selected
  rw [ok.codeEq]
  obtain ⟨len, each⟩ := mapM_some_iff (α := Src).mp held
  have hlen : srcs.length = vals.length := len
  obtain ⟨final, pm⟩ :=
    regMoves_runs body.defined
      (fun _ hs => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        exact ⟨_, each j hj (Nat.lt_of_lt_of_eq hj hlen)⟩)
      ok.moved
  have atIndex :
    ∀ j (h : j < srcs.length) (h7 : j < 7),
      final.regs syscallStageRegs[j] = some (vals[j]'(Nat.lt_of_lt_of_eq h hlen)) := by
    intro j h h7
    have hdst :=
      pm.dsts _
        (List.getElem_mem (l := regMoves syscallStageRegs srcs) (n := j)
          (by
            simp [regMoves, syscallStageRegs]
            omega))
    simp only [regMoves, List.getElem_map, List.getElem_zip] at hdst
    exact hdst.trans (each j h (Nat.lt_of_lt_of_eq h hlen))
  obtain ⟨next, cp⟩ := r10Copy_runs srcs final (fun more => ⟨_, atIndex 4 more (by decide)⟩)
  have kept : ∀ r, r ≠ .r10 → next.regs r = final.regs r := fun r ne =>
    cp.writes.regs r fun h => ne (List.mem_singleton.mp h)
  obtain ⟨regs, writes, which⟩ := pm.writes
  refine
    ⟨next, pm.straight.append cp.straight,
      setup_trapReady ⟨⟨ok.number, ok.head, ok.arity⟩, held, cp.r10, kept, atIndex⟩, regs ++ [.r10],
      writes_trans writes cp.writes, fun (r : Reg) hr =>
      (List.mem_append.mp hr).elim (which r) fun hr => by
        have hr10 : r = .r10 := List.mem_singleton.mp hr
        subst hr10
        exact .inr r10_r11_scratch.1⟩

/-! ## The trap -/

/-- Inputs describing an assembled `syscall` trap step. This is data. -/
public structure TrapSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- placement of the assembled image -/
  placement : Placement
  /-- instruction list before assembly -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : MachState
  /-- index of `syscall` in `instrs` -/
  i : Nat
  /-- syscall number and argument words -/
  vals : List (BitVec 64)
  /-- semantic outcome of the system call -/
  outcome : CallOutcome 64

/-- Preconditions for `trap_step`. This is proof-only evidence. -/
public structure TrapReady (s : TrapSite) : Prop where
  /-- the assembled function is placed in `s.state.mem` -/
  placed : target.Placed s.env s.placement s.instrs s.asm s.state.mem
  /-- `syscall` sits at index `s.i` -/
  get : s.instrs[s.i]? = some .syscall
  /-- `rip` points to `s.i` -/
  rip : s.state.rip = codeAddr s.placement s.asm s.i
  /-- the machine is still running -/
  running : s.state.exitStatus = none
  /-- the syscall number and argument registers match `s.vals` -/
  ready : trapReady s.state s.vals
  /-- no byte is undefined -/
  defined : ∀ a, s.state.undef a = false
  /-- the syscall specification produces `s.outcome` -/
  perform : s.env.syscalls.perform s.env.oracle s.state.world s.state.mem s.vals = some s.outcome

/-- Outcome of continuing after a non-exiting `syscall` and copying the return word into `r11`.
This is proof-only evidence. -/
public structure TrapReturnOut (s : TrapSite) (next final : MachState) : Prop where
  /-- `next` remains running -/
  nextRunning : next.exitStatus = none
  /-- `next` continues at `s.i + 1` -/
  nextRip : next.rip = codeAddr s.placement s.asm (s.i + 1)
  /-- `mov r11, rax` runs straight-line from `next` to `final` -/
  straight : target.Straight [.movRR .r11 .rax] next final
  /-- `r11` receives the syscall result word -/
  r11 : final.regs .r11 = s.outcome.results.head?
  /-- registers outside `saveOrder` and `scratchRegs` are preserved -/
  keptRegs : ∀ r, r ∉ saveOrder → r ∉ scratchRegs → final.regs r = s.state.regs r
  /-- defined registers stay defined -/
  defRegs : ∀ r, (s.state.regs r).isSome → (final.regs r).isSome
  /-- memory equals `s.outcome.mem` -/
  mem : final.mem = s.outcome.mem
  /-- no byte is undefined -/
  defined : ∀ a, final.undef a = false
  /-- world equals `s.outcome.world` -/
  world : final.world = s.outcome.world
  /-- the machine remains running -/
  running : final.exitStatus = none

/-- Outcome of stepping an assembled `syscall` trap. This is proof-only evidence. -/
public structure TrapOut (s : TrapSite) (next : MachState) : Prop where
  /-- one machine step reaches `next` -/
  stepped : step s.env s.state = some next
  /-- `rsp` is unchanged -/
  rsp : next.regs .rsp = s.state.regs .rsp
  /-- world equals `s.outcome.world` -/
  world : next.world = s.outcome.world
  /-- exiting syscalls set `exitStatus` -/
  onExit : linuxSyscallExits (s.vals.headD 0).toNat = true → next.exitStatus.isSome
  /-- non-exiting syscalls continue at `s.i + 1` and copy the return value into `r11` -/
  onReturn : linuxSyscallExits (s.vals.headD 0).toNat = false → ∃ final, TrapReturnOut s next final

/-- Unpacked fields of `trapReady` for a syscall number and argument list. This is proof-only
evidence. -/
private structure TrapReadyFields (state : MachState) (vals : List (BitVec 64)) (number : BitVec 64)
    (rest : List (BitVec 64)) : Prop where
  /-- `vals` splits into `number :: rest` -/
  valsEq : vals = number :: rest
  /-- `number` has arity `rest.length` -/
  arity : linuxSyscallArity number.toNat = some rest.length
  /-- `rax` holds `number` -/
  rax : state.regs .rax = some number
  /-- each syscall argument register holds the corresponding word of `rest` -/
  args :
    ∀ i (h : i < rest.length) (h' : i < syscallArgRegs.length),
      state.regs syscallArgRegs[i] = some rest[i]

/-- `trapReady` unpacks into named fields of `TrapReadyOut`. -/
private theorem trapReady_unpack {state : MachState} {vals : List (BitVec 64)}
    (h : trapReady state vals) : ∃ number rest, TrapReadyFields state vals number rest := by
  rcases h with ⟨number, rest, hvals, harity, hrax, hargs⟩
  exact ⟨number, rest, hvals, harity, hrax, hargs⟩

/-- Copying `rax` into `r11` after a non-exiting `syscall` produces `TrapReturnOut`. -/
private theorem trap_return_out {s : TrapSite} {number result : BitVec 64} {rest : List (BitVec 64)}
    (defined : ∀ a, s.state.undef a = false) (results : s.outcome.results = [result])
    (exits : linuxSyscallExits number.toNat = false) :
    let nextPc := codeAddr s.placement s.asm (s.i + 1)
    let written : MachState :=
      match (s.env.syscalls.buffers number.toNat (rest.map (·.toNat))).output with
      | none => s.state
      | some buf => s.state.markBytes (buf.addr (rest.map (·.toNat))) buf.len false
    let next : MachState :=
      { ((written.setReg .rax result).setReg .rcx nextPc).forgetRegs
          [.r11] with
        mem := s.outcome.mem
        world := s.outcome.world
        exitStatus :=
          if linuxSyscallExits number.toNat then some ((rest.headD 0).toNat % 256) else none
        rip := nextPc }
    ∃ final, TrapReturnOut s next final := by
  intro nextPc written next
  have copy :
    ∀ n : MachState,
      n.regs .rax = some result →
        run [.movRR .r11 .rax] n = some { n.setReg .r11 result with rip := n.rip } :=
    fun _ h => by simp [execPlain, h]
  refine ⟨{ next.setReg .r11 result with rip := next.rip }, ?_⟩
  cases hbuf : (s.env.syscalls.buffers number.toNat (rest.map (·.toNat))).output <;>
    refine
      { nextRunning := by simp [next, exits]
        nextRip := rfl
        straight :=
          straight_of_run (by decide)
            (copy _
              (by
                simp [next, written, hbuf, MachState.setReg, MachState.forgetRegs,
                  MachState.markBytes]))
        r11 := by simp [results, MachState.setReg]
        keptRegs := fun r => by
          cases r <;>
            simp [next, written, hbuf, saveOrder, scratchRegs, MachState.setReg,
              MachState.forgetRegs, MachState.markBytes]
        defRegs := fun r h => by
          cases r <;>
            simp_all [next, written, MachState.setReg, MachState.forgetRegs, MachState.markBytes]
        mem := by simp [next, MachState.setReg]
        defined := fun a => by
          simp [next, written, hbuf, MachState.setReg, MachState.forgetRegs, MachState.markBytes,
            defined]
        world := rfl
        running := by simp [next, exits, MachState.setReg] }

/-- The trap makes the system call in one step at an assembled `syscall`. -/
public theorem trap_step {s : TrapSite} (ready : TrapReady s) : ∃ next, TrapOut s next := by
  obtain ⟨number, rest, tr⟩ := trapReady_unpack ready.ready
  have hperform := ready.perform
  rw [tr.valsEq] at hperform
  obtain ⟨result, results⟩ : ∃ result, s.outcome.results = [result] := by
    simp only [SyscallSpec.perform] at hperform
    split at hperform
    · simp only [Option.some.injEq] at hperform
      exact ⟨_, congrArg CallOutcome.results hperform.symm⟩
    · simp at hperform
  have few := (linuxSyscallArity_lt tr.arity).2
  have regs : (syscallArgRegs.take rest.length).mapM s.state.regs = some rest :=
    mapM_some_iff.mpr
      ⟨by
        simp [syscallArgRegs]
        omega, fun i h h' => by
        simp only [List.getElem_take]
        exact
          tr.args i h'
            (by
              simp [syscallArgRegs] at h ⊢
              omega)⟩
  have defIn : ∀ (buffers : SyscallBuffers) args, buffers.definedIn args s.state = true := by
    simp [SyscallBuffers.definedIn, MachState.anyUndef, ready.defined]
  have hstep :=
    step_at
      { env := s.env
        placement := s.placement
        instrs := s.instrs
        asm := s.asm
        state := s.state
        pc := s.i
        instr := .syscall
        expected := .plain .syscall }
      { placed := ready.placed
        running := ready.running
        rip := ready.rip
        instrAt := ready.get
        notLabel := fun _ h => by cases h
        noReloc := rfl
        expectedAt := rfl }
  simp only [exec, linuxSyscall, tr.rax, tr.arity, regs, hperform, results, defIn,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at hstep
  refine
    ⟨_, {
        stepped := hstep
        rsp := by
          cases (s.env.syscalls.buffers number.toNat (rest.map (·.toNat))).output <;>
            simp [MachState.setReg, MachState.forgetRegs, MachState.markBytes]
        world := rfl
        onExit := fun exits => by
          rw [tr.valsEq] at exits
          simp only [List.headD_cons] at exits
          simp [exits]
        onReturn := fun exits => by
          rw [tr.valsEq] at exits
          simp only [List.headD_cons] at exits
          exact trap_return_out ready.defined results exits }⟩

end Millipede.X64.Sel
