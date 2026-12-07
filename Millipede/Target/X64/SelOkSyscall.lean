module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's system call for generic selection

`setup_runs` and `trap_step` prove the fields of the same names of `SelTarget.Patterns`. The setup
of a system call moves its number and arguments to `rax`, `rdi`, `rsi`, `rdx`, `r8` and `r9` as
one parallel move through `r11`: `run_regMoves` runs a sequence of moves into registers as
`execMoves` says, and `regMoves_runs` combines it with `parallelMoveGo_correct`. The trap is one
step of the machine at an assembled `syscall`, which `step_at` fetches.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes codeAddr)
open Millipede.Lin (Loc)

/-! ## Moves into registers -/

/-- Where a sequence of moves into registers starts: every destination is a register of the save
order or a scratch register, every spot a move reads is in `known` or written before, every known
spot holds its word in `store`, and every byte is defined. This is proof-only evidence. -/
structure RegMovesStart (known : List Spot) (seq : List (Backend.Move Spot)) (state : MachState)
    (store : Spot → BitVec 64) : Prop where
  /-- every destination is a register of the save order or a scratch register -/
  regs : ∀ m ∈ seq, ∃ d, m.dst = .reg d ∧ (d ∈ saveOrder ∨ d ∈ scratchRegs)
  /-- every spot a move reads is known or written before -/
  spotsKnown : SpotsKnown known seq
  /-- every known spot holds its word -/
  holds : ∀ s ∈ known, target.spotValue state s = some (store s)
  /-- every byte is defined -/
  defined : ∀ a, state.undef a = false

/-- **Moves into registers run as `execMoves` says.** Every known spot and every destination
ends holding the word `execMoves` gives, and only the destinations are written. By induction on
the moves, each run by `run_moveTo_reg`; a register write keeps every other spot. -/
theorem run_regMoves : ∀ (known : List Spot) (seq : List (Backend.Move Spot)) (state : MachState)
    (store : Spot → BitVec 64), RegMovesStart known seq state store →
    ∃ final, target.Straight (moves.movesCode seq) state final ∧
      (∀ s ∈ known ++ seq.map (·.dst), target.spotValue final s = some (execMoves store seq s)) ∧
      ∃ regs : List Reg, target.Writes regs [] state final ∧
        ∀ r ∈ regs, r ∈ saveOrder ∨ r ∈ scratchRegs
  | known, [], state, store, start =>
    ⟨state, .nil _, by simpa [execMoves] using start.holds, [], Writes.refl _, by simp⟩
  | known, ⟨dst, src⟩ :: rest, state, store, start => by
    obtain ⟨srcKnown, restKnown⟩ := start.spotsKnown
    obtain ⟨d, hd, saved⟩ := start.regs _ (List.mem_cons_self ..)
    cases hd
    have notRsp : d ≠ .rsp := by rintro rfl; revert saved; decide
    have srcValue : target.srcValue state src = some (src.eval store) := by
      cases src <;> first | rfl | exact start.holds _ (srcKnown _ rfl)
    -- the first move, which keeps every spot but its destination
    obtain ⟨mid, runFirst, value, writes⟩ := run_moveTo_reg d src srcValue
    have holdsMid : ∀ s ∈ .reg d :: known,
        target.spotValue mid s = some (Move.exec store ⟨.reg d, src⟩ s) := by
      intro s hs
      by_cases same : s = .reg d
      · subst same; simp only [Move.exec, ite_true]; exact value
      · have kept := srcValue_kept writes start.defined (.loc s) (by
          rintro r (⟨⟩ | rfl) (_ | ⟨_, ⟨⟩⟩) <;> first | exact same rfl | simp_all)
        simp only [Move.exec, same, ite_false]
        exact kept.trans (start.holds s (by simpa [same] using hs))
    -- the rest
    obtain ⟨final, runRest, holdsRest, regs, writesRest, which⟩ :=
      run_regMoves (.reg d :: known) rest mid (Move.exec store ⟨.reg d, src⟩)
        ⟨fun m hm => start.regs m (List.mem_cons_of_mem _ hm), restKnown, holdsMid,
          writes.defined start.defined⟩
    refine ⟨final, (straight_of_run (moveTo_keepsRsp _ _ fun _ e => by cases e; exact notRsp)
      runFirst).append runRest, fun s hs => holdsRest s ?_, d :: regs,
      writes_trans writes writesRest, by simpa [saved] using which⟩
    simp only [List.mem_append, List.mem_cons, List.map_cons] at hs ⊢; grind

/-! ## The setup of a system call -/

/-- A `mapM` into `Option` gives a list exactly when it gives each element's image at its
index. -/
theorem mapM_some_iff {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys ↔
      xs.length = ys.length ∧ ∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = some ys[i]
  | [], ys => by cases ys <;> simp [eq_comm]
  | x :: xs, ys => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, mapM_some_iff]
    constructor
    · rintro ⟨y, hy, ys, ⟨len, each⟩, rfl⟩
      refine ⟨by simp [len], fun i h h' => ?_⟩
      cases i <;> first | exact hy | exact each _ (by simp at h; omega) (by simp at h'; omega)
    · rintro ⟨len, each⟩
      cases ys with
      | nil => simp at len
      | cons y ys => exact ⟨y, each 0 (by simp) (by simp), ys, ⟨by simpa using len,
          fun i h h' => each (i + 1) (by simp; omega) (by simp; omega)⟩, rfl⟩

/-- A move of `regMoves` moves a source of the list to a register of the list. -/
theorem regMoves_mem {regs : List Reg} {srcs : List Src} {m : Backend.Move Spot}
    (h : m ∈ regMoves regs srcs) : ∃ r ∈ regs, m.dst = .reg r ∧ m.src ∈ srcs := by
  simp only [regMoves, List.mem_map] at h
  obtain ⟨⟨r, src⟩, hp, rfl⟩ := h
  exact ⟨r, (List.of_mem_zip hp).1, rfl, (List.of_mem_zip hp).2⟩

/-- The moves of a system call's setup write distinct registers. -/
theorem regMoves_nodup (srcs : List Src) :
    ((regMoves [.rax, .rdi, .rsi, .rdx, .r8, .r9] srcs).map (·.dst)).Nodup := by
  rcases srcs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;>
    simp [regMoves]

/-- A modelled system call's number is below `2^64` and it takes at most three arguments. -/
theorem linuxSyscallArity_lt {number arity : Nat} (h : linuxSyscallArity number = some arity) :
    number < 2 ^ 64 ∧ arity ≤ 3 := by
  unfold linuxSyscallArity at h
  split at h <;> cases h <;> decide

/-- What `syscallSetup` checked: the number is a constant of a modelled call with as many
arguments as follow it, so no fifth argument goes to `r10`, and the rest is the parallel move. -/
theorem syscallSetup_ok {ctx : SelCtx} {srcs : List Src} {code : List Instr}
    (h : syscallSetup ctx srcs = .ok code) :
    ∃ number, srcs.head? = some (.imm number) ∧ linuxSyscallArity number = some (srcs.length - 1) ∧
      moves.parallelMove .r11 (regMoves [.rax, .rdi, .rsi, .rdx, .r8, .r9] srcs) = .ok code := by
  unfold syscallSetup at h
  simp only [bind, Except.bind, pure, Except.pure, Backend.SelCtx.refuse] at h
  split at h
  · rename_i number head
    split at h
    · cases h
    rename_i arity
    have arity' : linuxSyscallArity number = some (srcs.length - 1) := by simpa using arity
    have short : srcs.length ≤ 4 := by have := (linuxSyscallArity_lt arity').2; omega
    rw [List.getElem?_eq_none (by omega), List.eraseIdx_of_length_le short] at h
    split at h <;> cases h
    exact ⟨number, head, arity', by simpa⟩
  · cases h

/-- **The parallel move of a system call's setup runs.** Every register of the moves ends holding
its source's word from before, and only those registers and `r11` are written. The moves go
through `parallelMoveGo` with `r11` as temporary; `parallelMoveGo_correct` gives the words the
destinations end with, and `run_regMoves` runs them, every destination being a register. -/
theorem regMoves_runs {state : MachState} {srcs : List Src} {code : List Instr}
    (defined : ∀ a, state.undef a = false)
    (held : ∀ src ∈ srcs, ∃ value, target.srcValue state src = some value)
    (ran : moves.parallelMove .r11 (regMoves [.rax, .rdi, .rsi, .rdx, .r8, .r9] srcs) = .ok code) :
    ∃ final, target.Straight code state final ∧
      (∀ m ∈ regMoves [.rax, .rdi, .rsi, .rdx, .r8, .r9] srcs,
        target.spotValue final m.dst = target.srcValue state m.src) ∧
      ∃ regs : List Reg, target.Writes regs [] state final ∧
        ∀ r ∈ regs, r ∈ saveOrder ∨ r ∈ scratchRegs := by
  generalize hmoves : regMoves [.rax, .rdi, .rsi, .rdx, .r8, .r9] srcs = moveList at ran ⊢
  have inMoves : ∀ m ∈ moveList, ∃ r ∈ ([.rax, .rdi, .rsi, .rdx, .r8, .r9] : List Reg),
      m.dst = .reg r ∧ m.src ∈ srcs := fun m hm => regMoves_mem (hmoves ▸ hm)
  have regsOk : ∀ r ∈ ([.rax, .rdi, .rsi, .rdx, .r8, .r9] : List Reg),
      r ∈ saveOrder ∧ r ≠ .r11 := by decide
  -- the code is that of the moves `parallelMoveGo` orders: x86-64 with `r11` as temporary is a
  -- target that `parallelMove_seq` applies to
  obtain ⟨seq, hgo, rfl⟩ : ∃ seq : List (Backend.Move Spot), parallelMoveGo (.reg .r11)
      (2 * (moveList.filter fun move => !move.src.reads move.dst).length + 1)
      (moveList.filter fun move => !move.src.reads move.dst) = .ok seq ∧
      code = moves.movesCode seq :=
    SelTarget.parallelMove_seq (t := { target with kit := { kit with temp := .r11 } }) ran
  generalize hkept : moveList.filter (fun move => !move.src.reads move.dst) = kept at hgo
  have keptIn : ∀ m ∈ kept, m ∈ moveList := fun m hm => (List.mem_filter.mp (hkept ▸ hm)).1
  have distinct : (moveList.map (·.dst)).Nodup := hmoves ▸ regMoves_nodup srcs
  have noTemp : ∀ m ∈ moveList, m.dst ≠ .reg .r11 := fun m hm => by
    obtain ⟨r, hr, e, -⟩ := inMoves m hm; rw [e]; intro h; cases h; exact (regsOk _ hr).2 rfl
  -- every source is known and holds the word `store` gives
  obtain ⟨known, hknown⟩ : ∃ known : List Spot, ∀ s, s ∈ known ↔ .loc s ∈ srcs :=
    ⟨srcs.filterMap fun src => match src with | .loc s => some s | .imm _ => none,
      fun s => by simp only [List.mem_filterMap]; constructor <;> grind⟩
  have values : ∀ src ∈ srcs, target.srcValue state src =
      some (src.eval fun s : Spot => (target.spotValue state s).getD 0) := fun src hs => by
    obtain ⟨value, h⟩ := held src hs
    cases src <;>
      first | rfl | exact h.trans (congrArg some (congrArg (fun o => Option.getD o 0) h).symm)
  generalize (fun s : Spot => (target.spotValue state s).getD 0) = store at values
  -- the ordered moves make the moves at once, write registers of the save order and `r11`, and
  -- read only known spots
  have done := parallelMoveGo_correct (.reg .r11) _ kept seq store
    (distinct.sublist (hkept ▸ List.filter_sublist.map _)) (fun m hm => noTemp m (keptIn m hm)) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ := parallelMoveGo_reads (.reg .r11) _ kept seq known hgo
    fun m hm s hs => (hknown s).mpr (hs ▸ (inMoves m (keptIn m hm)).elim fun _ h => h.2.2)
  have seqRegs : ∀ m ∈ seq, ∃ d, m.dst = .reg d ∧ (d ∈ saveOrder ∨ d ∈ scratchRegs) := by
    intro m hm
    rcases dstsSeq m hm with h | h
    · obtain ⟨m', hm', e⟩ := List.mem_map.mp h
      obtain ⟨r, hr, e', -⟩ := inMoves m' (keptIn m' hm')
      exact ⟨r, e.symm.trans e', .inl (regsOk r hr).1⟩
    · exact ⟨.r11, h, .inr (by decide)⟩
  -- the code runs them
  obtain ⟨final, straight, holdsFinal, writes⟩ := run_regMoves known seq state store
    ⟨seqRegs, knownSeq, fun s hs => values (.loc s) ((hknown s).mp hs), defined⟩
  refine ⟨final, straight, fun m hm => ?_, writes⟩
  obtain ⟨-, -, -, hsrc⟩ := inMoves m hm
  refine Eq.trans ?_ (values m.src hsrc).symm
  by_cases self : m.src.reads m.dst = true
  · -- a move of a register to itself was dropped, and no other move writes the register
    have srcIs := (Src.reads_iff _ _).mp self
    have notKept : m.dst ∉ kept.map (·.dst) := fun h => by
      obtain ⟨m', hm', e⟩ := List.mem_map.mp h
      cases nodup_map_inj distinct (keptIn m' hm') hm e
      rw [← hkept] at hm'; simp [self] at hm'
    refine (holdsFinal m.dst (by simp [(hknown _).mpr (srcIs ▸ hsrc)])).trans ?_
    rw [done.others m.dst notKept (noTemp m hm), srcIs]; rfl
  · have hk : m ∈ kept := hkept ▸ List.mem_filter.mpr ⟨hm, by simpa using self⟩
    exact (holdsFinal m.dst (by simp [writtenSeq m hk])).trans (by rw [done.dsts m hk])

/-- **The setup of a system call puts its number and arguments where `syscall` reads them**,
writing only registers of the save order and `r11`. The number is a constant with at most three
arguments after it, so the setup is the parallel move of `regMoves_runs`, which leaves each word
in its register. -/
theorem setup_runs (ctx : SelCtx) (base : BitVec 64) (state : MachState)
    (args : List (Lin.Operand (Loc Reg))) (code : List Instr) (vals : List (BitVec 64))
    (selected : syscallSetup ctx (args.map ctx.src) = .ok code)
    (body : target.InBody base ctx.frame.stackBytes state)
    (_ok : ∀ arg ∈ args, target.OperandOk ctx.frame arg)
    (held : (args.map ctx.src).mapM (target.srcValue state) = some vals) :
    ∃ next, target.Straight code state next ∧ trapReady next vals ∧
      ∃ regs : List Reg, target.Writes regs [] state next ∧
        ∀ r ∈ regs, r ∈ saveOrder ∨ r ∈ scratchRegs := by
  generalize args.map ctx.src = srcs at selected held
  obtain ⟨number, head, arity, ran⟩ := syscallSetup_ok selected
  obtain ⟨len, each⟩ := mapM_some_iff (α := Src).mp held
  obtain ⟨final, straight, dsts, writes⟩ := regMoves_runs body.defined (fun src hs => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs; exact ⟨_, each j hj (by omega)⟩) ran
  refine ⟨final, straight, ?_, writes⟩
  -- the register of each word holds it
  have atIndex : ∀ j (h : j < srcs.length) (h6 : j < 6),
      final.regs ([.rax, .rdi, .rsi, .rdx, .r8, .r9] : List Reg)[j] = some vals[j] := by
    intro j h h6
    have := dsts _ (List.getElem_mem (l := regMoves [.rax, .rdi, .rsi, .rdx, .r8, .r9] srcs)
      (n := j) (by simp [regMoves]; omega))
    simp only [regMoves, List.getElem_map, List.getElem_zip] at this
    exact this.trans (each j h (by omega))
  -- the number is the first word and the arguments the rest
  rcases srcs with _ | ⟨src, tail⟩
  · simp at head
  obtain rfl : src = .imm number := Option.some.inj head
  rcases vals with _ | ⟨word, rest⟩
  · simp at len
  have hword : word = BitVec.ofNat 64 number := (Option.some.inj (each 0 (by simp) (by simp))).symm
  obtain ⟨small, few⟩ := linuxSyscallArity_lt arity
  simp only [List.length_cons, Nat.add_right_cancel_iff] at len few arity
  refine ⟨word, rest, rfl, ?_, atIndex 0 (by simp) (by decide), fun i h h' => ?_⟩
  · rw [hword, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, ← len]; simpa using arity
  · have := atIndex (i + 1) (by simp; omega) (by omega)
    rcases i with _ | _ | _ | i <;> first | exact this | omega

/-! ## The trap -/

/-- **The trap makes the system call.** At an assembled `syscall`, from a state that holds the
number and arguments and defines every byte, one step makes the call: it ends the process at an
`exit`, and otherwise falls through with the memory and events of the call, `rcx` and `r11`
changed and the result in `rax`, which the copy after it moves to `r11`. -/
theorem trap_step (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (vals : List (BitVec 64)) (outcome : CallOutcome 64)
    (placed : target.Placed env placement instrs asm state.mem) (hget : instrs[i]? = some .syscall)
    (hrip : state.rip = codeAddr placement asm i) (hrun : state.exitStatus = none)
    (ready : trapReady state vals) (defined : ∀ a, state.undef a = false)
    (perform : env.syscalls.perform env.oracle state.world state.mem vals = some outcome) :
    ∃ next, step env state = some next ∧ next.world = outcome.world ∧
      (linuxSyscallExits (vals.headD 0).toNat = true → next.exitStatus.isSome) ∧
      (linuxSyscallExits (vals.headD 0).toNat = false → next.exitStatus = none ∧
        next.rip = codeAddr placement asm (i + 1) ∧
        ∃ final, target.Straight [.movRR .r11 .rax] next final ∧
          final.regs .r11 = outcome.results.head? ∧
          (∀ r, r ∉ saveOrder → r ∉ scratchRegs → final.regs r = state.regs r) ∧
          (∀ r, (state.regs r).isSome → (final.regs r).isSome) ∧
          final.mem = outcome.mem ∧ (∀ a, final.undef a = false) ∧
          final.world = outcome.world ∧ final.exitStatus = none) := by
  obtain ⟨number, rest, rfl, arity, rax, args⟩ := ready
  obtain ⟨bytes, code⟩ := assembledAt placed
  obtain ⟨result, results⟩ : ∃ result, outcome.results = [result] := by
    simp only [SyscallSpec.perform] at perform
    split at perform <;> cases perform
    exact ⟨_, rfl⟩
  have few := (linuxSyscallArity_lt arity).2
  -- the machine reads the number and the arguments, and every buffer is defined
  have regs : (syscallArgRegs.take rest.length).mapM state.regs = some rest :=
    mapM_some_iff.mpr ⟨by simp [syscallArgRegs]; omega, fun i h h' => by
      simp only [List.getElem_take]; exact args i h' (by simp [syscallArgRegs] at h ⊢; omega)⟩
  have defIn : ∀ (buffers : SyscallBuffers) args, buffers.definedIn args state = true := by
    simp [SyscallBuffers.definedIn, MachState.anyUndef, defined]
  rw [step_at (expected := .plain .syscall) code hrun hrip hget (fun _ h => by cases h) rfl rfl]
  simp only [exec, linuxSyscall, rax, arity, regs, perform, results, defIn, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, List.head?_cons, List.headD_cons, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
  -- the copy of the result to `r11`, after a call that marks the bytes it writes defined
  have copy : ∀ next : MachState, next.regs .rax = some result →
      run [.movRR .r11 .rax] next = some { next.setReg .r11 result with rip := next.rip } :=
    fun next h => by simp [execPlain, h]
  refine ⟨trivial, fun exits => by simp [exits], fun exits => ⟨by simp [exits], trivial, _,
    straight_of_run (by decide) (copy _ (by simp [MachState.setReg, MachState.forgetRegs])), ?_⟩⟩
  cases (env.syscalls.buffers number.toNat (rest.map (·.toNat))).output <;>
    simp [MachState.setReg, MachState.forgetRegs, MachState.markBytes, defined, exits]
  all_goals exact ⟨fun r => by cases r <;> simp [saveOrder, scratchRegs],
    fun r h => by cases r <;> simp_all⟩

end Millipede.X64.Sel
