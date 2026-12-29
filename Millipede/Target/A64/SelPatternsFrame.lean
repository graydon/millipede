module

public import Millipede.Target.A64.SelPatternsOps

/-!
# The AArch64 prologue, epilogue and system-call setup

`enter_runs` and `leave_runs` prove the head of the prologue and the epilogue before its return,
`setup_runs` proves the setup of a system call, and `pieces_noLabels` shows that no piece other
than a binary operation defines a label.

The prologue and the epilogue are the shared `Backend.SelTarget.FrameCode.Facts.enter_runs` and
`leave_runs` for `frameCode`: the record of `x29` and `x30` pushed and popped, `sp` moved in steps
of at most 4080 bytes by `RunsIn.spSteps`, and the registers saved and restored by `str` and `ldr`
through `sp`. The setup of a system call is the shared `Backend.SelTarget.SetupFacts.runs`: a
parallel move to `x0` through `x5`, then the number into `x8`.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)
open Millipede.Lin (Loc)

/-! ## Moving `sp` -/

/-- A subtraction that does not wrap. -/
public theorem ofNat_sub_ofNat {v k : Nat} (le : k ≤ v) (_ : v < 2 ^ 64) :
    BitVec.ofNat 64 v - BitVec.ofNat 64 k = BitVec.ofNat 64 (v - k) :=
  BitVec.eq_of_toNat_eq
    (by
      simp [BitVec.toNat_sub]
      omega)

/-- Direction and address bounds for a sequence of `sp` adjustments. This is data. -/
private structure SpStepRange where
  /-- whether `sp` moves downward -/
  down : Bool
  /-- lower bound on `sp` -/
  low : Nat
  /-- upper bound on `sp` -/
  high : Nat

/-- Proof-only entry preconditions for `RunsIn.spSteps`. -/
private structure SpStepsReady (r : SpStepRange) (steps : List Nat) (state : MachState) (v : Nat) :
    Prop where
  /-- the upper bound fits in 64 bits -/
  bound : r.high < 2 ^ 64
  /-- `sp` initially holds `v` -/
  spAt : state.regs .sp = some (BitVec.ofNat 64 v)
  /-- `v` and `v ± steps.sum` lie inside `[r.low, r.high]` -/
  within : if r.down then r.low + steps.sum ≤ v ∧ v ≤ r.high else r.low ≤ v ∧ v + steps.sum ≤ r.high

/-- Steps that move `sp` down or up keep it between its two ends. -/
private theorem RunsIn.spSteps {r : SpStepRange} {state : MachState} {v : Nat} (steps : List Nat)
    (ready : SpStepsReady r steps state v) :
    target.RunsIn r.low r.high
      (steps.map fun k => if r.down then .subImm .sp .sp k else .addImm .sp .sp k) state
      (state.setReg .sp (BitVec.ofNat 64 (if r.down then v - steps.sum else v + steps.sum))) := by
  induction steps generalizing state v with
  | nil =>
    have hwithin := ready.within
    have hbounds : r.low ≤ v ∧ v ≤ r.high := by
      cases hdown : r.down <;> simp [hdown] at hwithin <;> omega
    simpa [MachState.setReg_self ready.spAt] using
      SelTarget.RunsIn.nil (t := target) state
        ⟨_, ready.spAt, by
          simp
          have := ready.bound
          omega, by
          simp
          have := ready.bound
          omega⟩
  | cons k rest ih =>
    have hwithin := ready.within
    have hbound := ready.bound
    have hbounds : r.low ≤ v ∧ v ≤ r.high := by
      cases hdown : r.down <;> simp [hdown] at hwithin <;> omega
    let moved := if r.down then v - k else v + k
    have next :=
      ih (state := state.setReg .sp (BitVec.ofNat 64 moved)) (v := moved)
        ⟨hbound, by simp, by cases hdown : r.down <;> simp [moved, hdown] at hwithin ⊢ <;> omega⟩
    rw [MachState.setReg_setReg,
      show
        (if r.down then moved - rest.sum else moved + rest.sum) =
          (if r.down then v - (k :: rest).sum else v + (k :: rest).sum)
        by cases hdown : r.down <;> simp [moved, hdown] <;> omega] at next
    refine
      SelTarget.RunsIn.cons (t := target) (if r.down then .subImm .sp .sp k else .addImm .sp .sp k)
        _ state (state.setReg .sp (BitVec.ofNat 64 moved)) _
        ⟨_, ready.spAt, by
          simp
          omega, by
          simp
          omega⟩
        (by cases r.down <;> rfl) ?_ next
    cases hdown : r.down <;> simp [hdown] at hwithin
    · simp [execBasic, ready.spAt, moved, hdown, BitVec.ofNat_add]
      rfl
    · simp [execBasic, ready.spAt, moved, hdown, ofNat_sub_ofNat (show k ≤ v by omega) (by omega)]
      rfl

/-- The steps `moveSp` moves `sp` by: steps of 4080 bytes and the rest. -/
public def spStepsOf (bytes : Nat) : List Nat :=
  List.replicate (bytes / 4080) 4080 ++ if bytes % 4080 = 0 then [] else [bytes % 4080]

/-- `moveSp` moves `sp` by its steps, which add up to `bytes`. -/
public theorem moveSp_eq (down : Bool) (bytes : Nat) :
    moveSp down bytes =
        (spStepsOf bytes).map (fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k) ∧
      (spStepsOf bytes).sum = bytes :=
  ⟨by
    cases down <;> by_cases h : bytes % 4080 = 0 <;>
      simp [moveSp, spStepsOf, List.map_replicate, h],
    by
    simp only [spStepsOf]
    split <;> simp <;> omega⟩

/-! ## The prologue and the epilogue -/

/-- AArch64's frame code: the record of `x29` and `x30`, `x29` pointed at it, `sp` moved by
`moveSp`, and the registers saved and restored by `str` and `ldr` through `sp`. This is data. -/
private def frameCode : target.FrameCode where
  ra := .x30
  scratch := []
  setFp := [.addImm .x29 .sp 0]
  moveSp := moveSp
  store r offset := [.str .w8 r .sp offset]
  load r offset := [.ldr .w8 r .sp offset]

/-- AArch64's frame code runs as the shared proofs of the prologue and the epilogue need. -/
private theorem frameFacts : frameCode.Facts where
  enter _ _ := rfl
  leave _ _ := rfl
  retBytes := rfl
  retAt _ _ h := h
  retAt_of state next addr _ h := h
  wordBytes_le := by decide
  scratch := by simp [frameCode]
  raReserved := by decide
  kept := by decide
  callee := by decide
  setFp state sp held :=
    ⟨_,
      Runs.setReg (u := ⟨.addImm .x29 .sp 0, .x29, sp + BitVec.ofNat 64 0⟩) (state := state)
        ⟨rfl, by
          simp [execBasic, show state.regs .sp = some sp from held]
          rfl, show Reg.x29 ≠ .sp by decide⟩,
      by simp⟩
  moveSp down low bytes state noWrap held := by
    obtain ⟨code, sum⟩ := moveSp_eq down bytes
    have run :=
      RunsIn.spSteps (r := ⟨down, low, low + bytes⟩) (spStepsOf bytes)
        ⟨noWrap, held, by cases down <;> simp [sum]⟩
    rw [← code, sum] at run
    refine
      ⟨state.setReg .sp (BitVec.ofNat 64 (if down then low else low + bytes)), by
        cases down <;> simpa [frameCode] using run,
        (writes_setReg state .sp _).mono (by simp [frameCode]) (by simp), by simp⟩
  store base size state reg offset value body fits held _ :=
    ⟨_, Runs.strSlot (b := ⟨base, size, state⟩) body (st := ⟨reg, offset, value⟩) held fits⟩
  load base size state reg offset value body held callee :=
    ⟨_,
      Runs.ldrSlot (b := ⟨base, size, state⟩) body (load := ⟨reg, offset, value⟩)
        (by
          rintro rfl
          revert callee
          decide)
        held,
      by simp⟩

/-- The head of the prologue moves `sp` to the body's, writes only the saved area at the top of
the frame, and changes no register except `sp`, `x29`, and scratch registers. -/
public theorem enter_runs : target.EnterRuns :=
  frameFacts.enter_runs

/-- The epilogue before its return restores `x29` and the saved registers to their entry values,
moves `sp` back to the caller's, and writes no memory. -/
public theorem leave_runs : target.LeaveRuns :=
  frameFacts.leave_runs

/-! ## The setup of a system call -/

/-- Decomposed parts of an accepted `syscallSetupWith` call. This is data. -/
private structure SyscallSetupParts where
  /-- canonical x86-64 Linux syscall number -/
  number : Nat
  /-- argument sources after the syscall number -/
  rest : List Src
  /-- native AArch64 Linux syscall number -/
  native : Nat
  /-- instructions performing the parallel move into argument registers -/
  argCode : List Instr

/-- Evidence that `syscallSetupWith ctx args = .ok code` decomposes into `parts`. This is
proof-only evidence. -/
private structure SyscallSetupOut (args : List Src) (code : List Instr)
    (parts : SyscallSetupParts) : Prop where
  /-- `args` starts with immediate `parts.number` followed by `parts.rest` -/
  argsEq : args = .imm parts.number :: parts.rest
  /-- `parts.number` maps to native syscall number `parts.native` -/
  nativeEq : genericNumber parts.number = some parts.native
  /-- the modelled arity matches `parts.rest.length` -/
  arityEq : linuxSyscallArity parts.number = some parts.rest.length
  /-- the parallel move into syscall argument registers produces `parts.argCode` -/
  moveOk : kit.parallelMove kit.temp (regMoves syscallArgRegs parts.rest) = .ok parts.argCode
  /-- `code` is `parts.argCode` followed by loading `parts.native` into `x8` -/
  codeEq : code = parts.argCode ++ movImm .x8 parts.native

/-- What the setup of a system call accepts: a constant number the model supports with as many
arguments as the call passes, and moves of the arguments that the parallel move makes. -/
private theorem syscallSetupWith_ok (ctx : SelCtx) (args : List Src) (code : List Instr)
    (selected : syscallSetupWith ctx args = .ok code) :
    ∃ parts : SyscallSetupParts, SyscallSetupOut args code parts := by
  rcases args with _ | ⟨(_ | _) | number, rest⟩
  · simp [syscallSetupWith, SelCtx.refuse, bind, Except.bind] at selected
  · simp [syscallSetupWith, SelCtx.refuse, bind, Except.bind] at selected
  · simp [syscallSetupWith, SelCtx.refuse, bind, Except.bind] at selected
  · simp [syscallSetupWith, SelCtx.refuse, bind, Except.bind] at selected
    cases hnative : genericNumber number with
    | none => simp [hnative] at selected
    | some native =>
      cases harity : linuxSyscallArity number with
      | none => simp [hnative, harity] at selected
      | some arity =>
        simp only [hnative, harity] at selected
        by_cases same : arity = rest.length
        · simp only [same, ↓reduceIte] at selected
          cases hmove : moves.parallelMove scratch0 (regMoves syscallArgRegs rest) with
          | error err => simp [hmove, pure, Except.pure] at selected
          | ok argCode =>
            simp only [hmove, pure, Except.pure, Except.ok.injEq] at selected
            rw [same] at harity
            exact ⟨⟨number, rest, native, argCode⟩, ⟨rfl, hnative, harity, hmove, selected.symm⟩⟩
        · simp [same] at selected

/-- What a parallel move needs of AArch64. -/
private theorem moveLaws : target.MoveLaws :=
  ⟨moveTo_runs, by decide, by decide, by decide, by decide⟩

/-- The setup of a system call puts its number and arguments where `svc` reads them, changing
only registers of the save order and scratch registers. -/
public theorem setup_runs : target.SetupRunsFor target.trapReady :=
  SelTarget.SetupFacts.runs (t := target) (argRegs := syscallArgRegs) (numReg := .x8) (numCode :=
    movImm .x8)
    { moveLaws
      accepts := fun ctx args code selected => by
        obtain ⟨parts, out⟩ := syscallSetupWith_ok ctx args code selected
        exact
          ⟨parts.number, parts.rest, parts.native, parts.argCode, out.argsEq, out.nativeEq,
            out.arityEq, out.moveOk, out.codeEq⟩
      regsOk := by decide
      nodup := by decide
      numSaved := by decide
      alloc := by decide
      number := fun n st => ⟨_, Runs.movImm (by decide) st n, by simp⟩ }

/-- Proof-only outcome of running `syscallSetup` on AArch64. -/
public structure SetupOut (code : List Instr) (vals : List (BitVec 64)) (state next : MachState)
    (regs : List Reg) : Prop where
  /-- the setup code runs straight from `state` to `next` -/
  run : target.Straight code state next
  /-- the syscall registers hold `vals` in `next` -/
  ready : target.trapReady next vals
  /-- only `regs` are written and memory is untouched -/
  writes : target.Writes regs [] state next
  /-- every written register is in `saveOrder` or scratch -/
  regsOk : ∀ r ∈ regs, r ∈ target.kit.saveOrder ∨ r ∈ target.kit.conv.scratch

/-- Bundled inputs for `setup_out`. This is a mix of data and proof-only evidence. -/
public structure SetupSite where
  /-- selector context -/
  ctx : SelCtx
  /-- stack base address -/
  base : BitVec 64
  /-- starting machine state -/
  state : MachState
  /-- Lin operand list passed to the syscall -/
  args : List (Lin.Operand (Loc Reg))
  /-- selected setup instructions -/
  code : List Instr
  /-- evaluated syscall number and arguments -/
  vals : List (BitVec 64)
  /-- the frame word size matches `target.wordBytes` -/
  wordBytesOk : ctx.frame.wordBytes = target.wordBytes
  /-- `kit.syscallSetup` produced `code` -/
  selected : target.kit.syscallSetup ctx (args.map ctx.src) = .ok code
  /-- `state` lies in the body of the frame -/
  body : InBody target base ctx.frame.stackBytes state
  /-- every operand in `args` is valid in `ctx.frame` -/
  argsOk : ∀ a ∈ args, target.OperandOk ctx.frame a
  /-- evaluating `args` in `state` yields `vals` -/
  valsEq : (args.map ctx.src).mapM (target.srcValue state) = some vals

/-- Running `syscallSetup` produces a structured `SetupOut` witness. -/
public theorem setup_out (s : SetupSite) :
    ∃ next regs, SetupOut s.code s.vals s.state next regs := by
  have h :=
    setup_runs s.ctx s.base s.state s.args s.code s.vals s.wordBytesOk s.selected s.body s.argsOk
      s.valsEq
  obtain ⟨next, hNext⟩ := h
  obtain ⟨regs, hRegs⟩ := hNext.2.2
  exact ⟨next, regs, hNext.1, hNext.2.1, hRegs.1, hRegs.2⟩

/-! ## Labels -/

/-- A move has no label instruction. -/
@[simp]
private theorem label_not_mem_moveTo (dst : Spot) (src : Src) (l : Nat) :
    Instr.label l ∉ moveTo dst src := fun h => moveTo_plain dst src _ h l rfl

/-- Code without a label instruction defines no label. -/
public theorem noLabels_of {code : List Instr} (none : ∀ l, Instr.label l ∉ code) :
    target.NoLabels code := fun instr mem l e =>
  none l
    (by
      rw [target_ctl_label] at e
      rw [← e]
      exact mem)

/-- The pieces other than binary operations and labels define no label. -/
public theorem pieces_noLabels (ctx : SelCtx) :
    (∀ dst total code, target.kit.frameAddr ctx dst total = .ok code → target.NoLabels code) ∧
      (∀ dst width addr offset code,
        target.kit.load ctx dst width addr offset = .ok code → target.NoLabels code) ∧
      (∀ width addr offset src code,
        target.kit.store ctx width addr offset src = .ok code → target.NoLabels code) ∧
      (∀ src l, target.NoLabels (target.kit.jnz src l)) ∧
      (∀ cmp lhs rhs l, target.NoLabels (target.kit.jcmp cmp lhs rhs l)) ∧
      (∀ args code, target.kit.syscallSetup ctx args = .ok code → target.NoLabels code) ∧
      target.NoLabels target.kit.trapPost ∧
      (∀ frame, target.NoLabels (target.kit.enter frame)) ∧
      (∀ frame, target.NoLabels (target.kit.leave frame)) := by
  have notMoveSp (down : Bool) (bytes l : Nat) : Instr.label l ∉ A64.moveSp down bytes := by
    rw [(moveSp_eq down bytes).1]
    cases down <;> simp
  refine
    ⟨fun dst total code s =>
      noLabels_of fun l => by
        cases s
        simp only [selectFrameAddr]
        split <;> simp,
      fun dst width addr offset code s =>
      noLabels_of fun l => by
        cases s
        simp [selectLoad],
      fun width addr offset src code s =>
      noLabels_of fun l => by
        cases s
        simp [selectStore],
      fun src l => noLabels_of fun l' => by simp [kit], fun cmp lhs rhs l =>
      noLabels_of fun l' => by simp [kit], fun args code s =>
      noLabels_of fun l => by
        obtain ⟨parts, out⟩ := syscallSetupWith_ok ctx args code s
        obtain ⟨_, -, harg⟩ := SelTarget.parallelMove_seq (t := target) out.moveOk
        rw [out.codeEq, harg]
        simp [MoveKit.movesCode],
      noLabels_of fun l => by simp [kit], fun frame =>
      noLabels_of fun l => by simp [kit, A64.enter, pushRecord, notMoveSp], fun frame =>
      noLabels_of fun l => by simp [kit, A64.leave, notMoveSp]⟩

end Millipede.A64
