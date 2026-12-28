module

public import Millipede.Compile.FlatSem
public import Millipede.Core.Noninterference

/-!
# Constant-time leakage traces for Flat

A constant-time leakage trace for Flat records the microarchitectural observations of running a
`Flat.Stmt`: branch conditions (`ite`), memory access addresses (`load` and `store`),
variable-latency binary operations (`udiv`, `urem`, `sdiv`, `srem`), calls (including the
public projection of extern events), and system calls.

`Stmt.leak` computes the trace by structural recursion on fuel alongside `Flat.exec`, and
`Fn.leak` lifts it to a function call. `Stmt.leak_fuel_mono` shows that additional fuel never
changes a defined leakage trace.
-/

namespace Millipede.Flat

open Millipede (ExternAnswer ExternCall World)
open Millipede.Core (Callee FnLabels)
open Millipede.Core.Noninterference (publicEvent)

/-- A single observation in the constant-time leakage trace of a Flat execution. -/
public inductive LeakEvent where
  /-- a branch condition evaluated by `ite` (`true` when nonzero, `false` when zero) -/
  | branch (cond : Bool)
  /-- a memory load address and access width -/
  | load (addr : Nat) (width : Width)
  /-- a memory store address and access width -/
  | store (addr : Nat) (width : Width)
  /-- a variable-latency binary operation (`udiv`, `urem`, `sdiv`, `srem`) with its operands -/
  | varOp (op : BinOp) (lhs rhs : Nat)
  /-- a call to a symbol -/
  | call (sym : String)
  /-- a system call -/
  | syscall
  /-- the public projection of an extern event emitted by a C call or system call -/
  | extern (ev : ExternCall × Option ExternAnswer)
  deriving Repr, @[expose] DecidableEq

/-- A constant-time leakage trace: the sequence of observations emitted during execution. -/
public abbrev LeakTrace := List LeakEvent

/-- Context for computing the constant-time leakage trace of a Flat statement. This is data. -/
public structure LeakCtx (width : Nat) where
  /-- evaluation context -/
  ctx : Ctx width
  /-- declared labels for callees, used to project extern events -/
  labels : Callee → Option FnLabels
  /-- leakage trace of each Millipede function symbol -/
  fnLeak : String → World → List (Word width) → Memory → Option LeakTrace

/-- Whether a Flat binary operation has variable latency (`udiv`, `urem`, `sdiv`, `srem`). -/
@[expose] public def BinOp.isVarLatency : BinOp → Bool
  | .udiv | .urem | .sdiv | .srem => true
  | _ => false

/-- The leakage trace of one Flat statement that has no substatements, or `none` when execution
is stuck. -/
@[expose] public def Stmt.leakSimple {width : Nat} (lctx : LeakCtx width) (st : State width) :
    Stmt → Option LeakTrace
  | .skip | .mov _ _ | .frameAddr _ _ | .ret _ | .br _ | .tick _ => some []
  | .bin _ op lhs rhs =>
    if op.isVarLatency then
      some [.varOp op (lhs.eval st.frame).toNat (rhs.eval st.frame).toNat]
    else some []
  | .load _ accessWidth addr offset =>
    let eff := effectiveAddr (addr.eval st.frame) offset
    (loadWord width st.mem accessWidth.bytes eff).map fun _ => [.load eff accessWidth]
  | .store accessWidth addr offset src =>
    let eff := effectiveAddr (addr.eval st.frame) offset
    (storeWord st.mem accessWidth.bytes eff (src.eval st.frame)).map fun _ =>
      [.store eff accessWidth]
  | .call sym args dsts cCall =>
    let argVals := args.map (·.eval st.frame)
    match lctx.ctx.env sym st.world argVals st.mem with
    | none => none
    | some out =>
      if out.results.length = dsts.length then
        if cCall then
          match out.world.reverse.head? with
          | some ev => some [.call sym, .extern (publicEvent lctx.labels ev)]
          | none => some [.call sym]
        else
          (lctx.fnLeak sym st.world argVals st.mem).map fun tr => .call sym :: tr
      else none
  | .syscall args _ =>
    let argVals := args.map (·.eval st.frame)
    match lctx.ctx.syscalls.perform lctx.ctx.oracle st.world st.mem argVals with
    | none => none
    | some out =>
      if out.results.length = 1 then
        match out.world.reverse.head? with
        | some ev => some [.syscall, .extern (publicEvent lctx.labels ev)]
        | none => some [.syscall]
      else none
  | _ => none

/-- The constant-time leakage trace of running a Flat statement with `fuel`, or `none` when
execution is stuck or runs out of fuel. Mirrors `Flat.exec` structurally. -/
@[expose] public def Stmt.leak {width : Nat} (lctx : LeakCtx width) :
    Nat → Stmt → State width → Option LeakTrace
  | 0, _, _ => none
  | fuel + 1, .seq first second, st =>
    match exec lctx.ctx fuel first st, Stmt.leak lctx fuel first st with
    | .normal st', some lf => (Stmt.leak lctx fuel second st').map fun ls => lf ++ ls
    | .branch _ _, some lf => some lf
    | .ret _ _, some lf => some lf
    | _, _ => none
  | fuel + 1, .ite cond thenBranch elseBranch, st =>
    if cond.eval st.frame = 0 then
      (Stmt.leak lctx fuel elseBranch st).map fun le => .branch false :: le
    else
      (Stmt.leak lctx fuel thenBranch st).map fun lt => .branch true :: lt
  | fuel + 1, .block body, st => Stmt.leak lctx fuel body st
  | fuel + 1, .loop body, st =>
    match exec lctx.ctx fuel body st, Stmt.leak lctx fuel body st with
    | .branch 0 st', some lb => (Stmt.leak lctx fuel (.loop body) st').map fun rest => lb ++ rest
    | .branch (_ + 1) _, some lb => some lb
    | .normal _, some lb => some lb
    | .ret _ _, some lb => some lb
    | _, _ => none
  | _ + 1, s, st => Stmt.leakSimple lctx st s

/-- The constant-time leakage trace of running a Flat function on `args` in `world` and `mem`
with `fuel` and data block at `dataAddr`, or `none` when execution is stuck or runs out of
fuel. -/
@[expose] public def Fn.leak {width : Nat} (lctx : LeakCtx width) (fn : Fn)
    (fuel dataAddr : Nat) (world : World) (args : List (Word width)) (mem : Memory) :
    Option LeakTrace :=
  if args.length ≠ fn.params then none
  else
    match enterFrame mem dataAddr fn.dataBytes with
    | none => none
    | some entryMem =>
      let st : State width :=
        { frame := Frame.entry args dataAddr, mem := entryMem, world, cost := 0 }
      match exec lctx.ctx fuel fn.body st, Stmt.leak lctx fuel fn.body st with
      | .ret vals _, some tr => if vals.length = fn.results then some tr else none
      | .normal _, some tr => if fn.results = 0 then some tr else none
      | _, _ => none

/-! ## Fuel monotonicity -/

/-- If `Stmt.leak` succeeds at `fuel`, then `exec` did not run out of fuel. -/
public theorem Stmt.leak_exec_ne_outOfFuel {width : Nat} (lctx : LeakCtx width) :
    ∀ (fuel : Nat) (s : Stmt) (st : State width) (tr : LeakTrace),
      Stmt.leak lctx fuel s st = some tr → exec lctx.ctx fuel s st ≠ .outOfFuel
  | 0, _, _, _, h => by simp [Stmt.leak] at h
  | fuel + 1, .seq first second, st, tr, h => by
    simp only [Stmt.leak] at h
    cases hex : exec lctx.ctx fuel first st <;> simp [hex] at h
    · rename_i st'
      cases hl : Stmt.leak lctx fuel first st with
      | none => simp [hl] at h
      | some lf =>
        simp only [hl, Option.map_eq_some_iff] at h
        obtain ⟨ls, hls, _⟩ := h
        have h1 := Stmt.leak_exec_ne_outOfFuel lctx fuel first st lf hl
        have h2 := Stmt.leak_exec_ne_outOfFuel lctx fuel second st' ls hls
        simp [exec, hex, h2]
    · simp [exec, hex]
    · simp [exec, hex]
  | fuel + 1, .ite cond thenBranch elseBranch, st, tr, h => by
    simp only [Stmt.leak] at h
    split at h <;> rename_i hcond <;> simp only [Option.map_eq_some_iff] at h
    · obtain ⟨le, hle, _⟩ := h
      have h2 := Stmt.leak_exec_ne_outOfFuel lctx fuel elseBranch st le hle
      have hcond' : cond.eval st.frame = 0#width := hcond
      simp [exec, hcond', h2]
    · obtain ⟨lt, hlt, _⟩ := h
      have h2 := Stmt.leak_exec_ne_outOfFuel lctx fuel thenBranch st lt hlt
      have hcond' : cond.eval st.frame ≠ 0#width := hcond
      simp [exec, hcond', h2]
  | fuel + 1, .block body, st, tr, h => by
    simp only [Stmt.leak] at h
    have h1 := Stmt.leak_exec_ne_outOfFuel lctx fuel body st tr h
    simp only [exec]
    cases hex : exec lctx.ctx fuel body st with
    | branch d _ => cases d <;> simp
    | outOfFuel => exact absurd hex h1
    | _ => simp
  | fuel + 1, .loop body, st, tr, h => by
    simp only [Stmt.leak] at h
    cases hex : exec lctx.ctx fuel body st <;> simp [hex] at h
    · simp [exec, hex]
    · rename_i d st'
      cases d with
      | zero =>
        cases hl : Stmt.leak lctx fuel body st with
        | none => simp [hl] at h
        | some lb =>
          simp only [hl, Option.map_eq_some_iff] at h
          obtain ⟨rest, hrest, _⟩ := h
          have h2 := Stmt.leak_exec_ne_outOfFuel lctx fuel (.loop body) st' rest hrest
          simp [exec, hex, h2]
      | succ d' => simp [exec, hex]
    · simp [exec, hex]
  | _ + 1, .skip, _, _, _ | _ + 1, .mov _ _, _, _, _ | _ + 1, .bin _ _ _ _, _, _, _
  | _ + 1, .frameAddr _ _, _, _, _ | _ + 1, .br _, _, _, _ | _ + 1, .ret _, _, _, _
  | _ + 1, .tick _, _, _, _ => by
    simp [exec, execSimple]
  | _ + 1, .load _ _ _ _, _, _, _ => by
    simp [exec, execSimple]; split <;> simp
  | _ + 1, .store _ _ _ _, _, _, _ => by
    simp [exec, execSimple]; split <;> simp
  | _ + 1, .call _ _ _ _, _, _, _ => by
    simp only [exec, execSimple, finishCall]; split; simp; split <;> simp
  | _ + 1, .syscall _ _, _, _, _ => by
    simp only [exec, execSimple, finishCall]; split; simp; split <;> simp

private theorem Stmt.leak_fuel_succ {width : Nat} (lctx : LeakCtx width) (fuel : Nat) (s : Stmt)
    (st : State width) (tr : LeakTrace) (h : Stmt.leak lctx fuel s st = some tr) :
    Stmt.leak lctx (fuel + 1) s st = some tr := by
  induction fuel generalizing s st tr with
  | zero => simp [Stmt.leak] at h
  | succ n ih =>
    cases s with
    | seq first second =>
      simp only [Stmt.leak] at h ⊢
      cases hex : exec lctx.ctx n first st <;> simp [hex] at h
      · rename_i st'
        cases hl : Stmt.leak lctx n first st with
        | none => simp [hl] at h
        | some lf =>
          simp only [hl, Option.map_eq_some_iff] at h
          obtain ⟨ls, hls, rfl⟩ := h
          have hne : exec lctx.ctx n first st ≠ .outOfFuel := by simp [hex]
          rw [exec_fuel_mono lctx.ctx n 1 first st hne, hex, ih first st lf hl]
          dsimp only
          rw [ih second st' ls hls]
          rfl
      · have hne : exec lctx.ctx n first st ≠ .outOfFuel := by simp [hex]
        rw [exec_fuel_mono lctx.ctx n 1 first st hne, hex]
        cases hl : Stmt.leak lctx n first st <;> simp [hl] at h
        subst h; simp [ih first st _ hl]
      · have hne : exec lctx.ctx n first st ≠ .outOfFuel := by simp [hex]
        rw [exec_fuel_mono lctx.ctx n 1 first st hne, hex]
        cases hl : Stmt.leak lctx n first st <;> simp [hl] at h
        subst h; simp [ih first st _ hl]
    | ite cond thenBranch elseBranch =>
      simp only [Stmt.leak] at h ⊢
      split at h <;> rename_i hcond <;> simp only [Option.map_eq_some_iff] at h
      · obtain ⟨le, hle, rfl⟩ := h
        have hcond' : cond.eval st.frame = 0#width := hcond
        simp [hcond', ih elseBranch st le hle]
      · obtain ⟨lt, hlt, rfl⟩ := h
        have hcond' : cond.eval st.frame ≠ 0#width := hcond
        simp [hcond', ih thenBranch st lt hlt]
    | block body =>
      simp only [Stmt.leak] at h ⊢
      exact ih body st tr h
    | loop body =>
      simp only [Stmt.leak] at h ⊢
      cases hex : exec lctx.ctx n body st <;> simp [hex] at h
      · have hne : exec lctx.ctx n body st ≠ .outOfFuel := by simp [hex]
        rw [exec_fuel_mono lctx.ctx n 1 body st hne, hex]
        cases hl : Stmt.leak lctx n body st <;> simp [hl] at h
        subst h; simp [ih body st _ hl]
      · rename_i d st'
        have hne : exec lctx.ctx n body st ≠ .outOfFuel := by simp [hex]
        rw [exec_fuel_mono lctx.ctx n 1 body st hne, hex]
        cases d with
        | zero =>
          cases hl : Stmt.leak lctx n body st with
          | none => simp [hl] at h
          | some lb =>
            simp only [hl, Option.map_eq_some_iff] at h
            obtain ⟨rest, hrest, rfl⟩ := h
            have ih1 := ih body st lb hl
            have ih2 := ih (.loop body) st' rest hrest
            simp [Stmt.leak] at ih2 ⊢
            rw [ih1]
            simpa [Stmt.leak] using ih2
        | succ d' =>
          cases hl : Stmt.leak lctx n body st <;> simp [hl] at h
          subst h; simp [ih body st _ hl]
      · have hne : exec lctx.ctx n body st ≠ .outOfFuel := by simp [hex]
        rw [exec_fuel_mono lctx.ctx n 1 body st hne, hex]
        cases hl : Stmt.leak lctx n body st <;> simp [hl] at h
        subst h; simp [ih body st _ hl]
    | _ => exact h

/-- Running `Stmt.leak` with any more fuel gives the same trace, once it is defined. -/
public theorem Stmt.leak_fuel_mono {width : Nat} (lctx : LeakCtx width) (fuel extra : Nat)
    (s : Stmt) (st : State width) (tr : LeakTrace) (h : Stmt.leak lctx fuel s st = some tr) :
    Stmt.leak lctx (fuel + extra) s st = some tr := by
  induction extra with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact Stmt.leak_fuel_succ lctx (fuel + k) s st tr ih

/-- `Stmt.leak` on `seq first second` when `first` falls through to `st'`. -/
public theorem Stmt.leak_seq_normal {width : Nat} {lctx : LeakCtx width} {fuel₁ fuel₂ : Nat}
    {first second : Stmt} {st st' : State width} {lf ls : LeakTrace}
    (hex : exec lctx.ctx fuel₁ first st = .normal st')
    (hl₁ : Stmt.leak lctx fuel₁ first st = some lf)
    (hl₂ : Stmt.leak lctx fuel₂ second st' = some ls) :
    Stmt.leak lctx (max fuel₁ fuel₂ + 1) (.seq first second) st = some (lf ++ ls) := by
  have hne : exec lctx.ctx fuel₁ first st ≠ .outOfFuel := by simp [hex]
  have hex' := exec_fuel_mono lctx.ctx fuel₁ (max fuel₁ fuel₂ - fuel₁) first st hne
  have hl₁' := Stmt.leak_fuel_mono lctx fuel₁ (max fuel₁ fuel₂ - fuel₁) first st lf hl₁
  have hl₂' := Stmt.leak_fuel_mono lctx fuel₂ (max fuel₁ fuel₂ - fuel₂) second st' ls hl₂
  rw [Nat.add_sub_cancel' (Nat.le_max_left _ _)] at hex' hl₁'
  rw [Nat.add_sub_cancel' (Nat.le_max_right _ _)] at hl₂'
  rw [hex] at hex'
  simp [Stmt.leak, hex', hl₁', hl₂']

/-- `Stmt.leak` on `seq first second` when `first` branches or returns. -/
public theorem Stmt.leak_seq_stop {width : Nat} {lctx : LeakCtx width} {fuel : Nat}
    {first second : Stmt} {st : State width} {out : Outcome width} {lf : LeakTrace}
    (hex : exec lctx.ctx fuel first st = out)
    (hstop : (∃ d s', out = .branch d s') ∨ (∃ vs s', out = .ret vs s'))
    (hl : Stmt.leak lctx fuel first st = some lf) :
    Stmt.leak lctx (fuel + 1) (.seq first second) st = some lf := by
  rcases hstop with ⟨d, s', rfl⟩ | ⟨vs, s', rfl⟩ <;> simp [Stmt.leak, hex, hl]

/-- `Stmt.leak` on `ite cond t e` when `cond` evaluates to `0`. -/
public theorem Stmt.leak_ite_false {width : Nat} {lctx : LeakCtx width} {fuel : Nat}
    {cond : Operand} {t e : Stmt} {st : State width} {le : LeakTrace}
    (hzero : cond.eval st.frame = 0) (hle : Stmt.leak lctx fuel e st = some le) :
    Stmt.leak lctx (fuel + 1) (.ite cond t e) st = some (.branch false :: le) := by
  simp [Stmt.leak, hzero, hle]

/-- `Stmt.leak` on `ite cond t e` when `cond` evaluates to a nonzero word. -/
public theorem Stmt.leak_ite_true {width : Nat} {lctx : LeakCtx width} {fuel : Nat}
    {cond : Operand} {t e : Stmt} {st : State width} {lt : LeakTrace}
    (hnz : cond.eval st.frame ≠ 0) (hlt : Stmt.leak lctx fuel t st = some lt) :
    Stmt.leak lctx (fuel + 1) (.ite cond t e) st = some (.branch true :: lt) := by
  have hnz' : cond.eval st.frame ≠ 0#width := hnz
  simp [Stmt.leak, hnz', hlt]

/-- `Stmt.leak` on `loop body` when `body` continues with `.branch 0 st'`. -/
public theorem Stmt.leak_loop_step {width : Nat} {lctx : LeakCtx width} {fuel₁ fuel₂ : Nat}
    {body : Stmt} {st st' : State width} {lb rest : LeakTrace}
    (hex : exec lctx.ctx fuel₁ body st = .branch 0 st')
    (hl₁ : Stmt.leak lctx fuel₁ body st = some lb)
    (hl₂ : Stmt.leak lctx fuel₂ (.loop body) st' = some rest) :
    Stmt.leak lctx (max fuel₁ fuel₂ + 1) (.loop body) st = some (lb ++ rest) := by
  have hne : exec lctx.ctx fuel₁ body st ≠ .outOfFuel := by simp [hex]
  have hex' := exec_fuel_mono lctx.ctx fuel₁ (max fuel₁ fuel₂ - fuel₁) body st hne
  have hl₁' := Stmt.leak_fuel_mono lctx fuel₁ (max fuel₁ fuel₂ - fuel₁) body st lb hl₁
  have hl₂' := Stmt.leak_fuel_mono lctx fuel₂ (max fuel₁ fuel₂ - fuel₂) (.loop body) st' rest hl₂
  rw [Nat.add_sub_cancel' (Nat.le_max_left _ _)] at hex' hl₁'
  rw [Nat.add_sub_cancel' (Nat.le_max_right _ _)] at hl₂'
  rw [hex] at hex'
  simp [Stmt.leak, hex', hl₁', hl₂']

/-- `Stmt.leak` on `loop body` when `body` exits the loop. -/
public theorem Stmt.leak_loop_stop {width : Nat} {lctx : LeakCtx width} {fuel : Nat}
    {body : Stmt} {st : State width} {out : Outcome width} {lb : LeakTrace}
    (hex : exec lctx.ctx fuel body st = out)
    (hstop : (∃ s', out = .normal s') ∨ (∃ d s', out = .branch (d + 1) s') ∨ (∃ vs s', out = .ret vs s'))
    (hl : Stmt.leak lctx fuel body st = some lb) :
    Stmt.leak lctx (fuel + 1) (.loop body) st = some lb := by
  rcases hstop with ⟨s', rfl⟩ | ⟨d, s', rfl⟩ | ⟨vs, s', rfl⟩ <;> simp [Stmt.leak, hex, hl]

end Millipede.Flat
