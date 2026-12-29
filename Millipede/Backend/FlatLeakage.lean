module

public import Millipede.Compile.FlatSem
public import Millipede.Core.Noninterference

/-!
# Constant-time leakage traces for Flat

Defines the microarchitectural leakage trace of running a `Flat.Stmt` or `Flat.Fn`, used by
`Millipede.Compile.LowerCt` to prove that lowering preserves constant-time noninterference.

The trace records branch conditions (`ite`), memory access addresses (`load` and `store`),
variable-latency binary operations (`udiv`, `urem`, `sdiv`, `srem`), calls (including the public
projection of extern events), and system calls. `Stmt.leak_fuel_mono` and `Stmt.leak_fuel_le`
establish fuel monotonicity for `Stmt.leak`, and `exec_fuel_le` packages fuel monotonicity for
`Flat.exec`.
-/

namespace Millipede.Flat

open Millipede (ExternAnswer ExternCall World)
open Millipede.Core (Callee FnLabels)
open Millipede.Core.Noninterference (publicEvent)

/-- A single observation in the constant-time leakage trace of a Flat execution. -/
public inductive LeakEvent where
  | branch (cond : Bool)
  | load (addr : Nat) (width : Width)
  | store (addr : Nat) (width : Width)
  | varOp (op : BinOp) (lhs rhs : Nat)
  | call (sym : String)
  | syscall
  | extern (ev : ExternCall × Option ExternAnswer)
  deriving Repr, @[expose] DecidableEq

/-- A constant-time leakage trace: the sequence of observations emitted during execution. -/
public abbrev LeakTrace := List LeakEvent

/-- Context for computing the constant-time leakage trace of a Flat statement. This is data,
fixed for one execution. -/
public structure LeakCtx (width : Nat) where
  /-- Flat execution context providing callee environments, oracle, and syscalls -/
  ctx : Ctx width
  /-- security labels for callees, used to project extern events to their public view -/
  labels : Callee → Option FnLabels
  /-- leakage trace oracle for Millipede function calls -/
  fnLeak : String → World → List (Word width) → Memory → Option LeakTrace

/-- Whether a Flat binary operation has variable latency (`udiv`, `urem`, `sdiv`, `srem`). -/
@[expose] public def BinOp.isVarLatency : BinOp → Bool
  | .udiv | .urem | .sdiv | .srem => true
  | _ => false

/-- The leakage trace of one Flat statement without substatements, or `none` when stuck. -/
@[expose] public def Stmt.leakSimple {width : Nat} (lctx : LeakCtx width) (st : State width) :
    Stmt → Option LeakTrace
  | .skip | .mov _ _ | .frameAddr _ _ | .ret _ | .br _ | .tick _ => some []
  | .bin _ op lhs rhs =>
    if op.isVarLatency then some [.varOp op (lhs.eval st.frame).toNat (rhs.eval st.frame).toNat]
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
        else (lctx.fnLeak sym st.world argVals st.mem).map fun tr => .call sym :: tr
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
with `fuel` and data block at `dataAddr`. -/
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

/-- One extra unit of fuel leaves a defined `Stmt.leak` trace unchanged. Proved by structural
induction on fuel and case analysis on the statement. -/
private theorem Stmt.leak_fuel_succ {width : Nat} (lctx : LeakCtx width) :
    ∀ (fuel : Nat) (stmt : Stmt) (st : State width) (tr : LeakTrace),
      Stmt.leak lctx fuel stmt st = some tr → Stmt.leak lctx (fuel + 1) stmt st = some tr
  | 0, _, _, _, h => by simp [Stmt.leak] at h
  | n + 1, stmt, st, tr, h => by
    cases stmt with
    | seq first second =>
      simp only [Stmt.leak] at h ⊢
      cases hex : exec lctx.ctx n first st <;> simp [hex] at h
      all_goals
        rw [exec_fuel_mono lctx.ctx n 1 first st (by simp [hex]), hex]
        cases hl : Stmt.leak lctx n first st <;> simp [hl] at h
        rw [Stmt.leak_fuel_succ lctx n first st _ hl]
      · obtain ⟨ls, hls, rfl⟩ := h
        simp [Stmt.leak_fuel_succ lctx n second _ ls hls]
      · exact congrArg some h
      · exact congrArg some h
    | ite cond _ _ =>
      simp only [Stmt.leak] at h ⊢
      by_cases hc : Operand.eval st.frame cond = 0 <;>
        (simp only [hc, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
         obtain ⟨l, hl, rfl⟩ := h
         exact ⟨l, Stmt.leak_fuel_succ lctx n _ st l hl, rfl⟩)
    | block body => exact Stmt.leak_fuel_succ lctx n body st tr h
    | loop body =>
      simp only [Stmt.leak] at h ⊢
      cases hex : exec lctx.ctx n body st <;> simp [hex] at h
      all_goals
        rw [exec_fuel_mono lctx.ctx n 1 body st (by simp [hex]), hex]
        cases hl : Stmt.leak lctx n body st <;> simp [hl] at h
        rw [Stmt.leak_fuel_succ lctx n body st _ hl]
      · exact congrArg some h
      · rename_i depth st' _
        cases depth with
        | zero =>
          obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.1 h
          have ih := Stmt.leak_fuel_succ lctx n (.loop body) st' rest hrest
          simp only [Stmt.leak] at ih ⊢
          rw [ih]
          rfl
        | succ _ =>
          simp at h
          exact congrArg some h
      · exact congrArg some h
    | _ => exact h

/-- Running `Stmt.leak` with any additional fuel gives the same trace once it is defined. Proved
by induction on the extra fuel via `Stmt.leak_fuel_succ`. -/
public theorem Stmt.leak_fuel_mono {width : Nat} (lctx : LeakCtx width) :
    ∀ (fuel extra : Nat) (stmt : Stmt) (st : State width) (tr : LeakTrace),
      Stmt.leak lctx fuel stmt st = some tr →
      Stmt.leak lctx (fuel + extra) stmt st = some tr := by
  intro fuel extra stmt st tr h
  induction extra with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact Stmt.leak_fuel_succ lctx (fuel + k) stmt st tr ih

/-- Running `Stmt.leak` with any fuel `f₂ ≥ f₁` gives the same trace once defined at `f₁`.
Follows directly from `Stmt.leak_fuel_mono`. -/
public theorem Stmt.leak_fuel_le {width : Nat} {lctx : LeakCtx width} {stmt : Stmt}
    {st : State width} {tr : LeakTrace} :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      Stmt.leak lctx f₁ stmt st = some tr → Stmt.leak lctx f₂ stmt st = some tr := by
  intro f₁ f₂ hle h
  simpa [Nat.add_sub_of_le hle] using Stmt.leak_fuel_mono lctx f₁ (f₂ - f₁) stmt st tr h

/-- Running `Flat.exec` with any fuel `f₂ ≥ f₁` gives the same non-`outOfFuel` outcome as `f₁`.
Follows from `exec_fuel_mono`. -/
public theorem exec_fuel_le {width : Nat} {ctx : Ctx width} {stmt : Stmt}
    {st : State width} {out : Outcome width} :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → exec ctx f₁ stmt st = out → out ≠ .outOfFuel →
      exec ctx f₂ stmt st = out := by
  intro f₁ f₂ hle h hne
  have hne' : exec ctx f₁ stmt st ≠ .outOfFuel := by
    rw [h]
    exact hne
  have hm := exec_fuel_mono ctx f₁ (f₂ - f₁) stmt st hne'
  rwa [Nat.add_sub_of_le hle, h] at hm

end Millipede.Flat
