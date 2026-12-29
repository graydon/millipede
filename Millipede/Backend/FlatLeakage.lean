module

public import Millipede.Compile.FlatSem
public import Millipede.Core.Noninterference

/-!
# Constant-time leakage traces for Flat

Records the microarchitectural observations of running a `Flat.Stmt`: branch conditions (`ite`),
memory access addresses (`load` and `store`), variable-latency binary operations (`udiv`, `urem`,
`sdiv`, `srem`), calls (including the public projection of extern events), and system calls.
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

/-- Context for computing the constant-time leakage trace of a Flat statement. This is data. -/
public structure LeakCtx (width : Nat) where
  ctx : Ctx width
  labels : Callee → Option FnLabels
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

/-! ## Fuel monotonicity and cost invariance -/

private theorem Stmt.leak_fuel_succ {width : Nat} (lctx : LeakCtx width) :
    ∀ (fuel : Nat) (s : Stmt) (st : State width) (tr : LeakTrace),
      Stmt.leak lctx fuel s st = some tr → Stmt.leak lctx (fuel + 1) s st = some tr
  | 0, _, _, _, h => by simp [Stmt.leak] at h
  | n + 1, s, st, tr, h => by
    cases s with
    | seq a b =>
      simp only [Stmt.leak] at h ⊢
      cases hex : exec lctx.ctx n a st <;> simp [hex] at h
      all_goals
        rw [exec_fuel_mono lctx.ctx n 1 a st (by simp [hex]), hex]
        cases hl : Stmt.leak lctx n a st <;> simp [hl] at h
        rw [Stmt.leak_fuel_succ lctx n a st _ hl]
      · obtain ⟨ls, hls, rfl⟩ := h; simp [Stmt.leak_fuel_succ lctx n b _ ls hls]
      · exact congrArg some h
      · exact congrArg some h
    | ite cond _ _ =>
      simp only [Stmt.leak] at h ⊢
      by_cases hc : Operand.eval st.frame cond = 0 <;>
        (simp only [hc, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
         obtain ⟨l, hl, rfl⟩ := h; exact ⟨l, Stmt.leak_fuel_succ lctx n _ st l hl, rfl⟩)
    | block body => exact Stmt.leak_fuel_succ lctx n body st tr h
    | loop body =>
      simp only [Stmt.leak] at h ⊢
      cases hex : exec lctx.ctx n body st <;> simp [hex] at h
      all_goals
        rw [exec_fuel_mono lctx.ctx n 1 body st (by simp [hex]), hex]
        cases hl : Stmt.leak lctx n body st <;> simp [hl] at h
        rw [Stmt.leak_fuel_succ lctx n body st _ hl]
      · exact congrArg some h
      · rename_i d st' _; cases d with
        | zero =>
          obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.1 h
          have ih := Stmt.leak_fuel_succ lctx n (.loop body) st' rest hrest
          simp only [Stmt.leak] at ih ⊢; rw [ih]; rfl
        | succ _ => simp at h; exact congrArg some h
      · exact congrArg some h
    | _ => exact h

/-- Running `Stmt.leak` with any more fuel gives the same trace, once it is defined. -/
public theorem Stmt.leak_fuel_mono {width : Nat} (lctx : LeakCtx width) (fuel extra : Nat)
    (s : Stmt) (st : State width) (tr : LeakTrace) (h : Stmt.leak lctx fuel s st = some tr) :
    Stmt.leak lctx (fuel + extra) s st = some tr := by
  induction extra with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc]; exact Stmt.leak_fuel_succ lctx (fuel + k) s st tr ih

public theorem Stmt.leak_fuel_le {width : Nat} {lctx : LeakCtx width} {f₁ f₂ : Nat}
    {s : Stmt} {st : State width} {tr : LeakTrace} (hle : f₁ ≤ f₂)
    (h : Stmt.leak lctx f₁ s st = some tr) : Stmt.leak lctx f₂ s st = some tr := by
  simpa [Nat.add_sub_of_le hle] using Stmt.leak_fuel_mono lctx f₁ (f₂ - f₁) s st tr h

public theorem exec_fuel_le {width : Nat} {ctx : Ctx width} {f₁ f₂ : Nat} {s : Stmt}
    {st : State width} {o : Outcome width} (hle : f₁ ≤ f₂) (h : exec ctx f₁ s st = o)
    (hne : o ≠ .outOfFuel) : exec ctx f₂ s st = o := by
  have hm := exec_fuel_mono ctx f₁ (f₂ - f₁) s st (h ▸ hne)
  rwa [Nat.add_sub_of_le hle, h] at hm

end Millipede.Flat
