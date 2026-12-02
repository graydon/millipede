module

public import Millipede.Link.OpenLin

@[expose] public section

/-!
# The open Flat semantics of a module

A module's Flat code calls an imported function by a call statement that names it. The open Flat
semantics runs such a call in one step by the import's meaning, as the open Lin semantics `osem`
does: the step writes the meaning's result words to the caller's destination slots, takes the
memory and the world from the meaning's outcome, and advances the clock by the import's cost. The
import map is keyed by the callee (`Flat.Callee`: name, frame size, memory need, lowered body and
return operands), because a Flat call carries its callee but not the number of the Lin function it
becomes, and hoisting gives one name several functions `f#h`. Every other state steps by Flat's
`exec1`, so the open step copies no rule of the closed one, and with no imports it is the closed
step. The open step is the lowering's hooked step `Flat.stepH` for the hooks that run each import by
its meaning (`Imp.hooks`), so an open run setting (`openRun`) carries the lowering's simulation
over to the open step.

Theorem map:
- `impCall_none`: with no imports, no state is at a call of an import.
- `onext_closed` and `onextN_closed`: with no imports, the open step and its iterate are Flat's
  `next` and `nextN`, from `impCall_none`.
- `onext_exec1` and `onext_imp`: a running state that is not at a call of an import steps by
  `exec1`, and one that is steps by the import's meaning (`Imp.flatExec`).
- `onext_eq_stepH` and `onextN_eq_stepHN`: the open step is the hooked step for `Imp.hooks`, since
  `Flat.hookAt` finds the hook of an import exactly where `impCall` finds the import.
- `ReachL.onextN`: a reach in the open run setting `openRun` is an open Flat run, equal to its end
  up to the clock, whose accesses lie in the span and whose import calls meet their preconditions.
-/

namespace Millipede.Comp.X64

open Flat (Operand Frame Heap Stmt)

/-- The import called by the statement that state `s` runs next, with the call's argument
operands and destination slot, when that statement is a call of a function that `imps` names as
an import. -/
def impCall (imps : Flat.Callee → Option Imp) (s : Flat.State) : Option (Imp × List Operand × Nat) :=
  match s.cur with
  | .call name fr mem body ret args d => (imps ⟨name, fr, mem, body, ret⟩).map fun im => (im, args, d)
  | _ => none

/-- The call of import `im` with argument operands `args` and destination `d` from Flat state `s`,
in one step, with the region base `D`. It finishes the call statement, writes the outcome's result
words from slot `d`, takes the outcome's memory and world, and adds the import's cost to the
clock, as `Imp.exec` does in Lin. -/
def Imp.flatExec (im : Imp) (D : UInt64) (oracle : Oracle) (args : List Operand) (d : Nat)
    (s : Flat.State) : Flat.State :=
  let vs := args.map (Operand.eval s.frame)
  let o := im.mean oracle D vs s.mem s.world
  { s with cur := .skip, frame := s.frame.writes d o.rets, mem := o.bytes, world := o.world,
           clock := s.clock + im.cost oracle D vs s.mem s.world }

/-- One transition of the open Flat semantics with the imports `imps` by name: a halted state
stutters, a call of an import runs its meaning, and every other state steps as in Flat. -/
def onext (costModel : CostModel) (D : UInt64) (imps : Flat.Callee → Option Imp) (oracle : Oracle)
    (s : Flat.State) : Flat.State :=
  if s.world.halted then s
  else
    match impCall imps s with
    | some (im, args, d) => im.flatExec D oracle args d s
    | none => Flat.exec1 costModel D oracle s

/-- `n` transitions of the open Flat semantics. -/
def onextN (costModel : CostModel) (D : UInt64) (imps : Flat.Callee → Option Imp) (oracle : Oracle) :
    Nat → Flat.State → Flat.State
  | 0, s => s
  | n + 1, s => onextN costModel D imps oracle n (onext costModel D imps oracle s)

/-- With no imports, no state is at a call of an import. -/
theorem impCall_none (s : Flat.State) : impCall (fun _ => none) s = none := by
  unfold impCall; split <;> rfl

/-- With no imports, the open Flat step is Flat's step. -/
theorem onext_closed (costModel : CostModel) (D : UInt64) (oracle : Oracle) (s : Flat.State) :
    onext costModel D (fun _ => none) oracle s = Flat.next costModel D oracle s := by
  simp only [onext, impCall_none, Flat.next]

/-- With no imports, `n` open Flat steps are `n` Flat steps. -/
theorem onextN_closed (costModel : CostModel) (D : UInt64) (oracle : Oracle) :
    ∀ (n : Nat) (s : Flat.State),
      onextN costModel D (fun _ => none) oracle n s = Flat.nextN costModel D oracle n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [onextN, Flat.nextN, onext_closed, onextN_closed costModel D oracle n]

/-- A running state that is not at a call of an import steps as in Flat. -/
theorem onext_exec1 {costModel : CostModel} {D : UInt64} {imps : Flat.Callee → Option Imp}
    {oracle : Oracle} {s : Flat.State} (hw : s.world.halted = false) (hc : impCall imps s = none) :
    onext costModel D imps oracle s = Flat.exec1 costModel D oracle s := by
  simp only [onext, hw, hc, Bool.false_eq_true, ite_false]

/-- A running state at a call of import `im` steps by the import's meaning. -/
theorem onext_imp {costModel : CostModel} {D : UInt64} {imps : Flat.Callee → Option Imp}
    {oracle : Oracle} {s : Flat.State} {im : Imp} {args : List Operand} {d : Nat}
    (hw : s.world.halted = false) (hc : impCall imps s = some (im, args, d)) :
    onext costModel D imps oracle s = im.flatExec D oracle args d s := by
  simp only [onext, hw, hc, Bool.false_eq_true, ite_false]

/-- Import `im` as a hook of the lowering's run, with the region base `D` and the oracle `oracle`:
its outcome, cost and precondition are the import's. This is data. -/
def Imp.hook (D : UInt64) (oracle : Oracle) (im : Imp) : Flat.CallHook where
  out vs h w := let o := im.mean oracle D vs h w; ⟨o.rets, o.bytes, o.world⟩
  cost := im.cost oracle D
  pre := im.pre oracle D

/-- The hooks that run each import of `imps` by its meaning. -/
def Imp.hooks (D : UInt64) (oracle : Oracle) (imps : Flat.Callee → Option Imp) :
    Flat.Callee → Option Flat.CallHook :=
  fun c => (imps c).map (Imp.hook D oracle)

/-- The hooks find a call exactly where `impCall` finds an import, with the import's hook. -/
theorem hookAt_hooks (D : UInt64) (oracle : Oracle) (imps : Flat.Callee → Option Imp) (s : Flat.State) :
    Flat.hookAt (Imp.hooks D oracle imps) s =
      (impCall imps s).map fun x => (x.1.hook D oracle, x.2.1, x.2.2) := by
  unfold Flat.hookAt impCall Imp.hooks
  obtain ⟨cur, _, _, _, _, _⟩ := s
  cases cur <;> first | rfl | (simp only [Option.map_map]; rfl)

/-- The open Flat step is the lowering's hooked step for the hooks of the imports. -/
theorem onext_eq_stepH (costModel : CostModel) (D : UInt64) (imps : Flat.Callee → Option Imp)
    (oracle : Oracle) (s : Flat.State) :
    onext costModel D imps oracle s = Flat.stepH costModel D oracle (Imp.hooks D oracle imps) s := by
  unfold onext Flat.stepH
  rw [hookAt_hooks]
  cases impCall imps s with
  | none => rfl
  | some x => obtain ⟨im, args, d⟩ := x; rfl

theorem onextN_eq_stepHN (costModel : CostModel) (D : UInt64) (imps : Flat.Callee → Option Imp)
    (oracle : Oracle) : ∀ (n : Nat) (s : Flat.State),
    onextN costModel D imps oracle n s = Flat.stepHN costModel D oracle (Imp.hooks D oracle imps) n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [onextN, Flat.stepHN, onext_eq_stepH, onextN_eq_stepHN costModel D imps oracle n]

/-- The open run setting of a module with the imports `imps`: the lowering's run with each import
call run in one step by the import's meaning. This is data. -/
def openRun (costModel : CostModel) (oracle : Oracle) (span : Flat.Span)
    (imps : Flat.Callee → Option Imp) : Flat.RunSetting where
  costModel := costModel
  oracle := oracle
  span := span
  hooks := some (Imp.hooks span.base oracle imps)

/-- A reach in the open run setting is an open Flat run whose end equals the reached state up to
the clock, with a clock at most the reached state's, whose states before the end access memory in the span, and whose running import calls
before the end meet their imports' preconditions. -/
theorem ReachL.onextN {costModel : CostModel} {oracle : Oracle} {span : Flat.Span}
    {imps : Flat.Callee → Option Imp} {s s' : Flat.State}
    (h : Flat.ReachL (openRun costModel oracle span imps) s s') :
    ∃ n, Flat.eraseClock (onextN costModel span.base imps oracle n s) = Flat.eraseClock s' ∧
      (onextN costModel span.base imps oracle n s).clock ≤ s'.clock ∧
      ∀ m, m < n → Flat.AccIn span (onextN costModel span.base imps oracle m s) ∧
        ((onextN costModel span.base imps oracle m s).world.halted = false →
          ∀ (im : Imp) (args : List Operand) (d : Nat),
            impCall imps (onextN costModel span.base imps oracle m s) = some (im, args, d) →
            im.pre oracle span.base (args.map (Operand.eval (onextN costModel span.base imps oracle m s).frame))
              (onextN costModel span.base imps oracle m s).mem (onextN costModel span.base imps oracle m s).world) := by
  obtain ⟨n, e, c, hm⟩ := h
  refine ⟨n, by rw [onextN_eq_stepHN]; exact e, by rw [onextN_eq_stepHN]; exact c, fun m hlt => ?_⟩
  rw [onextN_eq_stepHN]
  refine ⟨(hm m hlt).1, fun hw im args d hc => ?_⟩
  have hc' := hookAt_hooks span.base oracle imps (Flat.stepHN costModel span.base oracle (Imp.hooks span.base oracle imps) m s)
  rw [hc] at hc'
  exact (hm m hlt).2 hw _ _ _ hc'

end Millipede.Comp.X64
