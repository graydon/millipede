module

public import Millipede.Backend.BranchCheck
public import Millipede.Backend.RegAlloc
public import Millipede.Backend.X64Regs

/-!
# The backend's passes over Lin

`Backend.run` takes a Lin module over frame slots to a Lin module over the locations of x86-64,
which the selector translates to machine instructions. For each function it runs the branch pass
and checks it with `checkBranch`, then proposes an allocation with `allocate` and checks it with
`checkAlloc`, and last checks that every location is one the selector accepts. A refusal of any
check refuses the module with a message that names the function.

`Backend.runFn_sound` says that what a function returns under the semantics of Lin over slots,
its result through the backend returns under the semantics of Lin over locations, when the two
settings agree but for the junk words and the registers a call destroys. It joins
`BranchCheck.runs_iff` and `AllocCheck.sound`, so it rests on no open claim.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin
open Millipede.X64 (Reg)

/-- The locations a function over locations names, its parameters included. -/
def locsOf {L : Type} (fn : Fn L) : List L :=
  fn.params ++ fn.code.flatMap fun instr => usesOf instr ++ defsOf instr

/-- Check that every location of an allocated function is one the allocator may assign. -/
def checkAssignable {R : Type} [DecidableEq R] [Repr R] (conv : RegConv R) (fn : Fn (Loc R)) :
    Except String Unit :=
  match (locsOf fn).find? fun loc => !conv.assignable fn.stackSlots loc with
  | some loc => .error s!"{fn.name} uses the location {repr loc}, which may not be assigned"
  | none => .ok ()

/-- The backend's passes over Lin on one function: the branch pass, register allocation and
their checks. -/
def runFn (fn : Fn Nat) : Except String (Fn (Loc Reg)) := do
  let branched : Fn Nat := branchFn fn
  checkBranch fn branched
  let allocated ← checkAlloc x64Regs.callClobbers branched (allocate x64Regs branched)
  checkAssignable x64Regs allocated
  return allocated

/-- The backend's passes over Lin on a list of functions, refusing with the name of the first
function refused. -/
def runFns : List (Fn Nat) → Except String (List (Fn (Loc Reg)))
  | [] => .ok []
  | fn :: fns =>
    match runFn fn with
    | .ok fn' => (runFns fns).map (fn' :: ·)
    | .error msg => .error s!"{fn.name}: {msg}"

/-- The backend's passes over Lin on a module. -/
def run (mod : Module Nat) : Except String (Module (Loc Reg)) := do
  let fns ← runFns mod.fns
  return { name := mod.name, fns, externs := mod.externs }

/-- When the backend accepts a list of functions, it gives one function for each, at the same
index, which is what `runFn` gives for it. -/
theorem runFns_ok {fns : List (Fn Nat)} {fns' : List (Fn (Loc Reg))}
    (ok : runFns fns = .ok fns') :
    fns'.length = fns.length ∧
      ∀ (i : Nat) (fn : Fn Nat), fns[i]? = some fn → ∃ fn', fns'[i]? = some fn' ∧ runFn fn = .ok fn' := by
  induction fns generalizing fns' with
  | nil => simp only [runFns, Except.ok.injEq] at ok; subst ok; simp
  | cons fn fns ih =>
    simp only [runFns] at ok
    split at ok
    · rename_i fn' hfn
      cases hrest : runFns fns with
      | error _ => simp [hrest, Except.map] at ok
      | ok rest =>
        simp only [hrest, Except.map, Except.ok.injEq] at ok
        subst ok
        obtain ⟨len, at_⟩ := ih hrest
        refine ⟨by simp [len], fun i g hg => ?_⟩
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg; simp [hfn]
        | succ i => simpa using at_ i g (by simpa using hg)
    · simp at ok

/-- When the backend accepts a module, each function of the result is what `runFn` gives for the
function at the same index of the module, so `runFn_sound` applies to it. -/
theorem run_ok {mod : Module Nat} {mod' : Module (Loc Reg)} (ok : run mod = .ok mod') :
    mod'.name = mod.name ∧ mod'.externs = mod.externs ∧ mod'.fns.length = mod.fns.length ∧
      ∀ (i : Nat) (fn : Fn Nat), mod.fns[i]? = some fn → ∃ fn', mod'.fns[i]? = some fn' ∧ runFn fn = .ok fn' := by
  simp only [run, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · simp at ok
  · rename_i fns' hfns
    simp only [Except.ok.injEq] at ok
    subst ok
    exact ⟨rfl, rfl, runFns_ok hfns⟩

/-- A function the backend accepted and the function it gave. This is a mix: `fn` and `result`
are data, and `ok` is the backend's success. -/
structure BackendAccepted where
  /-- the function over frame slots -/
  fn : Fn Nat
  /-- the function over the locations of x86-64 that the backend gave -/
  result : Fn (Loc Reg)
  /-- the backend accepted `fn` and gave `result` -/
  ok : runFn fn = .ok result

/-- When the backend accepts a function, whatever the function returns on a call under the
setting `src` of Lin over slots, the function it gives returns on the same call under the setting
`dst` of Lin over the registers of x86-64, for every pair of settings that agree but for the junk
words and the caller-saved registers a call destroys. The branch pass keeps every run, by
`BranchCheck.runs_iff`, and the allocation keeps every return, by `AllocCheck.sound`. -/
theorem runFn_sound {width : Nat} (pos : 0 < width) (accepted : BackendAccepted)
    (settings : AgreeingSettings x64Regs.callClobbers width) (call : CallInputs width) :
    ∀ out : Returned width, accepted.fn.Runs settings.src call.args call.mem call.world out →
      accepted.result.Runs settings.dst call.args call.mem call.world out := by
  intro out runs
  obtain ⟨fn, fn', ok⟩ := accepted
  dsimp only at runs ⊢
  simp only [runFn, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · simp at ok
  · rename_i branchOk
    split at ok
    · simp at ok
    · rename_i allocated allocOk
      split at ok
      · simp at ok
      · simp only [Except.ok.injEq] at ok
        subst ok
        exact AllocCheck.sound ⟨_, _, _, _, allocOk⟩ settings call out
          ((BranchCheck.runs_iff pos ⟨_, _, branchOk⟩ settings.src call out).mpr runs)

end Millipede.Backend
