module

public import Millipede.Backend.BranchCheck
public import Millipede.Backend.Pipeline.ConstFold
public import Millipede.Backend.Pipeline.CopyProp
public import Millipede.Backend.Pipeline.DeadStore
public import Millipede.Backend.Pipeline.Opt
public import Millipede.Backend.RegAlloc

/-!
# The backend's passes over Lin

`Backend.run` takes a Lin module over frame slots to one over the locations of a target, against
the target's `RegConv`. For each function it runs the branch pass and checks it with
`checkBranch`, runs the optimiser's `passes` with `Opt.optimise`, proposes an allocation with
`allocate` and checks it with `checkAlloc`, and checks that every location is one the selector
accepts. A refusal names the function. The passes give the same code at every width of a word,
which `optimise_passes` states, so the backend is proved for every width.

`Backend.runFn_sound` says that what a function returns over slots, its result through the
backend returns over locations. It joins `BranchCheck.runs_iff`, `Opt.optimise_keeps` and
`AllocCheck.sound`.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin

variable {R : Type} [DecidableEq R] [Repr R] [Inhabited R]

/-- The locations a function over locations names, its parameters included. -/
def locsOf {L : Type} (fn : Fn L) : List L :=
  fn.params ++ fn.code.flatMap fun instr => usesOf instr ++ defsOf instr

/-- Check that every location of an allocated function is one the allocator may assign. -/
def checkAssignable (conv : RegConv R) (fn : Fn (Loc R)) :
    Except String Unit :=
  match (locsOf fn).find? fun loc => !conv.assignable fn.stackSlots loc with
  | some loc => .error s!"{fn.name} uses the location {repr loc}, which may not be assigned"
  | none => .ok ()

/-- The optimiser's passes over Lin, in the order they run, on words of `width` bits. Each is
proved or validated, and `Opt.optimise_keeps` covers the list. -/
def passes (width : Nat) : List (Opt.Pass width) :=
  [ConstFold.pass width,
   { name := "copies", run := fun fn => propagateCopies fn.code,
     trust := .proved fun fn => propagateCopies_keeps fn },
   { name := "dead stores", run := fun fn => dropDeadStores fn.code,
     trust := .proved fun fn => dropDeadStoresFn_runs fn }]

/-- The passes give the same code at every width, so the backend runs them at one. -/
theorem optimise_passes (width : Nat) (fn : Fn Nat) :
    Opt.optimise (passes width) fn = Opt.optimise (passes 64) fn := rfl

/-- The backend's passes over one Lin function: branches, the optimiser, allocation for `conv`, and
checks. -/
def runFn (conv : RegConv R) (fn : Fn Nat) : Except String (Fn (Loc R)) := do
  let branched : Fn Nat := branchFn fn
  checkBranch fn branched
  let optimised : Fn Nat := Opt.optimise (passes 64) branched
  let allocated ← checkAlloc conv.callClobbers optimised (allocate conv optimised)
  checkAssignable conv allocated
  return allocated

/-- What each of the optimiser's passes did to a function after the branch pass, one line per
pass. -/
def optReport (fn : Fn Nat) : List String := Opt.report (passes 64) (branchFn fn)

/-- The backend's passes over Lin on a list of functions, naming the first one refused. -/
def runFns (conv : RegConv R) : List (Fn Nat) → Except String (List (Fn (Loc R)))
  | [] => .ok []
  | fn :: fns =>
    match runFn conv fn with
    | .ok fn' => (runFns conv fns).map (fn' :: ·)
    | .error msg => .error s!"{fn.name}: {msg}"

/-- The backend's passes over Lin on a module. -/
def run (conv : RegConv R) (mod : Module Nat) : Except String (Module (Loc R)) := do
  let fns ← runFns conv mod.fns
  return { name := mod.name, fns, externs := mod.externs }

/-- When the backend accepts a list of functions, it gives at each index what `runFn` gives. -/
theorem runFns_ok {conv : RegConv R} {fns : List (Fn Nat)} {fns' : List (Fn (Loc R))}
    (ok : runFns conv fns = .ok fns') :
    fns'.length = fns.length ∧
      ∀ (i : Nat) (fn : Fn Nat), fns[i]? = some fn → ∃ fn', fns'[i]? = some fn' ∧
        runFn conv fn = .ok fn' := by
  induction fns generalizing fns' with
  | nil => cases ok; simp
  | cons fn fns ih =>
    simp only [runFns] at ok
    split at ok <;> cases hrest : runFns conv fns <;> simp [hrest, Except.map] at ok
    obtain ⟨len, at_⟩ := ih hrest
    subst ok
    refine ⟨by simp [len], fun i g hg => ?_⟩
    cases i <;> simp_all

/-- When the backend accepts a module, each function of the result is what `runFn` gives for the
function at the same index of the module, so `runFn_sound` applies to it. -/
theorem run_ok {conv : RegConv R} {mod : Module Nat} {mod' : Module (Loc R)}
    (ok : run conv mod = .ok mod') :
    mod'.name = mod.name ∧ mod'.externs = mod.externs ∧ mod'.fns.length = mod.fns.length ∧
      ∀ (i : Nat) (fn : Fn Nat), mod.fns[i]? = some fn → ∃ fn', mod'.fns[i]? = some fn' ∧
        runFn conv fn = .ok fn' := by
  simp only [run, bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> simp only [Except.ok.injEq, reduceCtorEq] at ok
  subst ok
  exact ⟨rfl, rfl, runFns_ok ‹_›⟩

/-- A function the backend accepted for the registers `conv` describes, and the function it gave.
This is a mix: `fn` and `result` are data, and `ok` is the backend's success. -/
structure BackendAccepted (conv : RegConv R) where
  /-- the function over frame slots -/
  fn : Fn Nat
  /-- the function over the target's locations that the backend gave -/
  result : Fn (Loc R)
  /-- the backend accepted `fn` and gave `result` -/
  ok : runFn conv fn = .ok result

/-- When the backend accepts a function, whatever it returns on a call under the setting `src`
over slots, the function it gives returns under the setting `dst` over registers, when the
settings agree but for junk words and the registers a call destroys. The branch pass keeps every
run, by `BranchCheck.runs_iff`, and the optimiser and the allocation every return, by
`Opt.optimise_keeps` at the width of the words and `AllocCheck.sound`. -/
theorem runFn_sound {conv : RegConv R} {width : Nat} (pos : 0 < width)
    (accepted : BackendAccepted conv)
    (settings : AgreeingSettings conv.callClobbers width) (call : CallInputs width) :
    ∀ out : Returned width, accepted.fn.Runs settings.src call.args call.mem call.world out →
      accepted.result.Runs settings.dst call.args call.mem call.world out := by
  intro out runs
  obtain ⟨fn, fn', ok⟩ := accepted
  dsimp only at runs ⊢
  simp only [runFn, bind, Except.bind, pure, Except.pure] at ok
  -- the optimiser's result is opaque here, so that no unification runs the passes
  have keeps : Opt.Keeps width (branchFn fn) (Opt.optimise (passes 64) (branchFn fn)) :=
    optimise_passes width _ ▸ Opt.optimise_keeps (passes width) (branchFn fn)
  generalize Opt.optimise (passes 64) (branchFn fn) = optimised at ok keeps
  split at ok <;> try split at ok <;> try split at ok
  all_goals simp only [Except.ok.injEq, reduceCtorEq] at ok
  subst ok
  exact AllocCheck.sound ⟨_, _, _, _, ‹_›⟩ settings call out (keeps settings.src call out
    ((BranchCheck.runs_iff pos ⟨_, _, ‹checkBranch _ _ = _›⟩ settings.src call out).mpr
      runs))

end Millipede.Backend
