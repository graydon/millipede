module

public import Millipede.Backend.BranchCheck
public import Millipede.Backend.Pipeline.ConstFold
public import Millipede.Backend.Pipeline.CopyProp
public import Millipede.Backend.Pipeline.DeadStore
public import Millipede.Backend.Pipeline.FrameMem
public import Millipede.Backend.Pipeline.IndexAddr
public import Millipede.Backend.Pipeline.Licm
public import Millipede.Backend.Pipeline.Opt
public import Millipede.Backend.Pipeline.Peephole
public import Millipede.Backend.Pipeline.Rotate
public import Millipede.Backend.Pipeline.Strength
public import Millipede.Backend.Pipeline.Unroll
public import Millipede.Backend.RegAlloc

/-!
# The backend's passes over Lin

`Backend.run` takes a Lin module over frame slots to one over the locations of a target, against
the target's `RegConv`. For each function it runs the branch pass and checks it with
`checkBranch`, runs the optimiser's `passes` with `Opt.optimise`, proposes an allocation with
`allocate` and checks it with `checkAlloc`, and checks that every location is one the selector
accepts. A refusal names the function. The backend takes the width of the target's words, which
the passes compute at.

`Backend.runFn_sound` says that what a function returns over slots, its result through the
backend returns over locations. It joins `BranchCheck.runs_iff`, `Opt.optimise_keeps` and
`AllocCheck.sound`.
-/

namespace Millipede.Backend

open Millipede.Lin
variable {R : Type} [DecidableEq R] [Repr R] [Inhabited R]

/-- The locations a function over locations names, its parameters included. -/
@[expose]
public def locsOf {L : Type} (fn : Fn L) : List L :=
  fn.params ++ fn.code.flatMap fun instr => usesOf instr ++ defsOf instr

/-- Check that every location of an allocated function is one the allocator may assign. -/
@[expose]
public def checkAssignable (conv : RegConv R) (fn : Fn (Loc R)) : Except String Unit :=
  match (locsOf fn).find? fun loc => !conv.assignable fn.stackSlots loc with
  | some loc => .error s!"{fn.name} uses the location {repr loc}, which may not be assigned"
  | none => .ok ()

omit [DecidableEq R] [Repr R] [Inhabited R] in
/-- The optimiser's passes over Lin, in the order they run, on words of `width` bits, for a
target whose register convention `conv` enables its target-specific passes: targets whose selector
takes indexed loads and stores run `fuseIndexPass`, and the others run strength reduction of loop
addresses; targets whose selector supports `rol32` run `Rotate.pass`. Each pass is proved or
validated, and `Opt.optimise_keeps` covers the list. -/
@[expose]
public def passes (conv : RegConv R) (width : Nat) : List (Opt.Pass width) :=
  [ConstFold.pass width, Unroll.pass width, ConstFold.pass width, FrameMem.pass width,
      { name := "copies", run := fun fn => propagateCopies fn.code,
        trust := .proved fun fn => propagateCopies_keeps fn },
      { name := "dead stores", run := fun fn => dropDeadStores fn.code,
        trust := .proved fun fn => dropDeadStoresFn_runs fn },
      ConstFold.pass width, Peephole.pass width, Licm.pass width] ++
    (if conv.indexed then [fuseIndexPass width] else [Strength.pass width]) ++
    if conv.hasRot then [Rotate.pass width] else []

/-- The backend's passes over one Lin function: branches, the optimiser at words of `width` bits,
allocation for `conv`, and checks. -/
@[expose]
public def runFn (conv : RegConv R) (width : Nat) (fn : Fn Nat) : Except String (Fn (Loc R)) := do
  let branched : Fn Nat := branchFn fn
  checkBranch fn branched
  let optimised : Fn Nat := Opt.optimise (passes conv width) branched
  let allocated ← checkAlloc conv.callClobbers optimised (allocate conv optimised)
  checkAssignable conv allocated
  return allocated

omit [DecidableEq R] [Repr R] [Inhabited R] in
/-- What each of the optimiser's passes did to a function after the branch pass, one line per
pass. -/
@[expose]
public def optReport (conv : RegConv R) (width : Nat) (fn : Fn Nat) : List String :=
  Opt.report (passes conv width) (branchFn fn)

/-- The backend's passes over Lin on a list of functions, naming the first one refused. -/
@[expose]
public def runFns (conv : RegConv R) (width : Nat) :
    List (Fn Nat) → Except String (List (Fn (Loc R)))
  | [] => .ok []
  | fn :: fns =>
    match runFn conv width fn with
    | .ok fn' => (runFns conv width fns).map (fn' :: ·)
    | .error msg => .error s!"{fn.name}: {msg}"

/-- The backend's passes over Lin on a module. -/
@[expose]
public def run (conv : RegConv R) (width : Nat) (mod : Module Nat) :
    Except String (Module (Loc R)) := do
  let fns ← runFns conv width mod.fns
  return { name := mod.name, fns, externs := mod.externs }

/-- When the backend accepts a list of functions, it gives at each index what `runFn` gives. -/
private theorem runFns_ok {conv : RegConv R} {width : Nat} {fns : List (Fn Nat)}
    {fns' : List (Fn (Loc R))} (ok : runFns conv width fns = .ok fns') :
    fns'.length = fns.length ∧
      ∀ (i : Nat) (fn : Fn Nat),
        fns[i]? = some fn → ∃ fn', fns'[i]? = some fn' ∧ runFn conv width fn = .ok fn' := by
  induction fns generalizing fns' with
  | nil =>
    cases ok
    simp
  | cons fn fns ih =>
    simp only [runFns] at ok
    split at ok <;> cases hrest : runFns conv width fns <;> simp [hrest, Except.map] at ok
    obtain ⟨len, at_⟩ := ih hrest
    subst ok
    refine ⟨by simp [len], fun i g hg => ?_⟩
    cases i <;> simp_all

/-- When the backend accepts a module, each function of the result is what `runFn` gives for the
function at the same index of the module, so `runFn_sound` applies to it. -/
public theorem run_ok {conv : RegConv R} {width : Nat} {mod : Module Nat} {mod' : Module (Loc R)}
    (ok : run conv width mod = .ok mod') :
    mod'.name = mod.name ∧
      mod'.externs = mod.externs ∧
      mod'.fns.length = mod.fns.length ∧
      ∀ (i : Nat) (fn : Fn Nat),
        mod.fns[i]? = some fn → ∃ fn', mod'.fns[i]? = some fn' ∧ runFn conv width fn = .ok fn' := by
  simp only [run, bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> simp only [Except.ok.injEq, reduceCtorEq] at ok
  subst ok
  exact ⟨rfl, rfl, runFns_ok ‹_›⟩

/-- A function the backend accepted for the registers `conv` describes, and the function it gave.
This is a mix: `fn` and `result` are data, and `ok` is the backend's success. -/
public structure BackendAccepted (conv : RegConv R) (width : Nat) where
  /-- the function over frame slots -/
  fn : Fn Nat
  /-- the function over the target's locations that the backend gave -/
  result : Fn (Loc R)
  /-- the backend accepted `fn` and gave `result` -/
  ok : runFn conv width fn = .ok result

/-- When the backend accepts a function, whatever it returns on a call under the setting `src`
over slots, the function it gives returns under the setting `dst` over registers, when the
settings agree but for junk words and the registers a call destroys. The branch pass keeps every
run, by `BranchCheck.runs_iff`, and the optimiser and the allocation every return, by
`Opt.optimise_keeps` at the width the backend took and `AllocCheck.sound`. -/
public theorem runFn_sound {conv : RegConv R} {width : Nat} (pos : 0 < width)
    (accepted : BackendAccepted conv width) (settings : AgreeingSettings conv.callClobbers width)
    (call : CallInputs width) :
    ∀ out : Returned width,
      accepted.fn.Runs settings.src call.args call.mem call.world out →
        accepted.result.Runs settings.dst call.args call.mem call.world out := by
  intro out runs
  obtain ⟨fn, fn', ok⟩ := accepted
  dsimp only at runs ⊢
  simp only [runFn, bind, Except.bind, pure, Except.pure] at ok
  -- the optimiser's result is opaque here, so that no unification runs the passes
  have keeps : Opt.Keeps width (branchFn fn) (Opt.optimise (passes conv width) (branchFn fn)) :=
    Opt.optimise_keeps (passes conv width) (branchFn fn)
  generalize Opt.optimise (passes conv width) (branchFn fn) = optimised at ok keeps
  split at ok <;> try split at ok <;> try split at ok
  all_goals simp only [Except.ok.injEq, reduceCtorEq] at ok
  subst ok
  exact
    AllocCheck.sound ⟨_, _, _, _, ‹_›⟩ settings call out
      (keeps settings.src call out
        ((BranchCheck.runs_iff pos ⟨_, _, ‹checkBranch _ _ = _›⟩ settings.src call out).mpr runs))

end Millipede.Backend
