module

public import Millipede.Compile.LinSem

/-!
# The optimiser's passes over Lin

An optimiser pass rewrites the code of one Lin function over frame slots, after the branch pass
and before register allocation, and sees nothing of other functions. A pass is trusted in one of
two ways, which `Trust` records: a theorem says that whatever the function returns, the rewritten
function returns too, or a checker compares the rewritten code with the old and a theorem says
that whatever the checker accepts keeps what the function returns.

`Pass.apply` runs a pass and keeps its code when its checker accepts, when it respects its tick
and growth settings, and when it stays within any length cap. Otherwise the function stays as it
was, so a bug in an unproved pass costs speed and never correctness. `optimise` runs a list of
passes in turn, and `optimise_keeps` says that the result returns what the function returns, from
`Pass.apply_keeps` for each pass. `optimise_header` says that only the code changes. `report`
lists what each pass did to a function.
-/

namespace Millipede.Backend.Opt

open Millipede.Lin

/-- The function `fn` with the code `code`. -/
public abbrev withCode (fn : Fn Nat) (code : List (Instr Nat)) : Fn Nat :=
  { fn with code }

/-- The function `fn'` returns, on words of `width` bits, whatever `fn` returns on the same call
and setting. -/
@[expose] public def Keeps (width : Nat) (fn fn' : Fn Nat) : Prop :=
  ∀ (setting : Setting Nat width) (call : CallInputs width) (out : Returned width),
    fn.Runs setting call.args call.mem call.world out →
      fn'.Runs setting call.args call.mem call.world out

/-- A function keeps what it returns. -/
public theorem Keeps.refl (width : Nat) (fn : Fn Nat) : Keeps width fn fn := fun _ _ _ runs => runs

/-- Keeping what a function returns composes. -/
public theorem Keeps.trans {width : Nat} {fn fn' fn'' : Fn Nat} (first : Keeps width fn fn')
    (second : Keeps width fn' fn'') : Keeps width fn fn'' := fun setting call out runs =>
  second setting call out (first setting call out runs)

/-- How a pass whose rewriting is `run` is trusted: by a theorem about `run`, or by a checker of
its output and a theorem about the checker. This is a mix: `check` is data, and the `sound`
fields are proofs. -/
public inductive Trust (width : Nat) (run : Fn Nat → List (Instr Nat)) where
  /-- the rewriting keeps what every function returns -/
  | proved (sound : ∀ fn, Keeps width fn (withCode fn (run fn)))
  /-- every code that `check` accepts for a function keeps what the function returns -/
  |
  validated (check : Fn Nat → List (Instr Nat) → Except String Unit)
    (sound : ∀ fn code, check fn code = .ok () → Keeps width fn (withCode fn code))

/-- An optimiser pass over one function, for words of `width` bits. This is a mix: `name`, `run`,
`grows`, `keepsTicks` and `maxGrowth` are data, and `trust` holds the pass's checker and proofs. -/
public structure Pass (width : Nat) where
  /-- the pass's name, for the report -/
  name : String
  /-- the code the pass makes of a function -/
  run : Fn Nat → List (Instr Nat)
  /-- how the pass is trusted -/
  trust : Trust width run
  /-- whether the pass may make code longer -/
  grows : Bool := false
  /-- whether the pass must keep the same sequence of syntactic nonzero ticks -/
  keepsTicks : Bool := true
  /-- an optional cap on how many instructions the pass may add -/
  maxGrowth : Option Nat := none

/-- The amounts of the nonzero ticks of a code, in order. A `tick 0` charges nothing. -/
@[expose] public def ticksOf (code : List (Instr Nat)) : List Nat :=
  code.filterMap fun
    | .tick n => if n = 0 then none else some n
    | _ => none

/-- Check that new code keeps the ticks of the old and, unless it may grow, is no longer. -/
@[expose] public def checkShape (grows : Bool) (code code' : List (Instr Nat)) : Except String Unit := do
  unless ticksOf code' = ticksOf code do
    throw "it changed the ticks"
  unless grows || code'.length ≤ code.length do
    throw "it made the code longer"

/-- Check that new code satisfies a pass's tick, growth and length-cap flags. -/
@[expose] public def checkPassShape (grows keepsTicks : Bool) (maxGrowth : Option Nat)
    (code code' : List (Instr Nat)) : Except String Unit := do
  if keepsTicks then
    checkShape grows code code'
  else
    unless grows || code'.length ≤ code.length do
      throw "it made the code longer"
  if let some cap := maxGrowth then
    unless code'.length ≤ code.length + cap do
      throw "it grew past its size cap"

/-- The checker of a pass, which accepts everything for a proved pass. -/
@[expose] public def Pass.check {width : Nat} (pass : Pass width) (fn : Fn Nat) (code : List (Instr Nat)) :
    Except String Unit :=
  match pass.trust with
  | .proved _ => .ok ()
  | .validated check _ => check fn code

/-- The code a pass makes of a function, or why it is refused. -/
@[expose] public def Pass.result {width : Nat} (pass : Pass width) (fn : Fn Nat) :
    Except String (List (Instr Nat)) := do
  let code : List (Instr Nat) := pass.run fn
  pass.check fn code
  checkPassShape pass.grows pass.keepsTicks pass.maxGrowth fn.code code
  return code

/-- A function after a pass, or as it was when the pass is refused. -/
@[expose] public def Pass.apply {width : Nat} (pass : Pass width) (fn : Fn Nat) : Fn Nat :=
  match pass.result fn with
  | .ok code => withCode fn code
  | .error _ => fn

/-- A function after each pass of a list in turn. -/
@[expose] public def optimise {width : Nat} : List (Pass width) → Fn Nat → Fn Nat
  | [], fn => fn
  | pass :: passes, fn => optimise passes (pass.apply fn)

/-- What a pass did to a function: the counts of its instructions before and after, leaving out
each `tick 0`, which selects to nothing, or why it was refused. -/
@[expose] public def Pass.reportLine {width : Nat} (pass : Pass width) (fn : Fn Nat) : String :=
  let count (code : List (Instr Nat)) : Nat :=
    (code.filter fun
        | .tick 0 => false
        | _ => true).length
  match pass.result fn with
  | .ok code => s!"{pass.name} {count fn.code} -> {count code}"
  | .error msg => s!"{pass.name} refused: {msg}"

/-- What each pass of a list did to a function, one line per pass. -/
@[expose] public def report {width : Nat} : List (Pass width) → Fn Nat → List String
  | [], _ => []
  | pass :: passes, fn => pass.reportLine fn :: report passes (pass.apply fn)

/-- **A pass keeps what a function returns**: its rewriting does when its trust says so, and a
refused pass leaves the function as it was. -/
private theorem Pass.apply_keeps {width : Nat} (pass : Pass width) (fn : Fn Nat) :
    Keeps width fn (pass.apply fn) := by
  -- the result is the pass's code only when the checker accepted it
  unfold Pass.apply
  cases h : pass.result fn with
  | error => exact Keeps.refl _ _
  | ok code =>
    simp only [Pass.result, bind, Except.bind, pure, Except.pure] at h
    cases hc : pass.check fn (pass.run fn) with
    | error =>
      rw [hc] at h; cases h
    | ok =>
      simp only [hc] at h
      split at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
      subst h
      cases ht : pass.trust with
      | proved sound => exact sound fn
      | validated _ sound =>
        simp only [Pass.check, ht] at hc; exact sound fn _ hc

/-- **The optimiser keeps what a function returns**, pass by pass. -/
public theorem optimise_keeps {width : Nat} (passes : List (Pass width)) (fn : Fn Nat) :
    Keeps width fn (optimise passes fn) := by
  induction passes generalizing fn with
  | nil => exact Keeps.refl _ _
  | cons pass passes ih => exact (pass.apply_keeps fn).trans (ih _)

/-- The optimiser changes only the code of a function. -/
public theorem optimise_header {width : Nat} (passes : List (Pass width)) (fn : Fn Nat) :
    optimise passes fn = withCode fn (optimise passes fn).code := by
  induction passes generalizing fn with
  | nil => rfl
  | cons pass passes ih =>
    simp only [optimise]
    rw [ih]
    unfold Pass.apply
    split <;> rfl

end Millipede.Backend.Opt
