module

public import Millipede.Link.Program

/-!
# The headline theorem

The headline theorem says that the executable Millipede builds for a program behaves as the
program does. The program is compiled one module at a time, as `Separate` says, and its units
are linked by `linkUnits`. The theorem is stated about the bytes that `linkUnits` gives, run on
the target's machine model
from the state the target's loader model gives for them, for every oracle and every way the
loader may start the program. When the source reactor never gets stuck, which the proofs of the
program's obligations establish, the machine's run has four properties.

- It never gets stuck, so it never faults, never meets bytes it cannot decode and never makes a
  system call the model does not support.
- Its finite trace prefixes are exactly the source reactor's.
- Its stack pointer stays within the stack bound the build computes, below where it starts.
- Its first `n` calls of `init` and `step` take at most `n` times the build's step bound in
  instructions.

`Headline.Holds` is these four properties of one run and `Headline.Statement` the claim that
they hold for every program a target compiles and links. `Millipede.Link.Compose` proves the claim from the
theorems of the passes.
-/

namespace Millipede.Link

open Sim

/-- The four properties of the headline theorem for one run, of the machine semantics `machine`
from `start` against the source reactor `source` from `sourceStart`. This is proof-only
evidence. -/
public structure Headline.Holds (source machine : Semantics) (sourceStart : source.State)
    (start : machine.State) (stackPointer : machine.State → Nat) (stackTop : Nat)
    (stackBound stepBound : Option Nat) : Prop where
  /-- the machine never gets stuck -/
  safe : machine.Safe start
  /-- the machine's trace prefixes are the source's -/
  traces :
    ∀ trace : List Event, source.PrefixTraces sourceStart trace ↔ machine.PrefixTraces start trace
  /-- the stack pointer stays within the stack bound below the top of the stack -/
  stack :
    ∀ bound : Nat,
      stackBound = some bound →
        ∀ (steps : Nat) (trace : List Event) (state : machine.State),
          machine.StarN steps start trace state →
            stackTop - bound ≤ stackPointer state ∧ stackPointer state ≤ stackTop
  /-- each call of `init` or `step` costs at most the step bound in instructions: a source run
  of `n` reactor steps is matched by a machine run of at most `n * bound` instructions with the
  same trace -/
  steps :
    ∀ bound : Nat,
      stepBound = some bound →
        ∀ (trace : List Event) (last : source.State) (total : Nat),
          ForwardSim.CostRun source (fun _ => bound) sourceStart trace last total →
            ∃ (instructions : Nat) (state : machine.State),
              machine.StarN instructions start trace state ∧ instructions ≤ total

/-- The source reactor of a program under one oracle: the reactor of `entry` over the meanings
`meaning` gives under that oracle. -/
public abbrev sourceReactor (target : Target) (meaning : Oracle → Core.Env) (entry : ProgramEntry)
    (oracle : Oracle) : Semantics :=
  Reactor.semantics target.toolchain.exits (meaning oracle) entry

/-! ## The source side, one function at a time -/

/-- The spec a function gives its callers: its signature and the contract its symbol has. -/
@[expose]
public def fnSpec (contracts : String → Core.Contract) (f : Core.Fn) : Core.Spec :=
  { sig := f.sig, contract := contracts f.name }

/-- The specs `before` extended by each function of a list, a later function replacing an
earlier one of the same symbol, as `extendEnv` extends meanings. -/
@[expose]
public def extendSpecs (contracts : String → Core.Contract) (before : Core.Specs)
    (fns : List Core.Fn) : Core.Specs :=
  fns.foldl (fun before fn sym => if sym = fn.name then some (fnSpec contracts fn) else before sym)
    before

/-- The specs of a module's imports: the signature the module imports each symbol at, and the
contract the symbol has. -/
@[expose]
public def importSpecs (contracts : String → Core.Contract) (imports : List (String × Core.Sig)) :
    Core.Specs := fun sym => (imports.lookup sym).map fun sig => { sig, contract := contracts sym }

/-- The specs, out of `specs`, of the functions a function's body calls, and of no other. -/
@[expose]
public def calleeSpecs (f : Core.Fn) (specs : Core.Specs) : Core.Specs := fun sym =>
  if sym ∈ f.body.callees then specs sym else none

/-- Each function of a module realises its spec against the specs of the functions its body
calls, which it finds among the specs `callees` of the module's imports, extended by the
functions before it in the module, each called exactly as an import is. This is what the proofs
of a module's functions give, as `mp def` states them, by `Core.Fn.realizes_of` from
`Core.Fn.Safe`, `Core.Fn.Satisfies` and `Core.Fn.Typed`. -/
@[expose]
public def FnsRealize (width : Core.Width) (contracts : String → Core.Contract) :
    Core.Specs → List Core.Fn → Prop
  | _, [] => True
  | callees, f :: fns =>
    f.Realizes width (calleeSpecs f callees) (fnSpec contracts f) ∧
      FnsRealize width contracts (extendSpecs contracts callees [f]) fns

/-- The source side of a program, built by the same fold over modules as `Separate`: `meaning`
gives the meanings of the functions of the modules so far, and `specs` their specs. Each module's
imports, at the signatures `Driver.checkImports` checks against their declarations, resolve to
functions of earlier modules, and each function of the module realises its spec against the specs
of the functions it calls, among its module's imports and the functions before it, and of nothing
else. This is proof-only evidence. -/
public inductive Sources (width : Core.Width) (contracts : String → Core.Contract) :
    (Oracle → Core.Env) → Core.Specs → Prop where
  /-- the program with no modules -/
  | empty : Sources width contracts (fun _ _ _ _ => none) (fun _ => none)
  /-- one more module, whose functions realise their specs against its imports' -/
  |
  add {meaning : Oracle → Core.Env} {specs : Core.Specs} (module : Core.Module) :
    Sources width contracts meaning specs →
      (∀ sym spec, importSpecs contracts module.imports sym = some spec → specs sym = some spec) →
      FnsRealize width contracts (importSpecs contracts module.imports) module.fns →
      Sources width contracts (fun oracle => moduleEnv width oracle (meaning oracle) module)
        (extendSpecs contracts specs module.fns)

/-- An environment that meets some specs meets fewer. -/
theorem meets_mono {env : Core.Env} {width : Core.Width} {fewer more : Core.Specs}
    (sub : ∀ sym spec, fewer sym = some spec → more sym = some spec)
    (meets : env.Meets width more) : env.Meets width fewer := fun sym spec found =>
  meets sym spec (sub sym spec found)

/-- Extending an environment by functions that realise their specs against `callees`, which
`before` contains, meets `before` extended by the functions' specs. The proof follows the list:
each function's spec holds of its meaning because the environment before it meets `callees`
extended by the functions before it. -/
theorem extendEnv_meets {width : Core.Width} {oracle : Oracle}
    {contracts : String → Core.Contract} :
    ∀ (fns : List Core.Fn) {callees before : Core.Specs} {env : Core.Env},
      (∀ sym spec, callees sym = some spec → before sym = some spec) →
        env.Meets width before →
        FnsRealize width contracts callees fns →
        (extendEnv width oracle env fns).Meets width (extendSpecs contracts before fns)
  | [], _, _, _, _, meets, _ => meets
  | f :: fns, callees, before, env, sub, meets, ⟨realizes, rest⟩ => by
    refine extendEnv_meets fns ?_ ?_ rest
    · intro sym spec found
      by_cases same : sym = f.name <;> simp_all [extendSpecs]
    · intro sym spec found
      by_cases same : sym = f.name
      · simp only [same, ite_true, Option.some.injEq] at found
        subst found
        have own : ∀ sym spec, calleeSpecs f callees sym = some spec → callees sym = some spec :=
          fun sym spec found => by
          unfold calleeSpecs at found
          split at found <;> simp_all
        simpa [same] using realizes env oracle (meets_mono own (meets_mono sub meets))
      · simp only [same, ite_false] at found
        simpa [same] using meets sym spec found

/-- The meanings of a program's source meet the specs the fold over its modules gives, for every
oracle. -/
public theorem Sources.meets {width : Core.Width} {contracts : String → Core.Contract}
    {meaning : Oracle → Core.Env} {specs : Core.Specs}
    (sources : Sources width contracts meaning specs) (oracle : Oracle) :
    (meaning oracle).Meets width specs := by
  induction sources with
  | empty =>
    intro _ _ found
    cases found
  | add module _ resolve realize ih => exact extendEnv_meets module.fns resolve ih realize

/-! ## The reactor's contracts -/

/-- Whether a call that started in `world` and gave back `r` lets the reactor go on: none of its
events ends the process. -/
@[expose]
public def Reactor.Continues (exits : ExternCall → Bool) (world : World) (r : Core.CallResult) :
    Prop :=
  (Reactor.cutAtExit exits (r.world.drop world.length)).2 = false

/-- The events up to the first that ends the process are a prefix of the events. -/
public theorem Reactor.cutAtExit_prefix (exits : ExternCall → Bool) :
    ∀ events, (Reactor.cutAtExit exits events).1 <+: events
  | [] => List.prefix_refl _
  | e :: rest => by
    simp only [Reactor.cutAtExit]
    split
    · exact ⟨rest, rfl⟩
    · exact (List.prefix_cons_inj e).mpr (Reactor.cutAtExit_prefix exits rest)

/-- The contracts of a program's functions, by symbol, the specs its fold over modules gives, and
an invariant of the root. This is data, with proof-only contracts and invariant. -/
public structure ProgramSpecs where
  /-- the contract of each symbol, as its declaration states it -/
  contracts : String → Core.Contract
  /-- the specs of the program's functions -/
  specs : Core.Specs
  /-- the invariant of the root that `init` establishes and `step` preserves -/
  invariant : Core.Val → Prop

/-- What the proofs of a program's obligations give about its source, one function at a time, as
`mp def` and `mp program` state them: each function of each module realises its spec against the
specs of the functions its body calls (`calleeSpecs`), `init` and `step` have the reactor's signature, `init`'s precondition holds
of the root's starting value and its postcondition establishes the invariant, and `step`'s
precondition holds under the invariant and its postcondition preserves it, whenever the reactor
goes on. This is proof-only evidence. -/
public structure SourceObligations (toolchain : Toolchain) (meaning : Oracle → Core.Env)
    (entry : ProgramEntry) (program : ProgramSpecs) : Prop where
  /-- the functions of every module realise their specs -/
  functions : Sources toolchain.width program.contracts meaning program.specs
  /-- `init` has the reactor's signature -/
  initSpec :
    program.specs entry.init =
      some { sig := entry.reactorSig, contract := program.contracts entry.init }
  /-- `step` has the reactor's signature -/
  stepSpec :
    program.specs entry.step =
      some { sig := entry.reactorSig, contract := program.contracts entry.step }
  /-- the root's starting value is a value of its type and meets `init`'s precondition -/
  initRequires :
    ∀ root,
      entry.rootStart toolchain.width = some root →
        entry.root.admits toolchain.width root = true ∧
          (program.contracts entry.init).requires toolchain.width [root]
  /-- `init` establishes the invariant -/
  initEstablishes :
    ∀ root root' world r,
      entry.rootStart toolchain.width = some root →
        (program.contracts entry.init).ensures toolchain.width [root] world r →
        r.finals = [root'] → Reactor.Continues toolchain.exits world r → program.invariant root'
  /-- the invariant meets `step`'s precondition -/
  stepRequires :
    ∀ root, program.invariant root → (program.contracts entry.step).requires toolchain.width [root]
  /-- `step` preserves the invariant -/
  stepPreserves :
    ∀ root root' world r,
      program.invariant root →
        (program.contracts entry.step).ensures toolchain.width [root] world r →
        r.finals = [root'] → Reactor.Continues toolchain.exits world r → program.invariant root'

/-- The outcome of one reactor call of a function whose spec has the reactor's signature. The
call returns unit with a single admitted final root and satisfies the postcondition. This is
proof-only evidence. -/
public structure ReactorCallOutcome (width : Core.Width) (entry : ProgramEntry)
    (contract : Core.Contract) (meaning : Core.FnMeaning) (root : Core.Val) (world : World)
    (root' : Core.Val) (world' : World) : Prop where
  /-- the function call succeeds with unit result and final root `root'` -/
  called : meaning [root] world = some { result := .unit, finals := [root'], world := world' }
  /-- the final root is admitted by the root type -/
  admits : entry.root.admits width root' = true
  /-- the call result satisfies the function's postcondition -/
  ensures :
    contract.ensures width [root] world { result := .unit, finals := [root'], world := world' }

/-- Inputs to one call of a reactor function, either `init` or `step`, on a root value and world.
This is data. -/
public structure ReactorCallInput where
  /-- target word width -/
  width : Core.Width
  /-- program entry metadata giving the root type and reactor signature -/
  entry : ProgramEntry
  /-- contract of the reactor function being called -/
  contract : Core.Contract
  /-- Core meaning of the reactor function -/
  meaning : Core.FnMeaning
  /-- root value passed to the call -/
  root : Core.Val
  /-- world before the call -/
  world : World

/-- What a call of a function whose spec has the reactor's signature gives back on a root of the
root's type that meets its precondition: a unit result, one final root of the root's type, and
an outcome that meets its postcondition. -/
public theorem reactorCall_of_holds (input : ReactorCallInput)
    (holds :
      Core.Spec.Holds { sig := input.entry.reactorSig, contract := input.contract } input.width
        input.meaning)
    (admits : input.entry.root.admits input.width input.root = true)
    (requires : input.contract.requires input.width [input.root]) :
    ∃ root' world',
      ReactorCallOutcome input.width input.entry input.contract input.meaning input.root input.world
        root' world' := by
  obtain ⟨callRes, called, hSpec⟩ :=
    holds [input.root] input.world
      (by
        simpa [Core.Sig.admitsArgs, ProgramEntry.reactorSig, Core.admitsArgList,
          Core.Ty.admitsPassed] using admits)
      requires
  rcases callRes with ⟨result, finals, world'⟩
  obtain ⟨typed, ensures⟩ := hSpec
  have unitEq : Core.Ty.admits input.width .unit result = (result == .unit) := rfl
  simp only [Core.Sig.admitsResult, ProgramEntry.reactorSig, unitEq, Bool.and_eq_true,
    beq_iff_eq] at typed
  obtain ⟨rfl, typedFinals⟩ := typed
  rcases finals with _ | ⟨root', _ | ⟨_, _⟩⟩
  · cases typedFinals
  · exact
      ⟨root', world',
        ⟨called, by
          simpa [Core.admitsFinalList, Core.Ty.isExclusive, Core.Ty.admitsPassed] using typedFinals,
          ensures⟩⟩
  · simp only [Core.admitsFinalList, Core.Ty.isExclusive, ite_true, List.isEmpty_cons,
      Bool.and_false, Bool.false_eq_true] at typedFinals

/-- What the source reactor knows at a state: before `init` the root is its starting value, and
between calls of `step` it is a value of its type that meets the invariant. -/
@[expose]
public def SourceObligations.AtState (toolchain : Toolchain) (entry : ProgramEntry)
    (program : ProgramSpecs) : Reactor.State → Prop
  | .beforeInit root _ => entry.rootStart toolchain.width = some root
  | .running root _ => entry.root.admits toolchain.width root = true ∧ program.invariant root
  | .ended _ => True

/-- From a state where the reactor knows what `AtState` says, it has ended, or it has a step to a
state where it knows it again. -/
-- readability-allow: binders (dot-notation method on 4-parameter public SourceObligations)
public theorem SourceObligations.progress {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {entry : ProgramEntry} {program : ProgramSpecs}
    (obligations : SourceObligations toolchain meaning entry program) (oracle : Oracle)
    {state : Reactor.State} (known : SourceObligations.AtState toolchain entry program state) :
    (Reactor.semantics toolchain.exits (meaning oracle) entry).Halted state ∨
      ∃ events next,
        Reactor.transition toolchain.exits (meaning oracle) entry state = some { events, next } ∧
          SourceObligations.AtState toolchain entry program next := by
  have meets := obligations.functions.meets oracle
  -- a call of `init` or `step` on a known root gives a unit result and one final root
  have callGoesOn :
    ∀ (sym : String) (root : Core.Val) (world : World),
      program.specs sym = some { sig := entry.reactorSig, contract := program.contracts sym } →
        entry.root.admits toolchain.width root = true →
        (program.contracts sym).requires toolchain.width [root] →
        (∀ root' r,
          (program.contracts sym).ensures toolchain.width [root] world r →
            r.finals = [root'] →
            Reactor.Continues toolchain.exits world r → program.invariant root') →
        ∃ events next,
          Reactor.call toolchain.exits (meaning oracle) sym root world = some { events, next } ∧
            SourceObligations.AtState toolchain entry program next := by
    intro sym root world spec admits requires keeps
    obtain ⟨root', world', callOut⟩ :=
      reactorCall_of_holds
        ⟨toolchain.width, entry, program.contracts sym, meaning oracle sym, root, world⟩
        (meets sym _ spec) admits requires
    dsimp only at callOut
    let cut := Reactor.cutAtExit toolchain.exits (world'.drop world.length)
    refine ⟨cut.1, if cut.2 then .ended (world ++ cut.1) else .running root' world', ?_, ?_⟩
    · simp only [Reactor.call, callOut.called]
      rfl
    · by_cases ends : cut.2 = true
      · simp only [ends, ite_true, SourceObligations.AtState]
      · simp only [ends, Bool.false_eq_true, ite_false, SourceObligations.AtState]
        exact ⟨callOut.admits, keeps root' _ callOut.ensures rfl (Bool.eq_false_iff.mpr ends)⟩
  cases state with
  | beforeInit root
    world =>
    obtain ⟨admits, requires⟩ := obligations.initRequires root known
    exact
      Or.inr
        (callGoesOn entry.init root world obligations.initSpec admits requires fun root' r =>
          obligations.initEstablishes root root' world r known)
  | running root world =>
    exact
      Or.inr
        (callGoesOn entry.step root world obligations.stepSpec known.1
          (obligations.stepRequires root known.2) fun root' r =>
          obligations.stepPreserves root root' world r known.2)
  | ended world => exact Or.inl ⟨world, rfl⟩

/-- An invariant of a semantics from `start`: a property of states that holds at `start` and is
kept by every step. This is proof-only evidence. -/
structure Semantics.Invariant (sem : Semantics) (start : sem.State) (holds : sem.State → Prop) :
    Prop where
  /-- the property holds at the start -/
  atStart : holds start
  /-- each step keeps the property -/
  keeps :
    ∀ {state next : sem.State} {events : List Event},
      holds state → sem.Step state events next → holds next

/-- An invariant holds at every state a run from the start reaches. -/
theorem Semantics.Invariant.holds_of_reaches {sem : Semantics} {start last : sem.State}
    {holds : sem.State → Prop} (invariant : Semantics.Invariant sem start holds)
    {trace : List Event} (reaches : sem.Reaches start trace last) : holds last := by
  obtain ⟨steps, run⟩ := reaches
  have go :
    ∀ {k : Nat} {first last : sem.State} {tr : List Event},
      holds first → sem.StarN k first tr last → holds last := by
    intro k first last tr atFirst r
    induction r with
    | refl => exact atFirst
    | step head _ ih => exact ih (invariant.keeps atFirst head)
  exact go invariant.atStart run

/-- **The source reactor never gets stuck.** When every function of every module realises its
spec against its imports' specs and the entry functions' contracts keep the invariant, the
reactor of the program never gets stuck, under every oracle. What it knows at each state,
`AtState`, holds at the start and is kept by every step, and from such a state it has a step or
has ended. -/
-- readability-allow: binders (dot-notation method on 4-parameter public SourceObligations, referenced by Tests/NonVacuous.lean)
public theorem SourceObligations.safe {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {entry : ProgramEntry} {program : ProgramSpecs}
    (obligations : SourceObligations toolchain meaning entry program) (oracle : Oracle)
    {start : Reactor.State} (starts : Reactor.start toolchain.width entry = some start) :
    (Reactor.semantics toolchain.exits (meaning oracle) entry).Safe start := by
  have atStart : SourceObligations.AtState toolchain entry program start := by
    simp only [Reactor.start, Option.map_eq_some_iff] at starts
    obtain ⟨root, found, rfl⟩ := starts
    exact found
  have invariant :
    Semantics.Invariant (Reactor.semantics toolchain.exits (meaning oracle) entry) start
      (SourceObligations.AtState toolchain entry program) := by
    refine ⟨atStart, fun {state next events} known step => ?_⟩
    rcases obligations.progress oracle known with ⟨world, rfl⟩ | ⟨events', next', taken, known'⟩
    · simp only [Reactor.transition, reduceCtorEq] at step
    · change
        Reactor.transition toolchain.exits (meaning oracle) entry state =
          some { events, next } at step
      rw [taken, Option.some.injEq, Reactor.Transition.mk.injEq] at step
      rw [← step.2]
      exact known'
  intro steps trace last run
  rcases obligations.progress oracle (invariant.holds_of_reaches ⟨steps, run⟩) with halted |
    ⟨events, next, taken, -⟩
  · exact Or.inl halted
  · exact Or.inr ⟨events, next, taken⟩

/-! ## The assumptions -/

/-- The assumptions of the headline theorem about one run of a program that may call C: the
program's modules are compiled one at a time into `units`, whose source meanings are `meaning`,
the C functions' objects `cUnits`, which declare no Millipede function, and the units are linked,
the reactor has its starting state, the proofs of the program's obligations hold one function at a
time, the loader loads the executable, and the loader's stack region holds the stack the program's
code needs. This is proof-only evidence. -/
public structure Headline.CAssumptions (target : Target) (meaning : Oracle → Core.Env)
    (cUnits units : List CompiledUnit) (cSymbols : List (String × Nat)) (entry : ProgramEntry)
    (built : Build) (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (sourceStart : Reactor.State) : Prop where
  /-- the modules are compiled one at a time -/
  compiles : Separate target.toolchain meaning units
  /-- the C units declare no Millipede function -/
  cDeclare : ∀ c ∈ cUnits, c.interface.exports = []
  /-- the C units and the modules' units are linked, with the C functions at the addresses given -/
  links : linkUnits target.toolchain (cUnits ++ units) entry cSymbols = .ok built
  /-- the reactor starts in `sourceStart` -/
  starts : Reactor.start target.toolchain.width entry = some sourceStart
  /-- each function realises its spec against its imports' specs, and the entry functions keep
  an invariant of the root -/
  sources : ∃ program : ProgramSpecs, SourceObligations target.toolchain meaning entry program
  /-- the loader loads the executable -/
  loads : target.toolchain.objectFormat.load config built.executable = .ok loaded
  /-- the loader's stack region holds the stack the program's code needs -/
  stackFits : built.codeStack ≤ config.stackSize

/-- The assumptions of the headline theorem about one run of a program that calls no C: those of
`Headline.CAssumptions` with no C unit. -/
public abbrev Headline.Assumptions (target : Target) (meaning : Oracle → Core.Env)
    (units : List CompiledUnit) (entry : ProgramEntry) (built : Build) (oracle : Oracle)
    (config : Loader.LoadConfig) (loaded : Loader.Loaded) (sourceStart : Reactor.State) : Prop :=
  Headline.CAssumptions target meaning [] units [] entry built oracle config loaded sourceStart

/-- The source reactor never gets stuck under the headline's assumptions, by
`SourceObligations.safe`. -/
-- readability-allow: binders (dot-notation method on 10-parameter public Headline.CAssumptions)
public theorem Headline.CAssumptions.safe {target : Target} {meaning : Oracle → Core.Env}
    {cUnits units : List CompiledUnit} {cSymbols : List (String × Nat)} {entry : ProgramEntry}
    {built : Build} {oracle : Oracle} {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    {sourceStart : Reactor.State}
    (assumptions :
      Headline.CAssumptions target meaning cUnits units cSymbols entry built oracle config loaded
        sourceStart) :
    (sourceReactor target meaning entry oracle).Safe sourceStart :=
  let ⟨_, obligations⟩ := assumptions.sources
  obligations.safe oracle assumptions.starts

/-- The headline theorem: for every program a target compiles one module at a time and links,
every oracle and every way the loader starts the executable, the machine's run from the loaded
state has the four properties of `Headline.Holds` against the source reactor. -/
@[expose]
public def Headline.Statement (target : Target) : Prop :=
  ∀ (meaning : Oracle → Core.Env) (units : List CompiledUnit) (entry : ProgramEntry) (built : Build)
    (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (sourceStart : Reactor.State),
    Headline.Assumptions target meaning units entry built oracle config loaded sourceStart →
      Headline.Holds (sourceReactor target meaning entry oracle)
        (target.machine.semantics oracle loaded) sourceStart (target.machine.start oracle loaded)
        (target.machine.stackPointer oracle loaded) config.stackTop built.stackBound built.stepBound

end Millipede.Link
