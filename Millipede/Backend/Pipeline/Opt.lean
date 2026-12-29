module

public import Millipede.Compile.LinSem
public import Millipede.Backend.LinStep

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
@[expose]
public def Keeps (width : Nat) (fn fn' : Fn Nat) : Prop :=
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
@[expose]
public def ticksOf (code : List (Instr Nat)) : List Nat :=
  code.filterMap fun
    | .tick n => if n = 0 then none else some n
    | _ => none

/-- Check that new code keeps the ticks of the old and, unless it may grow, is no longer. -/
@[expose]
public def checkShape (grows : Bool) (code code' : List (Instr Nat)) : Except String Unit := do
  unless ticksOf code' = ticksOf code do
    throw "it changed the ticks"
  unless grows || code'.length ≤ code.length do
    throw "it made the code longer"

/-- Check that new code satisfies a pass's tick, growth and length-cap flags. -/
@[expose]
public def checkPassShape (grows keepsTicks : Bool) (maxGrowth : Option Nat)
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
@[expose]
public def Pass.check {width : Nat} (pass : Pass width) (fn : Fn Nat) (code : List (Instr Nat)) :
    Except String Unit :=
  match pass.trust with
  | .proved _ => .ok ()
  | .validated check _ => check fn code

/-- The code a pass makes of a function, or why it is refused. -/
@[expose]
public def Pass.result {width : Nat} (pass : Pass width) (fn : Fn Nat) :
    Except String (List (Instr Nat)) := do
  let code : List (Instr Nat) := pass.run fn
  pass.check fn code
  checkPassShape pass.grows pass.keepsTicks pass.maxGrowth fn.code code
  return code

/-- A function after a pass, or as it was when the pass is refused. -/
@[expose]
public def Pass.apply {width : Nat} (pass : Pass width) (fn : Fn Nat) : Fn Nat :=
  match pass.result fn with
  | .ok code => withCode fn code
  | .error _ => fn

/-- A function after each pass of a list in turn. -/
@[expose]
public def optimise {width : Nat} : List (Pass width) → Fn Nat → Fn Nat
  | [], fn => fn
  | pass :: passes, fn => optimise passes (pass.apply fn)

/-- What a pass did to a function: the counts of its instructions before and after, leaving out
each `tick 0`, which selects to nothing, or why it was refused. -/
@[expose]
public def Pass.reportLine {width : Nat} (pass : Pass width) (fn : Fn Nat) : String :=
  let count (code : List (Instr Nat)) : Nat :=
    (code.filter fun
        | .tick 0 => false
        | _ => true).length
  match pass.result fn with
  | .ok code => s!"{pass.name} {count fn.code} -> {count code}"
  | .error msg => s!"{pass.name} refused: {msg}"

/-- What each pass of a list did to a function, one line per pass. -/
@[expose]
public def report {width : Nat} : List (Pass width) → Fn Nat → List String
  | [], _ => []
  | pass :: passes, fn => pass.reportLine fn :: report passes (pass.apply fn)

/-- A pass keeps what a function returns: its rewriting does when its trust says so, and a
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
      rw [hc] at h
      cases h
    | ok =>
      simp only [hc] at h
      split at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
      subst h
      cases ht : pass.trust with
      | proved sound => exact sound fn
      | validated _ sound =>
        simp only [Pass.check, ht] at hc
        exact sound fn _ hc

/-- The optimiser keeps what a function returns, pass by pass. -/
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

/-! ## Shared straight-line pass helpers -/

/-- If `code'` preserves every `runSteps` from `pc = 0` to `.returned out`, then `withCode fn code'`
satisfies `Keeps width fn`. -/
public theorem keeps_of_runSteps {width : Nat} {fn : Fn Nat} {code' : List (Instr Nat)}
    (h :
      ∀ (setting : Setting Nat width) (state : State Nat width) (steps : Nat)
        (out : Returned width),
        state.pc = 0 →
          runSteps setting fn.code steps (.running state) = some (.returned out) →
          ∃ steps', runSteps setting code' steps' (.running state) = some (.returned out)) :
    Keeps width fn (withCode fn code') := by
  intro setting call out ⟨⟨steps, hrun⟩, hres⟩
  simp only [Fn.run, Fn.entry] at hrun
  cases hentry : enterFrame call.mem setting.dataAddr fn.dataBytes with
  | none => simp [hentry] at hrun
  | some mem0 =>
    cases hvals : setVals (setting.junk 0) fn.params call.args with
    | none => simp [hentry, hvals] at hrun
    | some vals0 =>
      simp only [hentry, hvals, Option.bind_some] at hrun
      obtain ⟨cfg, hcfg, hleave⟩ := Option.map_eq_some_iff.mp hrun
      cases cfg with
      | running _ => simp [Config.leave] at hleave
      | returned
        out' =>
        obtain ⟨steps', hrun'⟩ := h setting ⟨0, vals0, mem0, call.world, 0, 0⟩ steps out' rfl hcfg
        exact ⟨⟨steps', by simp [Fn.run, Fn.entry, hentry, hvals, hrun', hleave]⟩, hres⟩

/-- A specialization of `keeps_of_runSteps` when `code'` preserves `runSteps` in the same number
of steps. -/
public theorem keeps_of_runSteps_eq {width : Nat} {fn : Fn Nat} {code' : List (Instr Nat)}
    (h :
      ∀ (setting : Setting Nat width) (state : State Nat width) (steps : Nat)
        (cfg : Config Nat width),
        state.pc = 0 →
          runSteps setting fn.code steps (.running state) = some cfg →
          runSteps setting code' steps (.running state) = some cfg) :
    Keeps width fn (withCode fn code') :=
  keeps_of_runSteps fun setting state steps out hpc hrun =>
    ⟨steps, h setting state steps (.returned out) hpc hrun⟩

/-- Forward straight-line rewrite threading state `s` through `stepInstr`. -/
@[expose]
public def forwardRewrite {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ) (s : σ) :
    List (Instr Nat) → List (Instr Nat)
  | [] => []
  | instr :: rest =>
    let (instr', s') := stepInstr s instr
    instr' :: forwardRewrite stepInstr s' rest

/-- State computed at instruction index `pc` by `stepInstr` starting from `s`. -/
@[expose]
public def forwardStateAt {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ) (s : σ) :
    List (Instr Nat) → Nat → σ
  | [], _ => s
  | _, 0 => s
  | instr :: rest, pc + 1 => forwardStateAt stepInstr (stepInstr s instr).2 rest pc

/-- Active state before `pc`, resetting to `empty` at any label. -/
@[expose]
public def forwardActiveState {σ : Type} (empty : σ) (stepInstr : σ → Instr Nat → Instr Nat × σ)
    (code : List (Instr Nat)) (pc : Nat) : σ :=
  match code[pc]? with
  | some (.label _) => empty
  | _ => forwardStateAt stepInstr empty code pc

/-- Specification of a straight-line forward rewrite over analysis state `σ`. This is data. -/
public structure ForwardPass (σ : Type) where
  /-- initial analysis state at entry and after every label -/
  empty : σ
  /-- instruction rewriter and state transfer function -/
  stepInstr : σ → Instr Nat → Instr Nat × σ

/-- Invariant and label-reset evidence for simulating a `ForwardPass`. This is a mix: `pass` and
`Hold` describe the rewrite and invariant, while `holdEmpty` and `labelReset` are proofs. -/
public structure ForwardSim (width : Nat) (σ : Type) where
  /-- the forward rewrite being proved sound -/
  pass : ForwardPass σ
  /-- state invariant tracked across basic blocks -/
  Hold : Setting Nat width → State Nat width → σ → Prop
  /-- the empty state satisfies `Hold` at every machine state -/
  holdEmpty : ∀ setting st, Hold setting st pass.empty
  /-- labels keep their label and reset the analysis state to `pass.empty` -/
  labelReset : ∀ s l, pass.stepInstr s (.label l) = (.label l, pass.empty)

/-- Two codes and a shared state and setting for comparing one execution step. This is data. -/
public structure StepPair (width : Nat) where
  /-- execution setting shared by both codes -/
  setting : Setting Nat width
  /-- original instruction list -/
  code : List (Instr Nat)
  /-- rewritten instruction list -/
  code' : List (Instr Nat)
  /-- machine state before the step -/
  state : State Nat width

/-- Evidence that `pair.code` and `pair.code'` agree on labels and on the instruction at
`pair.state.pc`. This is proof-only evidence. -/
public structure SameStep {width : Nat} (pair : StepPair width) : Prop where
  /-- both codes resolve every label to the same index -/
  labels : ∀ l, findLabel pair.code' l = findLabel pair.code l
  /-- both codes hold the same instruction at `pair.state.pc` -/
  atPc : pair.code'[pair.state.pc]? = pair.code[pair.state.pc]?

/-- Equal instruction lookups and matching label maps establish `SameStep`. -/
public theorem SameStep.of_gets {width : Nat} {pair : StepPair width} {instr : Instr Nat}
    (labels : ∀ l, findLabel pair.code' l = findLabel pair.code l)
    (hget : pair.code[pair.state.pc]? = some instr)
    (hget' : pair.code'[pair.state.pc]? = some instr) : SameStep pair :=
  { labels, atPc := by rw [hget', hget] }

/-- A code index together with the instruction located at that index. This is a mix: `code`,
`pc`, and `instr` are data, and `atPc` is a proof. -/
public structure CodeAt where
  /-- instruction sequence -/
  code : List (Instr Nat)
  /-- instruction index -/
  pc : Nat
  /-- instruction at `pc` -/
  instr : Instr Nat
  /-- `instr` sits at index `pc` of `code` -/
  atPc : code[pc]? = some instr

/-- A single non-halting execution step from `state` to `next` on `instr`. This is a mix:
`setting`, `code`, `state`, `next`, and `instr` are data, while `atPc` and `stepped` are proofs. -/
public structure StepRun (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- instruction sequence -/
  code : List (Instr Nat)
  /-- state before the step -/
  state : State Nat width
  /-- state after the step -/
  next : State Nat width
  /-- instruction executed at `state.pc` -/
  instr : Instr Nat
  /-- `instr` sits at `state.pc` -/
  atPc : code[state.pc]? = some instr
  /-- stepping `state` produces `next` -/
  stepped : step setting code state = some (.running next)

/-- `forwardRewrite` preserves code length. -/
public theorem forwardRewrite_length {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ) (s : σ)
    (code : List (Instr Nat)) : (forwardRewrite stepInstr s code).length = code.length := by
  induction code generalizing s <;> simp [forwardRewrite, *]

/-- Indexing into `forwardRewrite` yields the rewritten instruction for the state at `pc`. -/
public theorem forwardRewrite_get {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ) (s : σ)
    (pos : CodeAt) :
    (forwardRewrite stepInstr s pos.code)[pos.pc]? =
      some (stepInstr (forwardStateAt stepInstr s pos.code pos.pc) pos.instr).1 := by
  have aux :
    ∀ (code : List (Instr Nat)) (s : σ) (pc : Nat),
      code[pc]? = some pos.instr →
        (forwardRewrite stepInstr s code)[pc]? =
          some (stepInstr (forwardStateAt stepInstr s code pc) pos.instr).1 := by
    intro code
    induction code with
    | nil =>
      intro _ _ h
      simp at h
    | cons hd rest ih =>
      intro s pc h
      cases pc with
      | zero =>
        cases h
        rfl
      | succ pc => exact ih (stepInstr s hd).2 pc h
  exact aux pos.code s pos.pc pos.atPc

/-- When `stepInstr` preserves `labelOf`, `forwardRewrite` preserves the label sequence. -/
public theorem forwardRewrite_labels {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ)
    (hlab : ∀ s instr, labelOf (stepInstr s instr).1 = labelOf instr) (s : σ)
    (code : List (Instr Nat)) :
    (forwardRewrite stepInstr s code).map labelOf = code.map labelOf := by
  induction code generalizing s <;> simp_all [forwardRewrite]

/-- Advancing `pc` by one steps `forwardStateAt` by `stepInstr`. -/
public theorem forwardStateAt_succ {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ) (s : σ)
    (pos : CodeAt) :
    forwardStateAt stepInstr s pos.code (pos.pc + 1) =
      (stepInstr (forwardStateAt stepInstr s pos.code pos.pc) pos.instr).2 := by
  have aux :
    ∀ (code : List (Instr Nat)) (s : σ) (pc : Nat),
      code[pc]? = some pos.instr →
        forwardStateAt stepInstr s code (pc + 1) =
          (stepInstr (forwardStateAt stepInstr s code pc) pos.instr).2 := by
    intro code
    induction code with
    | nil =>
      intro _ _ h
      simp at h
    | cons hd rest ih =>
      intro s pc h
      cases pc with
      | zero =>
        cases h
        cases rest <;> rfl
      | succ pc => exact ih (stepInstr s hd).2 pc h
  exact aux pos.code s pos.pc pos.atPc

/-- Applying `stepInstr` to `forwardActiveState` agrees with `forwardStateAt` whenever labels
reset the state to `empty`. -/
public theorem forwardActiveState_step {σ : Type} (pass : ForwardPass σ)
    (hlab : ∀ s l, pass.stepInstr s (.label l) = (.label l, pass.empty)) (pos : CodeAt) :
    pass.stepInstr (forwardActiveState pass.empty pass.stepInstr pos.code pos.pc) pos.instr =
      pass.stepInstr (forwardStateAt pass.stepInstr pass.empty pos.code pos.pc) pos.instr := by
  have h := pos.atPc
  cases hI : pos.instr <;> simp only [forwardActiveState, h, hI] <;>
    first
    | rfl
    | simp [hlab]

/-- Moving to either a label or the fallthrough instruction preserves `sim.Hold` on
`forwardActiveState`. -/
public theorem forwardHold_active_next {width : Nat} {σ : Type} (sim : ForwardSim width σ)
    (run : StepRun width)
    (hn :
      (∃ l, run.code[run.next.pc]? = some (.label l)) ∨
        (run.next.pc = run.state.pc + 1 ∧
          sim.Hold run.setting run.next
            (sim.pass.stepInstr
                (forwardStateAt sim.pass.stepInstr sim.pass.empty run.code run.state.pc)
                run.instr).2)) :
    sim.Hold run.setting run.next
      (forwardActiveState sim.pass.empty sim.pass.stepInstr run.code run.next.pc) := by
  simp only [forwardActiveState]
  let pos : CodeAt := ⟨run.code, run.state.pc, run.instr, run.atPc⟩
  have fallback :
    (∀ l, run.code[run.next.pc]? ≠ some (.label l)) →
      sim.Hold run.setting run.next
        (forwardStateAt sim.pass.stepInstr sim.pass.empty run.code run.next.pc) :=
    fun hnl => by
    rcases hn with ⟨l, hl⟩ | ⟨hpc, hhold⟩
    · exact absurd hl (hnl l)
    · rwa [hpc, forwardStateAt_succ sim.pass.stepInstr sim.pass.empty pos]
  cases hnc : run.code[run.next.pc]? with
  | none => exact fallback (by simp [hnc])
  | some ni =>
    cases ni with
    | label _ => exact sim.holdEmpty run.setting run.next
    | _ => exact fallback (by simp [hnc])

/-- The lockstep step-and-invariant goal for a straight-line pass at `(state, s')`. -/
@[expose]
public def StepPreserves {width : Nat} {σ : Type} (Hold : State Nat width → σ → Prop)
    (setting : Setting Nat width) (code code' : List (Instr Nat)) (state : State Nat width)
    (s' : σ) : Prop :=
  step setting code' state = step setting code state ∧
    ∀ next,
      step setting code state = some (.running next) →
        (∃ l, code[next.pc]? = some (.label l)) ∨ (next.pc = state.pc + 1 ∧ Hold next s')

/-- Multi-step lockstep simulation for a straight-line forward rewrite described by `sim`. -/
public theorem runSteps_forwardRewrite {width : Nat} {σ : Type} (sim : ForwardSim width σ)
    (setting : Setting Nat width) (code : List (Instr Nat))
    (hStep :
      ∀ (state : State Nat width) (s : σ) (instr : Instr Nat),
        sim.Hold setting state s →
          code[state.pc]? = some instr →
          (forwardRewrite sim.pass.stepInstr sim.pass.empty code)[state.pc]? =
            some (sim.pass.stepInstr s instr).1 →
          StepPreserves (sim.Hold setting) setting code
            (forwardRewrite sim.pass.stepInstr sim.pass.empty code) state
            (sim.pass.stepInstr s instr).2) :
    ∀ (steps : Nat) (state : State Nat width) (cfg : Config Nat width),
      sim.Hold setting state (forwardActiveState sim.pass.empty sim.pass.stepInstr code state.pc) →
        runSteps setting code steps (.running state) = some cfg →
        runSteps setting (forwardRewrite sim.pass.stepInstr sim.pass.empty code) steps
            (.running state) =
          some cfg
  | 0, _, _, _, hrun => hrun
  | steps + 1, state, cfg, hold, hrun => by
    simp only [runSteps] at hrun ⊢
    cases hget : code[state.pc]? with
    | none => simp [step, hget] at hrun
    | some instr =>
      let pos : CodeAt := ⟨code, state.pc, instr, hget⟩
      have hact := forwardActiveState_step sim.pass sim.labelReset pos
      have hget' :
        (forwardRewrite sim.pass.stepInstr sim.pass.empty code)[state.pc]? =
          some
            (sim.pass.stepInstr (forwardActiveState sim.pass.empty sim.pass.stepInstr code state.pc)
                instr).1 := by
        rw [forwardRewrite_get sim.pass.stepInstr sim.pass.empty pos, hact]
      obtain ⟨hs, hn⟩ :=
        hStep state (forwardActiveState sim.pass.empty sim.pass.stepInstr code state.pc) instr hold
          hget hget'
      rw [hs]
      cases hst : step setting code state with
      | none => simp [hst] at hrun
      | some c =>
        cases c with
        | returned _ => simpa [hst] using hrun
        | running next =>
          rw [hact] at hn
          exact
            runSteps_forwardRewrite sim setting code hStep steps next cfg
              (forwardHold_active_next sim ⟨setting, code, state, next, instr, hget, hst⟩
                (hn next hst))
              (by simpa [hst] using hrun)

/-- A straight-line forward rewrite satisfying its single-step preservation proof keeps what any
function returns. -/
public theorem forwardRewrite_keeps {width : Nat} {σ : Type} (sim : ForwardSim width σ)
    (hStep :
      ∀ (setting : Setting Nat width) (code : List (Instr Nat)) (state : State Nat width) (s : σ)
        (instr : Instr Nat),
        sim.Hold setting state s →
          code[state.pc]? = some instr →
          (forwardRewrite sim.pass.stepInstr sim.pass.empty code)[state.pc]? =
            some (sim.pass.stepInstr s instr).1 →
          StepPreserves (sim.Hold setting) setting code
            (forwardRewrite sim.pass.stepInstr sim.pass.empty code) state
            (sim.pass.stepInstr s instr).2)
    (fn : Fn Nat) :
    Keeps width fn (withCode fn (forwardRewrite sim.pass.stepInstr sim.pass.empty fn.code)) :=
  keeps_of_runSteps_eq fun setting state steps cfg hpc hrun =>
    runSteps_forwardRewrite sim setting fn.code (hStep setting fn.code) steps state cfg
      (by
        have h0 :
          forwardActiveState sim.pass.empty sim.pass.stepInstr fn.code state.pc =
            sim.pass.empty := by
          rw [hpc]
          simp only [forwardActiveState]
          cases fn.code with
          | nil => rfl
          | cons ins _ => cases ins <;> rfl
        rw [h0]
        exact sim.holdEmpty setting state)
      hrun

/-- An unchanged instruction whose post-state resets to an unconditionally valid invariant satisfies
`StepPreserves`. -/
public theorem step_unchanged_empty {width : Nat} {Post : State Nat width → Prop}
    (pair : StepPair width) (same : SameStep pair) (hPost : ∀ st, Post st) :
    step pair.setting pair.code' pair.state = step pair.setting pair.code pair.state ∧
      ∀ next,
        step pair.setting pair.code pair.state = some (.running next) →
          (∃ l, pair.code[next.pc]? = some (.label l)) ∨
            (next.pc = pair.state.pc + 1 ∧ Post next) :=
  ⟨step_congr pair.setting same.atPc same.labels, fun next h => by
    rcases step_pc pair.setting h with hpc | ⟨l, hfind⟩
    · exact .inr ⟨hpc, hPost next⟩
    · exact .inl ⟨l, findLabel_get hfind⟩⟩

/-- An unchanged instruction whose fallthrough preserves `Post` satisfies `StepPreserves`. -/
public theorem step_unchanged_keep {width : Nat} {Post : State Nat width → Prop}
    (pair : StepPair width) (same : SameStep pair)
    (hKeep :
      ∀ next,
        next.pc = pair.state.pc + 1 →
          step pair.setting pair.code pair.state = some (.running next) → Post next) :
    step pair.setting pair.code' pair.state = step pair.setting pair.code pair.state ∧
      ∀ next,
        step pair.setting pair.code pair.state = some (.running next) →
          (∃ l, pair.code[next.pc]? = some (.label l)) ∨
            (next.pc = pair.state.pc + 1 ∧ Post next) :=
  ⟨step_congr pair.setting same.atPc same.labels, fun next h => by
    rcases step_pc pair.setting h with hpc | ⟨l, hfind⟩
    · exact .inr ⟨hpc, hKeep next hpc h⟩
    · exact .inl ⟨l, findLabel_get hfind⟩⟩

/-- Writing a single destination slot preserves every other slot's value. -/
private theorem step_noncall_set1 {width : Nat} {state next : State Nat width} {dst x : Nat}
    {val : Word width} (h : some (state.next (setVal state.vals dst val)) = some (.running next))
    (hne : x ≠ dst) : next.vals x = state.vals x := by
  cases h
  simp [setVal, hne]

/-- Jumping to a label leaves the slot valuation unchanged. -/
private theorem step_noncall_jump {width : Nat} {code : List (Instr Nat)}
    {state next : State Nat width} {l : Nat} (hj : state.jump code l = some (.running next)) :
    next.vals = state.vals := by
  obtain ⟨_, _, hj⟩ := Option.map_eq_some_iff.mp hj
  simp only [Config.running.injEq] at hj
  rw [← hj]

/-- A step of an instruction that is not a `call` preserves every slot not in `defsOf instr`. -/
public theorem step_noncall_vals {width : Nat} (run : StepRun width)
    (notCall : ∀ sym args dsts cCall, run.instr ≠ .call sym args dsts cCall) {x : Nat}
    (hx : x ∉ defsOf run.instr) : run.next.vals x = run.state.vals x := by
  have hi := run.atPc
  have h := run.stepped
  cases hI : run.instr
  case call sym args dsts cCall => exact absurd hI (notCall sym args dsts cCall)
  case mov d _ =>
    rw [hI] at hi hx
    exact step_noncall_set1 ((step_mov run.setting hi).symm.trans h) (by simpa [defsOf] using hx)
  case bin d op lhs rhs =>
    rw [hI] at hi hx
    exact step_noncall_set1 ((step_bin run.setting hi).symm.trans h) (by simpa [defsOf] using hx)
  case frameAddr d _ =>
    rw [hI] at hi hx
    exact
      step_noncall_set1 ((step_frameAddr run.setting hi).symm.trans h) (by simpa [defsOf] using hx)
  case load d w addr off | loadIdx d w base idx sc
    off =>
    rw [hI] at hi hx
    first
    | rw [step_load run.setting hi] at h
    | rw [step_loadIdx run.setting hi] at h
    obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    exact step_noncall_set1 (congrArg some h) (by simpa [defsOf] using hx)
  case store w addr off src | storeIdx w base idx sc off
    src =>
    rw [hI] at hi
    first
    | rw [step_store run.setting hi] at h
    | rw [step_storeIdx run.setting hi] at h
    obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    rw [← Config.running.inj h]
  case syscall _ _ =>
    rw [hI] at hi hx
    rw [step_syscall run.setting hi] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hv, h⟩ := Option.map_eq_some_iff.mp h
    rw [← Config.running.inj h]
    exact setVals_other hv fun mem => hx (by simpa [defsOf] using mem)
  case label _ | tick _ =>
    rw [hI] at hi
    first
    | rw [step_label run.setting hi] at h
    | rw [step_tick run.setting hi] at h
    rw [← Config.running.inj (Option.some.inj h)]
  case jmp l =>
    rw [hI] at hi
    rw [step_noncall_jump ((step_jmp run.setting hi).symm.trans h)]
  case jnz _ l | jcmp cmp lhs rhs l =>
    rw [hI] at hi
    first
    | rw [step_jnz run.setting hi] at h
    | rw [step_jcmp run.setting hi] at h
    split at h
    · rw [step_noncall_jump h]
    · rw [← Config.running.inj (Option.some.inj h)]
  case ret _ =>
    rw [hI] at hi
    rw [step_ret run.setting hi] at h
    cases h

end Millipede.Backend.Opt
