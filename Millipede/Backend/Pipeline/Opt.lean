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

/-! ## Control-flow helpers -/

/-- The label an instruction may jump to, if it is a jump. -/
@[expose]
public def jumpTarget {L : Type} : Instr L → Option Nat
  | .jmp l | .jnz _ l | .jcmp _ _ _ l => some l
  | _ => none

/-- Whether an instruction may fall through to the next index. -/
@[expose]
public def fallsThrough {L : Type} : Instr L → Bool
  | .jmp _ | .ret _ => false
  | _ => true

/-- Running one step from a running configuration equals `step`. -/
public theorem runSteps_one {L : Type} [DecidableEq L] {width : Nat} (setting : Setting L width)
    (code : List (Instr L)) (state : State L width) :
    runSteps setting code 1 (.running state) = step setting code state := by
  simp only [runSteps]
  cases step setting code state <;> rfl

/-- Outcome of classifying a running step into either a fallthrough or a taken jump. This is
proof-only evidence. -/
public inductive StepPcBranch {width : Nat} (run : StepRun width) : Prop where
  /-- the step fell through to `run.state.pc + 1` on a fallthrough instruction -/
  | fall (pc : run.next.pc = run.state.pc + 1) (falls : fallsThrough run.instr = true)
  /-- the step jumped to label `l` without changing `vals` -/
  |
  jump (l : Nat) (target : jumpTarget run.instr = some l)
    (found : findLabel run.code l = some run.next.pc) (vals : run.next.vals = run.state.vals)

/-- Every running step either falls through on a fallthrough instruction or jumps to its resolved
`jumpTarget` without changing `vals`. -/
public theorem step_pc_branch {width : Nat} (run : StepRun width) : StepPcBranch run := by
  have hi := run.atPc
  have h := run.stepped
  have ofJump :
    ∀ {l},
      jumpTarget run.instr = some l →
        run.state.jump run.code l = some (.running run.next) → StepPcBranch run :=
    fun {l} ht hj => by
    obtain ⟨q, hf, eq⟩ := Option.map_eq_some_iff.mp hj
    have hne := Config.running.inj eq
    exact
      .jump l ht
        (by
          rw [← hne]
          exact hf)
        (by rw [← hne])
  cases hI : run.instr
  case jmp l =>
    rw [hI] at hi
    exact ofJump (by simp [hI, jumpTarget]) ((step_jmp run.setting hi).symm.trans h)
  case jnz _ l | jcmp _ _ _ l =>
    rw [hI] at hi
    first
    | rw [step_jnz run.setting hi] at h
    | rw [step_jcmp run.setting hi] at h
    split at h
    · exact ofJump (by simp [hI, jumpTarget]) h
    · have hne := Config.running.inj (Option.some.inj h)
      exact .fall (by rw [← hne]) (by simp [hI, fallsThrough])
  case ret _ =>
    rw [hI] at hi
    rw [step_ret run.setting hi] at h
    cases h
  all_goals
    rw [hI] at hi
    exact .fall (step_nonJump_pc run.setting hi trivial h) (by simp [hI, fallsThrough])

/-- A step that keeps running transitions to a successor of the executed instruction. -/
public theorem step_successor {width : Nat} (setting : Setting Nat width) {code : List (Instr Nat)}
    {state state' : State Nat width} (h : step setting code state = some (.running state')) :
    ∃ instr, code[state.pc]? = some instr ∧ state'.pc ∈ successors code state.pc instr := by
  cases hi : code[state.pc]? with
  | none => simp [step_none setting hi] at h
  | some instr =>
    refine ⟨instr, rfl, ?_⟩
    cases step_pc_branch ⟨setting, code, state, state', instr, hi, h⟩ with
    | fall hpc hfalls =>
      rw [hpc]
      cases instr <;> simp_all [fallsThrough, successors]
    | jump l ht hf _ => cases instr <;> cases ht <;> simp [successors, hf]

/-! ## Generic CFG-wide relational simulation -/

/-- Lift a state relation `Inv` to configurations: matching returns or related running states. -/
@[expose]
public def ConfigRel {L₁ L₂ : Type} {width : Nat} (Inv : State L₁ width → State L₂ width → Prop) :
    Config L₁ width → Config L₂ width → Prop
  | .running s₁, .running s₂ => Inv s₁ s₂
  | .returned out₁, .returned out₂ => out₂ = out₁
  | _, _ => False

/-- Specification of a CFG-wide relational forward simulation between two Lin codes over location
types `L₁` and `L₂`. This is a mix: settings, codes, and `Inv` are data, while `stepSim` is a
proof. -/
public structure CfgSim (L₁ L₂ : Type) [DecidableEq L₁] [DecidableEq L₂] (width : Nat) where
  /-- execution setting for the source code -/
  srcSetting : Setting L₁ width
  /-- execution setting for the target code -/
  dstSetting : Setting L₂ width
  /-- source instruction sequence -/
  srcCode : List (Instr L₁)
  /-- target instruction sequence -/
  dstCode : List (Instr L₂)
  /-- state relation preserved across simulation steps -/
  Inv : State L₁ width → State L₂ width → Prop
  /-- each source step is matched by zero or more target steps preserving `ConfigRel Inv` -/
  stepSim :
    ∀ state state' config,
      Inv state state' →
        step srcSetting srcCode state = some config →
        ∃ steps' config',
          runSteps dstSetting dstCode steps' (.running state') = some config' ∧
            ConfigRel Inv config config'

section PureDefOps

-- location type
variable {L : Type} [DecidableEq L]
-- word width in bits
variable {width : Nat}

/-- The destination slot of a pure single-slot definition (`mov`, `bin`, or `frameAddr`). -/
@[expose]
public def pureDefOf : Instr L → Option L
  | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ => some dst
  | _ => none

/-- The word computed by a pure single-slot definition (`mov`, `bin`, or `frameAddr`). -/
@[expose]
public def pureDefVal (setting : Setting L width) (vals : L → Word width) : Instr L → Word width
  | .mov _ src => Operand.eval vals src
  | .bin _ op lhs rhs => op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)
  | .frameAddr _ offset => BitVec.ofNat width (setting.dataAddr + offset)
  | _ => 0

/-- Stepping a pure single-slot definition writes `pureDefVal` to its destination and falls
through. -/
public theorem step_pureDef {code : List (Instr L)} (setting : Setting L width)
    {state : State L width} {instr : Instr L} :
    ∀ {dst : L},
      code[state.pc]? = some instr →
        pureDefOf instr = some dst →
        step setting code state =
          some (state.next (setVal state.vals dst (pureDefVal setting state.vals instr))) := by
  intro dst atPc hPure
  cases instr <;> simp only [pureDefOf, Option.some.injEq, reduceCtorEq] at hPure <;> subst hPure
  · exact step_mov setting atPc
  · exact step_bin setting atPc
  · exact step_frameAddr setting atPc

end PureDefOps

/-- Outcome of matching a source configuration in `sim.dstCode`. This is proof-only evidence. -/
public structure CfgStepOut {L₁ L₂ : Type} [DecidableEq L₁] [DecidableEq L₂] {width : Nat}
    (sim : CfgSim L₁ L₂ width) (state' : State L₂ width) (config : Config L₁ width) (steps' : Nat)
    (config' : Config L₂ width) : Prop where
  /-- the target code reaches `config'` from `state'` in `steps'` steps -/
  ran : runSteps sim.dstSetting sim.dstCode steps' (.running state') = some config'
  /-- `config'` relates to `config` under `sim.Inv` -/
  rel : ConfigRel sim.Inv config config'

section CfgSimOps

-- source location type
variable {L₁ : Type} [DecidableEq L₁]
-- target location type
variable {L₂ : Type} [DecidableEq L₂]
-- word width in bits
variable {width : Nat}

omit [DecidableEq L₁] in
/-- Lift a one-step relational target match to a zero-or-more-step `CfgSim` obligation. -/
public theorem CfgSim.stepOne {setting : Setting L₂ width} {code : List (Instr L₂)}
    {state' : State L₂ width} {Inv : State L₁ width → State L₂ width → Prop}
    {config : Config L₁ width}
    (h : ∃ config', step setting code state' = some config' ∧ ConfigRel Inv config config') :
    ∃ steps' config',
      runSteps setting code steps' (.running state') = some config' ∧
        ConfigRel Inv config config' :=
  let ⟨config', hs, hr⟩ := h
  ⟨1, config', by rw [runSteps_one, hs], hr⟩

/-- Multi-step relational simulation: any source run reaching `config` has a target run reaching a
related configuration. -/
public theorem CfgSim.runSteps_out (sim : CfgSim L₁ L₂ width) :
    ∀ {steps : Nat} {state : State L₁ width} {state' : State L₂ width} {config : Config L₁ width},
      sim.Inv state state' →
        runSteps sim.srcSetting sim.srcCode steps (.running state) = some config →
        ∃ steps' config', CfgStepOut sim state' config steps' config'
  | 0, _, _, _, inv, hrun => by
    cases hrun
    exact ⟨0, _, rfl, inv⟩
  | steps + 1, state, state', config, inv, hrun => by
    simp only [runSteps] at hrun
    cases hs : step sim.srcSetting sim.srcCode state with
    | none => simp [hs] at hrun
    | some cfg₁ =>
      rw [hs] at hrun
      obtain ⟨k, c', hStep⟩ := sim.stepSim state state' cfg₁ inv hs
      cases cfg₁ with
      | returned out =>
        simp only [runSteps_returned, Option.some.injEq] at hrun
        rw [← hrun]
        exact ⟨k, c', hStep.1, hStep.2⟩
      | running next =>
        cases c' with
        | returned _ => cases hStep.2
        | running next' =>
          obtain ⟨k', c'', hTail⟩ := sim.runSteps_out hStep.2 hrun
          exact ⟨k + k', c'', by rw [runSteps_add, hStep.1, Option.bind_some, hTail.ran], hTail.rel⟩

/-- Multi-step relational simulation specialized to returning runs. -/
public theorem CfgSim.runSteps_returned (sim : CfgSim L₁ L₂ width) :
    ∀ {steps : Nat} {state : State L₁ width} {state' : State L₂ width} {out : Returned width},
      sim.Inv state state' →
        runSteps sim.srcSetting sim.srcCode steps (.running state) = some (.returned out) →
        ∃ steps',
          runSteps sim.dstSetting sim.dstCode steps' (.running state') = some (.returned out) := by
  intro steps state state' out inv hrun
  obtain ⟨steps', config', hOut⟩ := sim.runSteps_out inv hrun
  cases config' with
  | running _ => cases hOut.rel
  | returned out' =>
    cases hOut.rel
    exact ⟨steps', hOut.ran⟩

end CfgSimOps

/-- Strong-induction simulation combinator for passes where one target transition may consume
multiple source steps. -/
public theorem runSteps_strong {width : Nat} {setting : Setting Nat width}
    {code code' : List (Instr Nat)} {Inv : State Nat width → Prop} {out : Returned width}
    (hStep :
      ∀ (s : Nat) (st : State Nat width),
        Inv st →
          runSteps setting code (s + 1) (.running st) = some (.returned out) →
          (∀ m,
            m < s + 1 →
              ∀ st',
                Inv st' →
                  runSteps setting code m (.running st') = some (.returned out) →
                  ∃ steps', runSteps setting code' steps' (.running st') = some (.returned out)) →
          ∃ steps', runSteps setting code' steps' (.running st) = some (.returned out)) :
    ∀ (steps : Nat) (st : State Nat width),
      Inv st →
        runSteps setting code steps (.running st) = some (.returned out) →
        ∃ steps', runSteps setting code' steps' (.running st) = some (.returned out) := by
  intro steps
  induction steps using Nat.strongRecOn with
  | ind steps ih =>
    intro st hinv hrun
    cases steps with
    | zero => cases hrun
    | succ s => exact hStep s st hinv hrun ih

/-! ## Lockstep dataflow simulation -/

/-- Specification of a lockstep same-state simulation driven by a state invariant `Inv`. This is a
mix: `setting`, `code`, `code'`, and `Inv` are data, while `stepEq` and `stepNext` are proofs. -/
public structure DataflowSim (L : Type) [DecidableEq L] (width : Nat) where
  /-- execution setting shared by both codes -/
  setting : Setting L width
  /-- original instruction sequence -/
  code : List (Instr L)
  /-- rewritten instruction sequence -/
  code' : List (Instr L)
  /-- state invariant preserved by every running step of `code` -/
  Inv : State L width → Prop
  /-- under `Inv`, both codes take the identical step -/
  stepEq : ∀ state : State L width, Inv state → step setting code' state = step setting code state
  /-- every running step of `code` preserves `Inv` -/
  stepNext :
    ∀ state next : State L width,
      Inv state → step setting code state = some (.running next) → Inv next

/-- Multi-step lockstep equality for a `DataflowSim`. -/
public theorem DataflowSim.runSteps_eq {L : Type} [DecidableEq L] {width : Nat}
    (sim : DataflowSim L width) :
    ∀ (steps : Nat) (state : State L width),
      sim.Inv state →
        runSteps sim.setting sim.code' steps (.running state) =
          runSteps sim.setting sim.code steps (.running state)
  | 0, _, _ => rfl
  | steps + 1, state, inv => by
    simp only [runSteps, sim.stepEq state inv]
    cases hs : step sim.setting sim.code state with
    | none => rfl
    | some cfg =>
      cases cfg with
      | returned _ => simp
      | running next => exact sim.runSteps_eq steps next (sim.stepNext state next inv hs)

/-- Lift a per-setting `DataflowSim` whose invariant holds at `pc = 0` to `Keeps`. -/
public theorem DataflowSim.keeps {width : Nat} {fn : Fn Nat} {code' : List (Instr Nat)}
    (mk : Setting Nat width → DataflowSim Nat width)
    (hCode : ∀ s, (mk s).setting = s ∧ (mk s).code = fn.code ∧ (mk s).code' = code')
    (hEntry : ∀ s (st : State Nat width), st.pc = 0 → (mk s).Inv st) :
    Keeps width fn (withCode fn code') :=
  keeps_of_runSteps_eq fun setting state steps _ hpc hrun => by
    have ⟨hs, hc, hc'⟩ := hCode setting
    have eq := (mk setting).runSteps_eq steps state (hEntry setting state hpc)
    rw [hs, hc, hc'] at eq
    exact eq.trans hrun

/-! ## Polymorphic live-set relational simulation -/

/-- The slots live before the instruction at `pc`, empty past the end of `live`. -/
@[expose]
public def liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  live.getD pc []

/-- The slots live after `instr` at `pc`: the union of `liveAt live` over its successors. -/
@[expose]
public def liveAfter (code : List (Instr Nat)) (live : List (List Nat)) (pc : Nat)
    (instr : Instr Nat) : List Nat :=
  (successors code pc instr).flatMap (liveAt live)

/-- Every slot live at a successor belongs to `liveAfter`. -/
public theorem liveAt_succ_sub {code : List (Instr Nat)} {live : List (List Nat)} {pc q : Nat}
    {instr : Instr Nat} (hq : q ∈ successors code pc instr) :
    ∀ x ∈ liveAt live q, x ∈ liveAfter code live pc instr := fun _ hx =>
  List.mem_flatMap.mpr ⟨q, hq, hx⟩

/-- An operand with its slot replaced by its image under `loc`. -/
@[expose]
public def renameOperand {M : Type} (loc : Nat → M) : Operand Nat → Operand M
  | .loc x => .loc (loc x)
  | .imm value => .imm value

/-- An instruction with every slot replaced by its image under `loc`. -/
@[expose]
public def renameInstr {M : Type} (loc : Nat → M) : Instr Nat → Instr M
  | .mov dst src => .mov (loc dst) (renameOperand loc src)
  | .bin dst op lhs rhs => .bin (loc dst) op (renameOperand loc lhs) (renameOperand loc rhs)
  | .frameAddr dst offset => .frameAddr (loc dst) offset
  | .load dst w addr offset => .load (loc dst) w (renameOperand loc addr) offset
  | .store w addr offset src => .store w (renameOperand loc addr) offset (renameOperand loc src)
  | .loadIdx dst w base index scale offset =>
    .loadIdx (loc dst) w (renameOperand loc base) (renameOperand loc index) scale offset
  | .storeIdx w base index scale offset src =>
    .storeIdx w (renameOperand loc base) (renameOperand loc index) scale offset
      (renameOperand loc src)
  | .call sym args dsts cCall => .call sym (args.map (renameOperand loc)) (dsts.map loc) cCall
  | .syscall args dst => .syscall (args.map (renameOperand loc)) (loc dst)
  | .label l => .label l
  | .jmp l => .jmp l
  | .jnz cond l => .jnz (renameOperand loc cond) l
  | .jcmp cmp lhs rhs l => .jcmp cmp (renameOperand loc lhs) (renameOperand loc rhs) l
  | .ret vals => .ret (vals.map (renameOperand loc))
  | .tick n => .tick n

/-- Renaming an operand by `id` leaves it unchanged. -/
@[simp]
public theorem renameOperand_id (op : Operand Nat) : renameOperand id op = op := by cases op <;> rfl

/-- Mapping `renameOperand id` over an operand list leaves it unchanged. -/
@[simp]
public theorem map_renameOperand_id (ops : List (Operand Nat)) :
    ops.map (renameOperand id) = ops := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Renaming an instruction by `id` leaves it unchanged. -/
@[simp]
public theorem renameInstr_id (instr : Instr Nat) : renameInstr id instr = instr := by
  cases instr <;> simp [renameInstr]

/-- Renaming slots keeps every label unchanged. -/
@[simp]
public theorem labelOf_renameInstr {M : Type} (loc : Nat → M) (instr : Instr Nat) :
    labelOf (renameInstr loc instr) = labelOf instr := by cases instr <;> rfl

section LiveVals

-- target location type
variable {M : Type}
-- word width in bits
variable {width : Nat}

/-- An operand whose slots agree through `loc` evaluates alike after renaming. -/
public theorem eval_rename {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {op : Operand Nat} (agree : ∀ x ∈ operandLocs op, vals' (loc x) = vals x) :
    Operand.eval vals' (renameOperand loc op) = Operand.eval vals op :=
  match op with
  | .imm _ => rfl
  | .loc x => agree x (List.mem_singleton_self _)

/-- An operand list whose slots agree through `loc` evaluates alike after renaming. -/
public theorem evalList_rename {loc : Nat → M} {vals : Nat → Word width} {vals' : M → Word width}
    {ops : List (Operand Nat)} (agree : ∀ x ∈ ops.flatMap operandLocs, vals' (loc x) = vals x) :
    Operand.evalList vals' (ops.map (renameOperand loc)) = Operand.evalList vals ops := by
  simp only [Operand.evalList, List.map_map]
  exact
    List.map_congr_left fun _ ho =>
      eval_rename fun _ hx => agree _ (List.mem_flatMap.mpr ⟨_, ho, hx⟩)

/-- Two valuations agreeing on `here` evaluate any operand using slots in `here` identically. -/
public theorem eval_of_live {v1 v2 : Nat → Word width} {here : List Nat}
    (h : ∀ x ∈ here, v2 x = v1 x) {op : Operand Nat} (hu : ∀ x ∈ operandLocs op, x ∈ here) :
    Operand.eval v2 op = Operand.eval v1 op := by
  simpa using eval_rename (loc := id) (vals := v1) (vals' := v2) fun x hx => h x (hu x hx)

/-- Two valuations agreeing on `here` evaluate any operand list using slots in `here`
identically. -/
public theorem evalList_of_live {v1 v2 : Nat → Word width} {here : List Nat}
    (h : ∀ x ∈ here, v2 x = v1 x) {ops : List (Operand Nat)}
    (hu : ∀ x ∈ ops.flatMap operandLocs, x ∈ here) :
    Operand.evalList v2 ops = Operand.evalList v1 ops := by
  have heq := evalList_rename (loc := id) (vals := v1) (vals' := v2) fun x hx => h x (hu x hx)
  rwa [map_renameOperand_id] at heq

/-- `pureDefVal` depends only on the slots read by the instruction. -/
public theorem pureDefVal_congr {width : Nat} {setting : Setting Nat width}
    {vals vals' : Nat → Word width} {instr : Instr Nat}
    (agree : ∀ x ∈ usesOf instr, vals' x = vals x) :
    pureDefVal setting vals' instr = pureDefVal setting vals instr := by
  cases instr with
  | mov _ src => simpa only [pureDefVal, renameOperand_id] using eval_rename (loc := id) agree
  | bin _ op lhs rhs =>
    simp only [pureDefVal]
    rw [show Operand.eval vals' lhs = Operand.eval vals lhs by
        simpa [renameOperand_id] using
          eval_rename (loc := id) fun x hx => agree x (List.mem_append_left _ hx),
      show Operand.eval vals' rhs = Operand.eval vals rhs by
        simpa [renameOperand_id] using
          eval_rename (loc := id) fun x hx => agree x (List.mem_append_right _ hx)]
  | _ => rfl

end LiveVals

section SetValsHelpers

-- location type
variable {L : Type} [DecidableEq L]
-- word width in bits
variable {width : Nat}

/-- `setVals` succeeds only on destination and value lists of equal length. -/
public theorem setVals_length {vals vals' : L → Word width} {dsts : List L}
    {values : List (Word width)} (h : setVals vals dsts values = some vals') :
    dsts.length = values.length :=
  match dsts, values with
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by cases h
  | _ :: _, _ :: _ => by
    simp only [setVals] at h
    exact congrArg Nat.succ (setVals_length h)

/-- `setVals` of a single destination succeeds only on a singleton value list. -/
public theorem setVals_single {vals vals' : L → Word width} {d : L} {values : List (Word width)}
    (h : setVals vals [d] values = some vals') :
    ∃ value, values = [value] ∧ vals' = setVal vals d value :=
  match values, h with
  | [value], h =>
    ⟨value, rfl, by
      simp only [setVals, Option.some.injEq] at h
      exact h.symm⟩

/-- Setting the same words into two valuations preserves agreement and makes destinations agree. -/
public theorem setVals_agree {vals vals' after after' : L → Word width} {dsts : List L}
    {values : List (Word width)} (h : setVals vals dsts values = some after)
    (h' : setVals vals' dsts values = some after') :
    ∀ x, (vals' x = vals x ∨ x ∈ dsts) → after' x = after x := by
  induction dsts generalizing vals vals' values with
  | nil => cases values <;> simp_all [setVals]
  | cons dst dsts ih =>
    cases values with
    | nil => simp [setVals] at h
    | cons value values =>
      simp only [setVals] at h h'
      intro x hx
      refine ih h h' x ?_
      by_cases hd : x = dst
      · subst hd
        left
        simp only [setVal, ↓reduceIte]
      · simp only [List.mem_cons, hd, false_or] at hx
        rcases hx with same | mem
        · left
          simp only [setVal, hd, ↓reduceIte, same]
        · right
          exact mem

end SetValsHelpers

/-- The pre-result store after a call clobbers caller-saved locations. -/
@[expose]
public def callBase {L : Type} {width : Nat} (setting : Setting L width) (state : State L width) :
    L → Word width := fun l =>
  if setting.clobbered l then setting.junk (state.calls + 1) l else state.vals l

/-- External environment agreement between source and target settings. This is proof-only
evidence. -/
public structure LiveStepSettings {M : Type} {width : Nat} (src : Setting Nat width)
    (dst : Setting M width) : Prop where
  /-- both settings use the same oracle -/
  oracle : dst.oracle = src.oracle
  /-- both settings use the same syscall interface -/
  syscalls : dst.syscalls = src.syscalls
  /-- both settings give the same meaning to calls -/
  calls : dst.calls = src.calls
  /-- both settings place the frame data block at the same address -/
  dataAddr : dst.dataAddr = src.dataAddr

/-- Any setting agrees with itself on external environment fields. -/
public theorem LiveStepSettings.refl {width : Nat} (setting : Setting Nat width) :
    LiveStepSettings setting setting :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- How both program counters moved across a matched instruction step. This is proof-only
evidence. -/
public inductive PcStepMode {M : Type} (flab : Nat → Nat) (code : List (Instr Nat))
    (code' : List (Instr M)) (pc pc' : Nat) (instr : Instr Nat) (nextPc nextPc' : Nat) : Prop where
  /-- both executions fell through by one instruction on a fallthrough instruction -/
  |
  fallthrough (oldPc : nextPc = pc + 1) (newPc : nextPc' = pc' + 1)
    (falls : fallsThrough instr = true)
  /-- both executions jumped to corresponding labels `l` and `flab l` -/
  |
  jumped (l : Nat) (target : jumpTarget instr = some l) (old : findLabel code l = some nextPc)
    (new : findLabel code' (flab l) = some nextPc')

/-- Data bundle for one relational step between `code` over `Nat` and `code'` over `M`. This is
data. -/
public structure LiveRelCtx (M : Type) [DecidableEq M] (width : Nat) where
  /-- slot-to-location renaming -/
  loc : Nat → M
  /-- label renaming -/
  flab : Nat → Nat
  /-- source execution setting -/
  src : Setting Nat width
  /-- target execution setting -/
  dst : Setting M width
  /-- source instruction sequence -/
  code : List (Instr Nat)
  /-- target instruction sequence -/
  code' : List (Instr M)
  /-- source state before the step -/
  old : State Nat width
  /-- target state before the step -/
  new : State M width
  /-- source instruction at `old.pc` -/
  instr : Instr Nat
  /-- post-step slot set on which valuations must agree through `loc` -/
  outVals : Nat → Prop

/-- Preconditions for `LiveRelCtx.step_kept`. This is proof-only evidence. -/
public structure LiveRelPre {M : Type} [DecidableEq M] {width : Nat} (c : LiveRelCtx M width) :
    Prop where
  /-- settings agree on oracle, syscalls, calls, and frame data address -/
  settings : LiveStepSettings c.src c.dst
  /-- both states have identical memory -/
  mem : c.new.mem = c.old.mem
  /-- both states have identical external world state -/
  world : c.new.world = c.old.world
  /-- both states have identical accumulated cost -/
  cost : c.new.cost = c.old.cost
  /-- both states have identical call counts -/
  calls : c.new.calls = c.old.calls
  /-- `c.instr` sits at `c.old.pc` in `c.code` -/
  atOld : c.code[c.old.pc]? = some c.instr
  /-- the renamed instruction sits at `c.new.pc` in `c.code'` -/
  atNew : c.code'[c.new.pc]? = some (mapInstrLabels c.flab (renameInstr c.loc c.instr))
  /-- every slot read by `c.instr` has its word at its renamed location -/
  reads : ∀ x ∈ usesOf c.instr, c.new.vals (c.loc x) = c.old.vals x
  /-- every jump target label of `c.instr` found in `c.code` resolves under `c.flab` in `c.code'` -/
  labels :
    ∀ l p,
      jumpTarget c.instr = some l →
        findLabel c.code l = some p → ∃ p', findLabel c.code' (c.flab l) = some p'
  /-- non-defining instructions preserve agreement on `c.outVals` -/
  noDefOk : defsOf c.instr = [] → ∀ x, c.outVals x → c.new.vals (c.loc x) = c.old.vals x
  /-- single-slot definitions avoid clobbering other slots in `c.outVals` -/
  singleDefOk :
    ∀ d,
      defsOf c.instr = [d] →
        ∀ x,
          c.outVals x →
            x ≠ d →
            c.new.vals (c.loc x) = c.old.vals x ∧ (c.loc x ≠ c.loc d ∨ c.instr = .mov d (.loc x))
  /-- call result writes preserve agreement on `c.outVals` -/
  callOk :
    ∀ sym args dsts cCall,
      c.instr = .call sym args dsts cCall →
        ∀ v1 v2 rs,
          setVals (callBase c.src c.old) dsts rs = some v1 →
            setVals (callBase c.dst c.new) (dsts.map c.loc) rs = some v2 →
            ∀ x, c.outVals x → v2 (c.loc x) = v1 x

/-- Post-step agreement produced by `LiveRelCtx.step_kept` when both executions keep running. This
is proof-only evidence. -/
public structure LiveRunOut {M : Type} [DecidableEq M] {width : Nat} (c : LiveRelCtx M width)
    (old1 : State Nat width) (new1 : State M width) : Prop where
  /-- target execution steps to `new1` -/
  stepped : step c.dst c.code' c.new = some (.running new1)
  /-- memories remain equal -/
  mem : new1.mem = old1.mem
  /-- world states remain equal -/
  world : new1.world = old1.world
  /-- costs remain equal -/
  cost : new1.cost = old1.cost
  /-- call counts remain equal -/
  calls : new1.calls = old1.calls
  /-- post-step valuations agree on `c.outVals` through `c.loc` -/
  vals : ∀ x, c.outVals x → new1.vals (c.loc x) = old1.vals x
  /-- both program counters either fell through by 1 or jumped to matching labels -/
  pcMode : PcStepMode c.flab c.code c.code' c.old.pc c.new.pc c.instr old1.pc new1.pc

/-- Combined outcome of `LiveRelCtx.step_kept` matching a source configuration `cfg`. -/
@[expose]
public def LiveKeptOut {M : Type} [DecidableEq M] {width : Nat} (c : LiveRelCtx M width) :
    Config Nat width → Prop
  | .returned out => step c.dst c.code' c.new = some (.returned out)
  | .running old1 => ∃ new1, LiveRunOut c old1 new1

section LiveRelStep

-- target location type
variable {M : Type} [DecidableEq M]
-- word width in bits
variable {width : Nat}
-- relational step context
variable {c : LiveRelCtx M width}

/-- The post-step source program counter in a `LiveRunOut` is a successor of `c.instr`. -/
public theorem LiveRunOut.succ {old1 : State Nat width} {new1 : State M width}
    (out : LiveRunOut c old1 new1) : old1.pc ∈ successors c.code c.old.pc c.instr := by
  cases out.pcMode with
  | fallthrough hpc _ hfalls =>
    rw [hpc]
    cases hI : c.instr <;> rw [hI] at hfalls <;> simp_all [fallsThrough, successors]
  | jumped l ht hf _ => cases hI : c.instr <;> rw [hI] at ht <;> cases ht <;> simp [successors, hf]

/-- Transport post-step valuation agreement on `liveAfter` to `liveAt live old1.pc`. -/
public theorem LiveRunOut.vals_liveAt {old1 : State Nat width} {new1 : State M width}
    {live : List (List Nat)} (out : LiveRunOut c old1 new1)
    (hOut : c.outVals = fun x => x ∈ liveAfter c.code live c.old.pc c.instr) :
    ∀ x ∈ liveAt live old1.pc, new1.vals (c.loc x) = old1.vals x := fun x hx =>
  out.vals x
    (by
      rw [hOut]
      exact liveAt_succ_sub out.succ x hx)

/-- Reconstruct full state equality up to `pc` and `vals` from a `LiveRunOut`. -/
public theorem LiveRunOut.eq_with_pc_vals {old1 : State Nat width} {new1 : State Nat width}
    {c : LiveRelCtx Nat width} (out : LiveRunOut c old1 new1) :
    new1 =
      { old1 with
        pc := new1.pc, vals := new1.vals } := by
  cases new1
  have hm := out.mem
  have hw := out.world
  have hc := out.cost
  have hca := out.calls
  simp only [State.mk.injEq, true_and]
  exact ⟨hm, hw, hc, hca⟩

/-- Evaluate an operand whose slots belong to `usesOf c.instr` identically on both sides. -/
private theorem LiveRelPre.evalOp (pre : LiveRelPre c) {op : Operand Nat}
    (sub : ∀ x ∈ operandLocs op, x ∈ usesOf c.instr) :
    Operand.eval c.new.vals (renameOperand c.loc op) = Operand.eval c.old.vals op :=
  eval_rename fun x hx => pre.reads x (sub x hx)

/-- Evaluate an operand list whose slots belong to `usesOf c.instr` identically on both sides. -/
private theorem LiveRelPre.evalOps (pre : LiveRelPre c) {ops : List (Operand Nat)}
    (sub : ∀ x ∈ ops.flatMap operandLocs, x ∈ usesOf c.instr) :
    Operand.evalList c.new.vals (ops.map (renameOperand c.loc)) = Operand.evalList c.old.vals ops :=
  evalList_rename fun x hx => pre.reads x (sub x hx)

/-- Single-slot definition agreement helper for `LiveRelCtx.step_kept`. -/
private theorem LiveRelPre.valsSet1 (pre : LiveRelPre c) {d : Nat} (hd : defsOf c.instr = [d])
    (val : Word width) (hMov : ∀ y, c.instr = .mov d (.loc y) → val = c.old.vals y) :
    ∀ x, c.outVals x → setVal c.new.vals (c.loc d) val (c.loc x) = setVal c.old.vals d val x := by
  intro x hx
  by_cases hxd : x = d
  · subst hxd
    simp [setVal]
  · obtain ⟨hEq, hNe⟩ := pre.singleDefOk d hd x hx hxd
    simp only [setVal, hxd, ↓reduceIte]
    split
    · rename_i hLocEq
      exact hMov x (hNe.resolve_left fun hne => hne hLocEq)
    · exact hEq

/-- Build a fallthrough `LiveKeptOut` for a single-slot defining instruction. -/
private theorem LiveRelPre.finishSet1 (pre : LiveRelPre c) {d : Nat} {val : Word width}
    (hd : defsOf c.instr = [d] ∧ fallsThrough c.instr = true)
    (hNew : step c.dst c.code' c.new = some (c.new.next (setVal c.new.vals (c.loc d) val)))
    (hMov : ∀ y, c.instr = .mov d (.loc y) → val = c.old.vals y) :
    LiveKeptOut c (c.old.next (setVal c.old.vals d val)) :=
  ⟨_, hNew, pre.mem, pre.world, pre.cost, pre.calls, pre.valsSet1 hd.1 val hMov,
    .fallthrough rfl rfl hd.2⟩

/-- Jump preconditions bundled for `LiveRelPre.finishJump`. This is proof-only evidence. -/
private structure JumpFinishOk (c : LiveRelCtx M width) (l : Nat) (cfg : Config Nat width) :
    Prop where
  /-- `c.instr` targets label `l` -/
  target : jumpTarget c.instr = some l
  /-- `c.instr` defines no slots -/
  nodefs : defsOf c.instr = []
  /-- the source jump succeeds to `cfg` -/
  oldJump : c.old.jump c.code l = some cfg
  /-- the target step evaluates the matching jump -/
  newJump : step c.dst c.code' c.new = c.new.jump c.code' (c.flab l)

/-- Jump helper for `LiveRelCtx.step_kept`. -/
private theorem LiveRelPre.finishJump (pre : LiveRelPre c) {l : Nat} {cfg : Config Nat width}
    (ok : JumpFinishOk c l cfg) : LiveKeptOut c cfg := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ok.oldJump
  obtain ⟨p', hp'⟩ := pre.labels l p ok.target hp
  refine
    ⟨{ c.new with pc := p' }, by simp only [ok.newJump, State.jump, hp', Option.map_some], pre.mem,
      pre.world, pre.cost, pre.calls, pre.noDefOk ok.nodefs, .jumped l ok.target hp hp'⟩

/-- Conditional-branch preconditions bundled for `LiveRelPre.finishBranch`. This is proof-only
evidence. -/
private structure BranchFinishOk (c : LiveRelCtx M width) (P : Prop) [Decidable P] (l : Nat)
    (cfg : Config Nat width) : Prop where
  /-- `c.instr` targets label `l` -/
  target : jumpTarget c.instr = some l
  /-- `c.instr` defines no slots -/
  nodefs : defsOf c.instr = []
  /-- `c.instr` can fall through when `P` is false -/
  falls : fallsThrough c.instr = true
  /-- source conditional branch expression evaluates to `cfg` -/
  oldBranch : (if P then c.old.jump c.code l else some (c.old.next c.old.vals)) = some cfg
  /-- target step evaluates to the matching conditional branch expression -/
  newBranch :
    step c.dst c.code' c.new =
      if P then c.new.jump c.code' (c.flab l) else some (c.new.next c.new.vals)

/-- Conditional branch helper unifying `jnz` and `jcmp` in `LiveRelCtx.step_kept`. -/
private theorem LiveRelPre.finishBranch (pre : LiveRelPre c) {P : Prop} [Decidable P] {l : Nat}
    {cfg : Config Nat width} (ok : BranchFinishOk c P l cfg) : LiveKeptOut c cfg := by
  have hOld := ok.oldBranch
  have hNew := ok.newBranch
  by_cases hc : P
  · rw [ite_eq_left hc] at hOld hNew
    exact pre.finishJump ⟨ok.target, ok.nodefs, hOld, hNew⟩
  · rw [ite_eq_right hc] at hOld hNew
    cases hOld
    exact
      ⟨_, hNew, pre.mem, pre.world, pre.cost, pre.calls, pre.noDefOk ok.nodefs,
        .fallthrough rfl rfl ok.falls⟩

/-- Single-step relational simulation for pure register instructions (`mov`, `bin`, `frameAddr`). -/
private theorem LiveRelCtx.step_kept_arith (c : LiveRelCtx M width) (pre : LiveRelPre c)
    {cfg : Config Nat width} (hstep : step c.src c.code c.old = some cfg)
    (hKind :
      match c.instr with
      | .mov .. | .bin .. | .frameAddr .. => True
      | _ => False) :
    LiveKeptOut c cfg := by
  have hi := pre.atOld
  have hj := pre.atNew
  cases hI : c.instr with
  | mov d src =>
    rw [hI] at hi hj
    rw [step_mov c.src hi] at hstep
    cases hstep
    exact
      pre.finishSet1 (by simp [hI, defsOf, fallsThrough])
        (by rw [step_mov c.dst hj, pre.evalOp fun _ hx => by simp [hI, usesOf, hx]]) fun y hm => by
        have := hI.symm.trans hm
        cases this
        rfl
  | bin d op lhs rhs =>
    rw [hI] at hi hj
    rw [step_bin c.src hi] at hstep
    cases hstep
    exact
      pre.finishSet1 (by simp [hI, defsOf, fallsThrough])
        (by
          rw [step_bin c.dst hj, pre.evalOp fun _ hx => by simp [hI, usesOf, hx],
            pre.evalOp fun _ hx => by simp [hI, usesOf, hx]])
        (by simp [hI])
  | frameAddr d off =>
    rw [hI] at hi hj
    rw [step_frameAddr c.src hi] at hstep
    cases hstep
    exact
      pre.finishSet1 (by simp [hI, defsOf, fallsThrough])
        (by rw [step_frameAddr c.dst hj, pre.settings.dataAddr]) (by simp [hI])
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- Single-step relational simulation for memory instructions (`load`, `loadIdx`, `store`,
`storeIdx`). -/
private theorem LiveRelCtx.step_kept_mem (c : LiveRelCtx M width) (pre : LiveRelPre c)
    {cfg : Config Nat width} (hstep : step c.src c.code c.old = some cfg)
    (hKind :
      match c.instr with
      | .load .. | .loadIdx .. | .store .. | .storeIdx .. => True
      | _ => False) :
    LiveKeptOut c cfg := by
  have hi := pre.atOld
  have hj := pre.atNew
  cases hI : c.instr with
  | load d w addr off
  | loadIdx d w base idx sc off =>
    rw [hI] at hi hj
    first
    | ( rw [step_load c.src hi] at hstep
        have hNew := step_load c.dst hj
        rw [pre.evalOp fun _ hx => by simp [hI, usesOf, hx], pre.mem] at hNew)
    | ( rw [step_loadIdx c.src hi] at hstep
        have hNew := step_loadIdx c.dst hj
        rw [pre.evalOp fun _ hx => by simp [hI, usesOf, hx],
          pre.evalOp fun _ hx => by simp [hI, usesOf, hx], pre.mem] at hNew)
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    rw [hv, Option.map_some] at hNew
    exact pre.finishSet1 (by simp [hI, defsOf, fallsThrough]) hNew (by simp [hI])
  | store w addr off src
  | storeIdx w base idx sc off src =>
    rw [hI] at hi hj
    first
    | ( rw [step_store c.src hi] at hstep
        have hNew := step_store c.dst hj
        rw [pre.evalOp fun _ hx => by simp [hI, usesOf, hx],
          pre.evalOp fun _ hx => by simp [hI, usesOf, hx], pre.mem] at hNew)
    | ( rw [step_storeIdx c.src hi] at hstep
        have hNew := step_storeIdx c.dst hj
        rw [pre.evalOp fun _ hx => by simp [hI, usesOf, hx],
          pre.evalOp fun _ hx => by simp [hI, usesOf, hx],
          pre.evalOp fun _ hx => by simp [hI, usesOf, hx], pre.mem] at hNew)
    obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp hstep
    rw [hm, Option.map_some] at hNew
    exact
      ⟨_, hNew, rfl, pre.world, pre.cost, pre.calls, pre.noDefOk (by simp [hI, defsOf]),
        .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- Single-step relational simulation for `call` and `syscall`. -/
private theorem LiveRelCtx.step_kept_call (c : LiveRelCtx M width) (pre : LiveRelPre c)
    {cfg : Config Nat width} (hstep : step c.src c.code c.old = some cfg)
    (hKind :
      match c.instr with
      | .call .. | .syscall .. => True
      | _ => False) :
    LiveKeptOut c cfg := by
  have hi := pre.atOld
  have hj := pre.atNew
  cases hI : c.instr with
  | call sym args dsts cCall =>
    rw [hI] at hi hj
    rw [step_call c.src hi] at hstep
    obtain ⟨out, hout, hset⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v1, hv1, rfl⟩ := Option.map_eq_some_iff.mp hset
    obtain ⟨v2, hv2⟩ :=
      setVals_isSome (callBase c.dst c.new) (dsts.map c.loc) out.results
        (by simp [setVals_length hv1])
    have hNew := step_call c.dst hj
    rw [pre.evalOps fun _ hx => by simpa [hI, usesOf] using hx, pre.settings.calls, pre.world,
      pre.mem, hout, Option.bind_some] at hNew
    change step c.dst c.code' c.new = (setVals (callBase c.dst c.new) _ _).map _ at hNew
    rw [hv2, Option.map_some] at hNew
    exact
      ⟨_, hNew, rfl, rfl, pre.cost, congrArg (· + 1) pre.calls,
        pre.callOk sym args dsts cCall hI v1 v2 out.results hv1 hv2,
        .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩
  | syscall args d =>
    rw [hI] at hi hj
    rw [step_syscall c.src hi] at hstep
    obtain ⟨out, hout, hset⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v1, hv1, rfl⟩ := Option.map_eq_some_iff.mp hset
    obtain ⟨val, hres, rfl⟩ := setVals_single hv1
    have hNew := step_syscall c.dst hj
    rw [pre.evalOps fun _ hx => by simpa [hI, usesOf] using hx, pre.settings.syscalls,
      pre.settings.oracle, pre.world, pre.mem, hout, Option.bind_some, hres] at hNew
    simp only [setVals, Option.map_some] at hNew
    exact
      ⟨_, hNew, rfl, rfl, pre.cost, congrArg (· + 1) pre.calls,
        pre.valsSet1 (by simp [hI, defsOf]) _ (by simp [hI]),
        .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- Single-step relational simulation for control flow, labels, ticks, and returns. -/
private theorem LiveRelCtx.step_kept_ctl (c : LiveRelCtx M width) (pre : LiveRelPre c)
    {cfg : Config Nat width} (hstep : step c.src c.code c.old = some cfg)
    (hKind :
      match c.instr with
      | .label _ | .tick _ | .jmp _ | .jnz .. | .jcmp .. | .ret _ => True
      | _ => False) :
    LiveKeptOut c cfg := by
  have hi := pre.atOld
  have hj := pre.atNew
  cases hI : c.instr with
  | label _ =>
    rw [hI] at hi hj
    rw [step_label c.src hi] at hstep
    cases hstep
    exact
      ⟨_, step_label c.dst hj, pre.mem, pre.world, pre.cost, pre.calls,
        pre.noDefOk (by simp [hI, defsOf]), .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩
  | tick _ =>
    rw [hI] at hi hj
    rw [step_tick c.src hi] at hstep
    cases hstep
    exact
      ⟨_, step_tick c.dst hj, pre.mem, pre.world, congrArg (· + _) pre.cost, pre.calls,
        pre.noDefOk (by simp [hI, defsOf]), .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩
  | jmp l =>
    rw [hI] at hi hj
    rw [step_jmp c.src hi] at hstep
    exact pre.finishJump ⟨by simp [hI, jumpTarget], by simp [hI, defsOf], hstep, step_jmp c.dst hj⟩
  | jnz cond l =>
    rw [hI] at hi hj
    rw [step_jnz c.src hi] at hstep
    have hNew := step_jnz c.dst hj
    rw [pre.evalOp fun _ hx => by simp [hI, usesOf, hx]] at hNew
    exact
      pre.finishBranch
        ⟨by simp [hI, jumpTarget], by simp [hI, defsOf], by simp [hI, fallsThrough], hstep, hNew⟩
  | jcmp cmp lhs rhs l =>
    rw [hI] at hi hj
    rw [step_jcmp c.src hi] at hstep
    have hNew := step_jcmp c.dst hj
    rw [pre.evalOp fun _ hx => by simp [hI, usesOf, hx],
      pre.evalOp fun _ hx => by simp [hI, usesOf, hx]] at hNew
    exact
      pre.finishBranch
        ⟨by simp [hI, jumpTarget], by simp [hI, defsOf], by simp [hI, fallsThrough], hstep, hNew⟩
  | ret vals =>
    rw [hI] at hi hj
    rw [step_ret c.src hi] at hstep
    cases hstep
    have hNew := step_ret c.dst hj
    rw [pre.evalOps fun _ hx => by simpa [hI, usesOf] using hx, pre.mem, pre.world,
      pre.cost] at hNew
    exact hNew
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- Unified single-step relational simulation for any kept instruction under slot renaming `c.loc`
and label renaming `c.flab`. -/
public theorem LiveRelCtx.step_kept (c : LiveRelCtx M width) (pre : LiveRelPre c)
    {cfg : Config Nat width} (hstep : step c.src c.code c.old = some cfg) : LiveKeptOut c cfg := by
  cases hI : c.instr
  case mov | bin | frameAddr =>
    exact
      c.step_kept_arith pre hstep
        (by
          rw [hI]
          trivial)
  case load | loadIdx | store | storeIdx =>
    exact
      c.step_kept_mem pre hstep
        (by
          rw [hI]
          trivial)
  case call | syscall =>
    exact
      c.step_kept_call pre hstep
        (by
          rw [hI]
          trivial)
  case label | tick | jmp | jnz | jcmp | ret =>
    exact
      c.step_kept_ctl pre hstep
        (by
          rw [hI]
          trivial)

end LiveRelStep

/-- Data bundle for an identity-renaming relational step over `Nat`. This is data. -/
public structure LiveIdCtx (width : Nat) where
  /-- label renaming -/
  flab : Nat → Nat
  /-- shared execution setting -/
  setting : Setting Nat width
  /-- source instruction sequence -/
  code : List (Instr Nat)
  /-- target instruction sequence -/
  code' : List (Instr Nat)
  /-- source state before the step -/
  old : State Nat width
  /-- target state before the step -/
  new : State Nat width
  /-- instruction at `old.pc` -/
  instr : Instr Nat
  /-- post-step slot predicate -/
  outVals : Nat → Prop

/-- Convert a `LiveIdCtx` into a polymorphic `LiveRelCtx Nat`. -/
@[expose]
public def LiveIdCtx.toRel {width : Nat} (c : LiveIdCtx width) : LiveRelCtx Nat width :=
  { loc := id, flab := c.flab, src := c.setting, dst := c.setting, code := c.code, code' := c.code',
    old := c.old, new := c.new, instr := c.instr, outVals := c.outVals }

/-- Preconditions for an identity-renaming relational step sharing a single `Setting Nat width`.
This is proof-only evidence. -/
public structure LiveIdPre {width : Nat} (c : LiveIdCtx width) : Prop where
  /-- both states have identical memory -/
  mem : c.new.mem = c.old.mem
  /-- both states have identical external world state -/
  world : c.new.world = c.old.world
  /-- both states have identical accumulated cost -/
  cost : c.new.cost = c.old.cost
  /-- both states have identical call counts -/
  calls : c.new.calls = c.old.calls
  /-- `c.instr` sits at `c.old.pc` in `c.code` -/
  atOld : c.code[c.old.pc]? = some c.instr
  /-- the label-renamed instruction sits at `c.new.pc` in `c.code'` -/
  atNew : c.code'[c.new.pc]? = some (mapInstrLabels c.flab c.instr)
  /-- both states agree on every slot read by `c.instr` -/
  reads : ∀ x ∈ usesOf c.instr, c.new.vals x = c.old.vals x
  /-- every jump target label of `c.instr` found in `c.code` resolves under `c.flab` in `c.code'` -/
  labels :
    ∀ l p,
      jumpTarget c.instr = some l →
        findLabel c.code l = some p → ∃ p', findLabel c.code' (c.flab l) = some p'
  /-- every slot in `c.outVals` is either defined by `c.instr` or already equal before the step -/
  closed : ∀ x, c.outVals x → x ∈ defsOf c.instr ∨ c.new.vals x = c.old.vals x

/-- Build `LiveRelPre` from `LiveIdPre` for identity slot renaming and a shared setting. -/
public theorem LiveIdPre.toRelPre {width : Nat} {c : LiveIdCtx width} (pre : LiveIdPre c) :
    LiveRelPre c.toRel :=
  { settings := .refl c.setting
    mem := pre.mem
    world := pre.world
    cost := pre.cost
    calls := pre.calls
    atOld := pre.atOld
    atNew := by simpa [LiveIdCtx.toRel, renameInstr_id] using pre.atNew
    reads := pre.reads
    labels := pre.labels
    noDefOk := fun hnd x hx =>
      (pre.closed x hx).resolve_left
        (by
          dsimp only [LiveIdCtx.toRel] at hnd
          simp [hnd])
    singleDefOk := fun d hd x hx hne =>
      ⟨(pre.closed x hx).resolve_left
          (by
            dsimp only [LiveIdCtx.toRel] at hd
            simp [hd, hne]),
        .inl hne⟩
    callOk := fun sym args dsts cCall hI v1 v2 rs hv1 hv2 x hx => by
      simp only [LiveIdCtx.toRel, List.map_id] at hv2
      refine setVals_agree hv1 hv2 x ?_
      rcases pre.closed x hx with hd | heq
      · dsimp only [LiveIdCtx.toRel] at hI
        rw [hI] at hd
        exact .inr hd
      · exact
          .inl
            (by
              simp only [LiveIdCtx.toRel, callBase, pre.calls, heq]
              rfl) }

/-- Single-step relational simulation for identity slot renaming over `Nat`. -/
public theorem LiveIdCtx.step_kept {width : Nat} (c : LiveIdCtx width) (pre : LiveIdPre c)
    {cfg : Config Nat width} (hstep : step c.setting c.code c.old = some cfg) :
    LiveKeptOut c.toRel cfg :=
  c.toRel.step_kept pre.toRelPre hstep

end Millipede.Backend.Opt
