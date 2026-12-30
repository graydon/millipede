module

public import Millipede.Compile.LinSem
public import Millipede.Compile.LinTicks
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

Shared simulation frameworks live in the second half of this module. `FactMap` packages shared
association-list lookup, slot-update, and fact-insertion lemmas. `BlockDomain` and
`ValBlockDomain` lift straight-line basic-block passes that reset at labels across `runSteps`,
discharging unchanged, resetting, and kill-only instructions via `BlockStep`. `CfgSim` lifts
zero-or-more-step relational simulations across `runSteps`, `DataflowSim` specializes lockstep
same-state equality to a per-state invariant, `CfgFactDomain` with `CfgFactPass` and
`keeps_of_cfgFact` factors validated per-PC CFG dataflow and liveness simulations, and
`LoopSimCtx` with `StrongAt` factors strong-induction loop-transform simulations. `LiveRelCtx`
with `LiveKeptOut.toStepOne`, `LiveKeptOut.toStep`, and `LiveRelCtx.step_id` discharges
single-step relational simulation over all Lin instructions under slot and label renamings, and
`ZeroChargeEdge` with `ranked_of_edges` and `scaled_add_lt` supports scaled `Lin.Ranked`
preservation.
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
  unfold Pass.apply
  cases h : pass.result fn with
  | error => exact Keeps.refl _ _
  | ok code =>
    simp only [Pass.result, bind, Except.bind, pure, Except.pure] at h
    cases hc : pass.check fn (pass.run fn) <;> simp only [hc, reduceCtorEq] at h
    split at h <;> simp only [reduceCtorEq, Except.ok.injEq] at h
    subst h
    cases ht : pass.trust with
    | proved sound => exact sound fn
    | validated _ sound => exact sound fn _ (by simpa [Pass.check, ht] using hc)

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
  obtain ⟨state, hentry, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨cfg, hcfg, hleave⟩ := Option.map_eq_some_iff.mp hrun
  have hpc : state.pc = 0 := by
    obtain ⟨_, -, hm⟩ := Option.bind_eq_some_iff.mp hentry
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm
    rfl
  cases cfg with
  | running _ => cases hleave
  | returned out' =>
    obtain ⟨steps', hrun'⟩ := h setting state steps out' hpc hcfg
    exact
      ⟨⟨steps', by
          simp [Fn.run,
            show Fn.entry setting (withCode fn code') call.args call.mem call.world = some state
                from hentry,
            hrun', hleave]⟩,
        hres⟩

/-- A specialization of `keeps_of_runSteps` when `code'` preserves `runSteps` in the same number
of steps. -/
private theorem keeps_of_runSteps_eq {width : Nat} {fn : Fn Nat} {code' : List (Instr Nat)}
    (h :
      ∀ (setting : Setting Nat width) (state : State Nat width) (steps : Nat)
        (cfg : Config Nat width),
        state.pc = 0 →
          runSteps setting fn.code steps (.running state) = some cfg →
          runSteps setting code' steps (.running state) = some cfg) :
    Keeps width fn (withCode fn code') :=
  keeps_of_runSteps fun setting state steps out hpc hrun =>
    ⟨steps, h setting state steps (.returned out) hpc hrun⟩

/-! ## Association-list fact maps and slot-update lemmas -/

namespace FactMap

/-- Look up the first value for key `key` in an association list. -/
@[expose]
public def lookup {α β : Type} [BEq α] (entries : List (α × β)) (key : α) : Option β :=
  (entries.find? (·.1 == key)).map (·.2)

/-- A key-value pair returned by `lookup` belongs to the association list. -/
public theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {entries : List (α × β)} {key : α} :
    ∀ {val : β}, lookup entries key = some val → (key, val) ∈ entries := by
  intro val h
  obtain ⟨entry, hfind, hv⟩ := Option.map_eq_some_iff.mp h
  cases entry
  subst hv
  simpa [show _ = key by simpa using List.find?_some hfind] using List.mem_of_find?_eq_some hfind

/-- Updating slot `dst` leaves every other slot's value unchanged. -/
public theorem setVal_ne {L : Type} [DecidableEq L] {width : Nat} (vals : L → Word width)
    {dst slot : L} (val : Word width) : slot ≠ dst → setVal vals dst val slot = vals slot :=
  fun hne => ite_eq_right hne

/-- Writing a slot's current word back to itself leaves the valuation unchanged. -/
public theorem setVal_self {L : Type} [DecidableEq L] {width : Nat} (vals : L → Word width)
    (dst : L) : setVal vals dst (vals dst) = vals :=
  funext fun k => by
    simp only [setVal]
    split <;> simp_all

/-- Updating slot `dst` leaves any operand distinct from `.loc dst` unchanged. -/
public theorem eval_setVal_ne {L : Type} [DecidableEq L] {width : Nat} (vals : L → Word width)
    {dst : L} (val : Word width) :
    ∀ {op : Operand L}, op ≠ .loc dst → Operand.eval (setVal vals dst val) op = Operand.eval vals op
  | .imm _, _ => rfl
  | .loc s, hne => setVal_ne vals val fun h => hne (by rw [h])

/-- Prepending a valid fact preserves a per-element invariant. -/
public theorem hold_cons {α : Type} {P : α → Prop} {head : α} {tail : List α} (hHead : P head) :
    (∀ x ∈ tail, P x) → ∀ x ∈ head :: tail, P x := fun hTail x hx =>
  (List.mem_cons.mp hx).elim (fun h => by rwa [h]) (hTail x)

/-- Prepending a valid fact and truncating with `List.take` preserves a per-element invariant. -/
public theorem hold_cons_take {α : Type} {P : α → Prop} {head : α} {tail : List α} {limit : Nat}
    (hHead : P head) : (∀ x ∈ tail, P x) → ∀ x ∈ (head :: tail).take limit, P x := fun hTail x hx =>
  hold_cons hHead hTail x (List.mem_of_mem_take hx)

/-- Conditionally prepending a valid fact preserves a per-element invariant. -/
public theorem hold_pushIf {α : Type} {P : α → Prop} {cond : Bool} {head : α} {tail : List α}
    (hHead : cond = true → P head) :
    (∀ x ∈ tail, P x) → ∀ x ∈ (if cond then head :: tail else tail), P x := by
  intro hTail x hx
  cases hc : cond <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx
  · exact hTail x hx
  · exact hold_cons (hHead hc) hTail x hx

end FactMap

/-! ## Straight-line block-domain functor -/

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

/-- Indexing into `forwardRewrite` yields the rewritten instruction for the state at `pc`. -/
private theorem forwardRewrite_get {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ) :
    ∀ (s : σ) (code : List (Instr Nat)) (pc : Nat) {instr : Instr Nat},
      code[pc]? = some instr →
        (forwardRewrite stepInstr s code)[pc]? =
          some (stepInstr (forwardStateAt stepInstr s code pc) instr).1
  | _, [], _, _, h => by simp at h
  | s, _ :: _, 0, _, h => by
    cases h
    rfl
  | s, hd :: rest, pc + 1, _, h => forwardRewrite_get stepInstr (stepInstr s hd).2 rest pc h

/-- When `stepInstr` preserves `labelOf`, `forwardRewrite` preserves the label sequence. -/
public theorem forwardRewrite_labels {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ)
    (hlab : ∀ s instr, labelOf (stepInstr s instr).1 = labelOf instr) (s : σ)
    (code : List (Instr Nat)) :
    (forwardRewrite stepInstr s code).map labelOf = code.map labelOf := by
  induction code generalizing s <;> simp_all [forwardRewrite]

/-- Advancing `pc` by one steps `forwardStateAt` by `stepInstr`. -/
private theorem forwardStateAt_succ {σ : Type} (stepInstr : σ → Instr Nat → Instr Nat × σ) :
    ∀ (s : σ) (code : List (Instr Nat)) (pc : Nat) {instr : Instr Nat},
      code[pc]? = some instr →
        forwardStateAt stepInstr s code (pc + 1) =
          (stepInstr (forwardStateAt stepInstr s code pc) instr).2
  | _, [], _, _, h => by simp at h
  | s, _ :: rest, 0, _, h => by
    cases h
    cases rest <;> rfl
  | s, hd :: rest, pc + 1, _, h => forwardStateAt_succ stepInstr (stepInstr s hd).2 rest pc h

/-- A straight-line basic-block optimization domain over analysis state `σ`. This is a mix:
`empty`, `stepInstr`, and `Hold` are data, while the remaining fields are proofs. -/
public structure BlockDomain (width : Nat) (σ : Type) where
  /-- initial analysis state at block entry and after every label -/
  empty : σ
  /-- instruction rewriter and state transfer function -/
  stepInstr : σ → Instr Nat → Instr Nat × σ
  /-- state invariant tracked across basic blocks -/
  Hold : Setting Nat width → State Nat width → σ → Prop
  /-- the empty state holds at every machine state -/
  holdEmpty : ∀ setting st, Hold setting st empty
  /-- `stepInstr` preserves `labelOf` on every instruction -/
  labelOf_step : ∀ s instr, labelOf (stepInstr s instr).1 = labelOf instr
  /-- labels keep their label and reset the analysis state to `empty` -/
  labelReset : ∀ s l, stepInstr s (.label l) = (.label l, empty)

/-- The code produced by running a `BlockDomain` forward from `dom.empty`. -/
@[expose]
public def BlockDomain.rewrite {width : Nat} {σ : Type} (dom : BlockDomain width σ)
    (code : List (Instr Nat)) : List (Instr Nat) :=
  forwardRewrite dom.stepInstr dom.empty code

/-- `BlockDomain.rewrite` resolves every label to the same index as `code`. -/
public theorem BlockDomain.findLabel_rewrite {width : Nat} {σ : Type} (dom : BlockDomain width σ)
    (code : List (Instr Nat)) (l : Nat) : findLabel (dom.rewrite code) l = findLabel code l :=
  findLabel_congr (forwardRewrite_labels dom.stepInstr dom.labelOf_step dom.empty code) l

/-- Single-step context for proving a `BlockDomain` step sound. This is a mix: `setting`, `code`,
`state`, `abs`, and `instr` are data, while `hold`, `atOld`, and `atNew` are proofs. -/
public structure BlockStep {width : Nat} {σ : Type} (dom : BlockDomain width σ) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- original instruction sequence -/
  code : List (Instr Nat)
  /-- machine state before the step -/
  state : State Nat width
  /-- analysis state before the instruction -/
  abs : σ
  /-- instruction at `state.pc` -/
  instr : Instr Nat
  /-- `abs` holds at `state` -/
  hold : dom.Hold setting state abs
  /-- `instr` sits at `state.pc` in `code` -/
  atOld : code[state.pc]? = some instr
  /-- the rewritten instruction sits at `state.pc` in `dom.rewrite code` -/
  atNew : (dom.rewrite code)[state.pc]? = some (dom.stepInstr abs instr).1

/-- Lockstep step-and-invariant preservation goal for a `BlockStep`. -/
@[expose]
public def BlockStep.Preserves {width : Nat} {σ : Type} {dom : BlockDomain width σ}
    (bs : BlockStep dom) : Prop :=
  step bs.setting (dom.rewrite bs.code) bs.state = step bs.setting bs.code bs.state ∧
    ∀ next,
      step bs.setting bs.code bs.state = some (.running next) →
        (∃ l, bs.code[next.pc]? = some (.label l)) ∨
          (next.pc = bs.state.pc + 1 ∧ dom.Hold bs.setting next (dom.stepInstr bs.abs bs.instr).2)

/-- Applying `dom.stepInstr` to `forwardActiveState` agrees with `forwardStateAt`. -/
private theorem forwardActiveState_step {width : Nat} {σ : Type} (dom : BlockDomain width σ)
    {code : List (Instr Nat)} {pc : Nat} :
    ∀ {instr : Instr Nat},
      code[pc]? = some instr →
        dom.stepInstr (forwardActiveState dom.empty dom.stepInstr code pc) instr =
          dom.stepInstr (forwardStateAt dom.stepInstr dom.empty code pc) instr := by
  intro instr h
  cases instr <;> simp only [forwardActiveState, h] <;>
    first
    | rfl
    | simp [dom.labelReset]

/-- Moving to either a label or the fallthrough instruction preserves `dom.Hold` on
`forwardActiveState`. -/
private theorem forwardHold_active_next {width : Nat} {σ : Type} (dom : BlockDomain width σ)
    (run : StepRun width)
    (hn :
      (∃ l, run.code[run.next.pc]? = some (.label l)) ∨
        (run.next.pc = run.state.pc + 1 ∧
          dom.Hold run.setting run.next
            (dom.stepInstr (forwardStateAt dom.stepInstr dom.empty run.code run.state.pc)
                run.instr).2)) :
    dom.Hold run.setting run.next
      (forwardActiveState dom.empty dom.stepInstr run.code run.next.pc) := by
  unfold forwardActiveState
  split
  · exact dom.holdEmpty run.setting run.next
  · rcases hn with ⟨l, hl⟩ | ⟨hpc, hhold⟩
    · rename_i h
      exact absurd hl (h l)
    · rwa [hpc, forwardStateAt_succ dom.stepInstr dom.empty run.code run.state.pc run.atPc]

/-- Multi-step lockstep simulation for a `BlockDomain`. -/
private theorem runSteps_forwardRewrite {width : Nat} {σ : Type} {dom : BlockDomain width σ}
    {setting : Setting Nat width} {code : List (Instr Nat)}
    (hStep : ∀ bs : BlockStep dom, bs.Preserves) :
    ∀ (steps : Nat) {state : State Nat width} {cfg : Config Nat width},
      dom.Hold setting state (forwardActiveState dom.empty dom.stepInstr code state.pc) →
        runSteps setting code steps (.running state) = some cfg →
        runSteps setting (dom.rewrite code) steps (.running state) = some cfg
  | 0, _, _, _, hrun => hrun
  | steps + 1, state, cfg, hold, hrun => by
    simp only [runSteps] at hrun ⊢
    cases hget : code[state.pc]? with
    | none => simp [step, hget] at hrun
    | some instr =>
      have hact := forwardActiveState_step dom hget
      obtain ⟨hs, hn⟩ :=
        hStep
          ⟨setting, code, state, _, instr, hold, hget, by
            rw [BlockDomain.rewrite, forwardRewrite_get dom.stepInstr dom.empty code state.pc hget,
              hact]⟩
      rw [hs]
      cases hst : step setting code state with
      | none => simp [hst] at hrun
      | some c =>
        rw [hst] at hrun
        cases c with
        | returned _ => simpa using hrun
        | running next =>
          exact
            runSteps_forwardRewrite hStep steps
              (forwardHold_active_next dom ⟨setting, code, state, next, instr, hget, hst⟩
                (by simpa only [hact] using hn next hst))
              hrun

/-- A `BlockDomain` satisfying its single-step preservation proof keeps what any function
returns. -/
public theorem BlockDomain.keeps {width : Nat} {σ : Type} (dom : BlockDomain width σ)
    (hStep : ∀ bs : BlockStep dom, bs.Preserves) (fn : Fn Nat) :
    Keeps width fn (withCode fn (dom.rewrite fn.code)) :=
  keeps_of_runSteps_eq fun setting state steps _ hpc hrun =>
    runSteps_forwardRewrite hStep steps
      (by
        rw [hpc]
        unfold forwardActiveState
        split <;>
          first
          | exact dom.holdEmpty setting state
          | cases fn.code <;> exact dom.holdEmpty setting state)
      hrun

/-- `bs.atOld` specialized along an equation `bs.instr = i`. -/
public theorem BlockStep.oldAt {width : Nat} {σ : Type} {dom : BlockDomain width σ}
    (bs : BlockStep dom) {i : Instr Nat} (h : bs.instr = i) : bs.code[bs.state.pc]? = some i := by
  rw [← h]
  exact bs.atOld

/-- `bs.atNew` specialized along an equation `bs.instr = i`. -/
public theorem BlockStep.newAt {width : Nat} {σ : Type} {dom : BlockDomain width σ}
    (bs : BlockStep dom) {i : Instr Nat} (h : bs.instr = i) :
    (dom.rewrite bs.code)[bs.state.pc]? = some (dom.stepInstr bs.abs i).1 := by
  rw [← h]
  exact bs.atNew

/-- An unchanged instruction that resets the block state to `dom.empty` satisfies
`BlockStep.Preserves`. -/
public theorem BlockStep.reset {width : Nat} {σ : Type} {dom : BlockDomain width σ}
    (bs : BlockStep dom) (h : dom.stepInstr bs.abs bs.instr = (bs.instr, dom.empty)) :
    bs.Preserves := by
  have hAt : (dom.rewrite bs.code)[bs.state.pc]? = bs.code[bs.state.pc]? := by
    rw [bs.atNew, bs.atOld, h]
  refine ⟨step_congr bs.setting hAt (dom.findLabel_rewrite bs.code), fun next hs => ?_⟩
  rcases step_pc bs.setting hs with hpc | ⟨l, hfind⟩
  · refine .inr ⟨hpc, ?_⟩
    rw [h]
    exact dom.holdEmpty bs.setting next
  · exact .inl ⟨l, findLabel_get hfind⟩

/-- An unchanged instruction whose fallthrough preserves `dom.Hold` satisfies
`BlockStep.Preserves`. -/
public theorem BlockStep.unchanged {width : Nat} {σ : Type} {dom : BlockDomain width σ}
    (bs : BlockStep dom) (hEq : (dom.stepInstr bs.abs bs.instr).1 = bs.instr)
    (hNext :
      ∀ next,
        next.pc = bs.state.pc + 1 →
          step bs.setting bs.code bs.state = some (.running next) →
          dom.Hold bs.setting next (dom.stepInstr bs.abs bs.instr).2) :
    bs.Preserves := by
  have hAt : (dom.rewrite bs.code)[bs.state.pc]? = bs.code[bs.state.pc]? := by
    rw [bs.atNew, bs.atOld, hEq]
  refine ⟨step_congr bs.setting hAt (dom.findLabel_rewrite bs.code), fun next hs => ?_⟩
  rcases step_pc bs.setting hs with hpc | ⟨l, hfind⟩
  · exact .inr ⟨hpc, hNext next hpc hs⟩
  · exact .inl ⟨l, findLabel_get hfind⟩

/-- A fallthrough instruction whose rewritten step matches the original step and preserves
`dom.Hold` satisfies `BlockStep.Preserves`. -/
public theorem BlockStep.ofStep {width : Nat} {σ : Type} {dom : BlockDomain width σ}
    (bs : BlockStep dom)
    (hStep : step bs.setting (dom.rewrite bs.code) bs.state = step bs.setting bs.code bs.state)
    (hNext :
      ∀ next,
        step bs.setting bs.code bs.state = some (.running next) →
          next.pc = bs.state.pc + 1 ∧ dom.Hold bs.setting next (dom.stepInstr bs.abs bs.instr).2) :
    bs.Preserves :=
  ⟨hStep, fun next hs => .inr (hNext next hs)⟩

/-- A single-slot write whose rewritten step produces the identical next state and satisfies
`dom.Hold` satisfies `BlockStep.Preserves`. -/
public theorem BlockStep.ofSetVal {width : Nat} {σ : Type} {dom : BlockDomain width σ}
    (bs : BlockStep dom) {dst : Nat} {val : Word width} :
    step bs.setting bs.code bs.state = some (bs.state.next (setVal bs.state.vals dst val)) →
      step bs.setting (dom.rewrite bs.code) bs.state =
        some (bs.state.next (setVal bs.state.vals dst val)) →
      dom.Hold bs.setting
        { bs.state with
          pc := bs.state.pc + 1, vals := setVal bs.state.vals dst val }
        (dom.stepInstr bs.abs bs.instr).2 →
      bs.Preserves := by
  intro hOld hNew hHold
  refine ⟨hNew.trans hOld.symm, fun next hs => ?_⟩
  rw [hOld] at hs
  cases hs
  exact .inr ⟨rfl, hHold⟩

section PureDefOps

-- location type
variable {L : Type} [DecidableEq L]
-- word width in bits
variable {width : Nat}

/-- The destination slot of a pure single-slot definition, namely `mov`, `bin`, or `frameAddr`. -/
@[expose]
public def pureDefOf : Instr L → Option L
  | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ => some dst
  | _ => none

/-- The word computed by a pure single-slot definition, namely `mov`, `bin`, or `frameAddr`. -/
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

/-- A step of an instruction that is not a `call` preserves every slot not in `defsOf instr`. -/
public theorem step_noncall_vals {width : Nat} (run : StepRun width)
    (notCall : ∀ sym args dsts cCall, run.instr ≠ .call sym args dsts cCall) {x : Nat}
    (hx : x ∉ defsOf run.instr) : run.next.vals x = run.state.vals x := by
  cases run with
  | mk setting code state next instr hi
    h =>
    dsimp only at notCall hx ⊢
    have ofMap :
      ∀ {α : Type} {o : Option α} {f : α → State Nat width},
        o.map (fun a => Config.running (f a)) = some (.running next) →
          (∀ a, (f a).vals x = state.vals x) → next.vals x = state.vals x :=
      fun hm hf => by
      obtain ⟨a, -, heq⟩ := Option.map_eq_some_iff.mp hm
      cases heq
      exact hf a
    cases instr with
    | call sym args dsts cCall => exact absurd rfl (notCall sym args dsts cCall)
    | mov
    | bin
    | frameAddr =>
      rw [step_pureDef setting hi rfl] at h
      cases h
      exact FactMap.setVal_ne _ _ (by simpa [defsOf] using hx)
    | load
    | loadIdx =>
      first
      | rw [step_load setting hi] at h
      | rw [step_loadIdx setting hi] at h
      exact ofMap h fun _ => FactMap.setVal_ne _ _ (by simpa [defsOf] using hx)
    | store
    | storeIdx
    | jmp =>
      first
      | rw [step_store setting hi] at h
      | rw [step_storeIdx setting hi] at h
      | rw [step_jmp setting hi] at h
      exact ofMap h fun _ => rfl
    | syscall =>
      rw [step_syscall setting hi] at h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, hv, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact setVals_other hv fun mem => hx (by simpa [defsOf] using mem)
    | label
    | tick =>
      first
      | rw [step_label setting hi] at h
      | rw [step_tick setting hi] at h
      cases h
      rfl
    | jnz
    | jcmp =>
      first
      | rw [step_jnz setting hi] at h
      | rw [step_jcmp setting hi] at h
      split at h
      · exact ofMap h fun _ => rfl
      · cases h
        rfl
    | ret =>
      rw [step_ret setting hi] at h
      cases h

/-- A straight-line basic-block domain whose invariant depends only on slot valuations and supports
killing facts mentioning a written destination slot. This is a mix: `empty`, `stepInstr`, `kill`,
and `ValHold` are data, while the remaining fields are proofs. -/
public structure ValBlockDomain (width : Nat) (σ : Type) where
  /-- empty analysis state at block entry and after labels -/
  empty : σ
  /-- instruction rewriter and state transfer function -/
  stepInstr : σ → Instr Nat → Instr Nat × σ
  /-- drop facts mentioning a written destination slot -/
  kill : σ → Nat → σ
  /-- valuation invariant tracked across basic blocks -/
  ValHold : (Nat → Word width) → σ → Prop
  /-- the empty state holds at every valuation -/
  holdEmpty : ∀ vals, ValHold vals empty
  /-- killing `dst` preserves `ValHold` after writing `dst` -/
  holdKill : ∀ vals s dst v, ValHold vals s → ValHold (setVal vals dst v) (kill s dst)
  /-- `stepInstr` preserves `labelOf` on every instruction -/
  labelOf_step : ∀ s instr, labelOf (stepInstr s instr).1 = labelOf instr
  /-- labels keep their label and reset the state to `empty` -/
  labelReset : ∀ s l, stepInstr s (.label l) = (.label l, empty)

/-- View a `ValBlockDomain` as a general `BlockDomain`. -/
@[expose]
public def ValBlockDomain.toBlock {width : Nat} {σ : Type} (vdom : ValBlockDomain width σ) :
    BlockDomain width σ
    where
  empty := vdom.empty
  stepInstr := vdom.stepInstr
  Hold := fun _ st s => vdom.ValHold st.vals s
  holdEmpty := fun _ st => vdom.holdEmpty st.vals
  labelOf_step := vdom.labelOf_step
  labelReset := vdom.labelReset

/-- Any unchanged non-call instruction defining no slots preserves a `ValBlockDomain` invariant. -/
public theorem ValBlockDomain.stepNoDef {width : Nat} {σ : Type} {vdom : ValBlockDomain width σ}
    (bs : BlockStep vdom.toBlock) :
    vdom.stepInstr bs.abs bs.instr = (bs.instr, bs.abs) →
      defsOf bs.instr = [] →
      (∀ sym args dsts cCall, bs.instr ≠ .call sym args dsts cCall) → bs.Preserves := by
  intro hSame hNoDef hNotCall
  refine bs.unchanged (by simp [ValBlockDomain.toBlock, hSame]) fun next _ hs => ?_
  have hvals : next.vals = bs.state.vals :=
    funext fun x =>
      step_noncall_vals ⟨bs.setting, bs.code, bs.state, next, bs.instr, bs.atOld, hs⟩ hNotCall
        (by simp [hNoDef])
  simpa [ValBlockDomain.toBlock, hSame, hvals] using bs.hold

/-- Any unchanged `frameAddr`, `load`, or `loadIdx` into `dst` that kills `dst` preserves a
`ValBlockDomain` invariant. -/
public theorem ValBlockDomain.stepKill {width : Nat} {σ : Type} {vdom : ValBlockDomain width σ}
    (bs : BlockStep vdom.toBlock) {dst : Nat} :
    vdom.stepInstr bs.abs bs.instr = (bs.instr, vdom.kill bs.abs dst) →
      (match bs.instr with
      | .frameAddr d _ | .load d .. | .loadIdx d .. => d = dst
      | _ => False) →
      bs.Preserves := by
  intro hSame hDef
  refine bs.unchanged (by simp [ValBlockDomain.toBlock, hSame]) fun next _ hs => ?_
  have hi := bs.atOld
  cases hI : bs.instr <;> rw [hI] at hi hDef hSame <;> try exact False.elim hDef
  all_goals
    subst hDef
    first
    | ( rw [step_frameAddr bs.setting hi] at hs
        cases hs)
    | ( rw [step_load bs.setting hi] at hs
        obtain ⟨_, -, hs⟩ := Option.map_eq_some_iff.mp hs
        cases hs)
    | ( rw [step_loadIdx bs.setting hi] at hs
        obtain ⟨_, -, hs⟩ := Option.map_eq_some_iff.mp hs
        cases hs)
    simpa [ValBlockDomain.toBlock, hSame] using vdom.holdKill bs.state.vals bs.abs _ _ bs.hold

/-- A `ValBlockDomain` whose single-step obligation holds keeps what any function returns. -/
public theorem ValBlockDomain.keeps {width : Nat} {σ : Type} (vdom : ValBlockDomain width σ)
    (hStep : ∀ bs : BlockStep vdom.toBlock, bs.Preserves) (fn : Fn Nat) :
    Keeps width fn (withCode fn (vdom.toBlock.rewrite fn.code)) :=
  vdom.toBlock.keeps hStep fn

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
  cases run with
  | mk setting code state next instr hi
    h =>
    have ofJump :
      ∀ {l},
        jumpTarget instr = some l →
          state.jump code l = some (.running next) →
          StepPcBranch ⟨setting, code, state, next, instr, hi, h⟩ :=
      fun ht hj => by
      obtain ⟨_, hf, eq⟩ := Option.map_eq_some_iff.mp hj
      cases eq
      exact .jump _ ht hf rfl
    cases instr with
    | jmp l => exact ofJump rfl ((step_jmp setting hi).symm.trans h)
    | jnz _ l
    | jcmp _ _ _
      l =>
      first
      | rw [step_jnz setting hi] at h
      | rw [step_jcmp setting hi] at h
      split at h
      · exact ofJump rfl h
      · cases h
        exact .fall rfl rfl
    | ret =>
      rw [step_ret setting hi] at h
      cases h
    | _ => exact .fall (step_nonJump_pc setting hi trivial h) rfl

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

/-- Lifting of a state relation `Inv` to configurations, pairing matching returns or related running
states. -/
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
/-- A one-step relational target match satisfies the zero-or-more-step `CfgSim` obligation. -/
public theorem CfgSim.stepOne {setting : Setting L₂ width} {code : List (Instr L₂)}
    {state' : State L₂ width} {Inv : State L₁ width → State L₂ width → Prop}
    {config : Config L₁ width}
    (h : ∃ config', step setting code state' = some config' ∧ ConfigRel Inv config config') :
    ∃ steps' config',
      runSteps setting code steps' (.running state') = some config' ∧
        ConfigRel Inv config config' :=
  let ⟨config', hs, hr⟩ := h
  ⟨1, config', by rw [runSteps_one, hs], hr⟩

/-- Any source run reaching `config` has a target run reaching a `sim.Inv`-related configuration. -/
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
      cases cfg₁ <;> cases c' <;> try exact False.elim hStep.2
      · obtain ⟨k', c'', hTail⟩ := sim.runSteps_out hStep.2 hrun
        exact ⟨k + k', c'', by rw [runSteps_add, hStep.1, Option.bind_some, hTail.ran], hTail.rel⟩
      · simp only [runSteps_returned, Option.some.injEq] at hrun
        exact
          ⟨k, _, hStep.1, by
            rw [← hrun]
            exact hStep.2⟩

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

/-- A per-setting `DataflowSim` whose invariant holds at `pc = 0` establishes `Keeps`. -/
public theorem DataflowSim.keeps {width : Nat} {fn : Fn Nat} {code' : List (Instr Nat)}
    (mk : Setting Nat width → DataflowSim Nat width)
    (hCode : ∀ s, (mk s).setting = s ∧ (mk s).code = fn.code ∧ (mk s).code' = code')
    (hEntry : ∀ s (st : State Nat width), st.pc = 0 → (mk s).Inv st) :
    Keeps width fn (withCode fn code') :=
  keeps_of_runSteps_eq fun setting state steps _ hpc hrun => by
    have ⟨hs, hc, hc'⟩ := hCode setting
    simpa only [hs, hc, hc'] using
      ((mk setting).runSteps_eq steps state (hEntry setting state hpc)).trans (by rwa [hs, hc])

/-! ## Polymorphic live-set relational simulation -/

/-- The slots live before the instruction at `pc`, empty past the end of `live`. -/
@[expose]
public def liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  live.getD pc []

/-- The union of `liveAt live` over every successor of `instr` at `pc`. -/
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

/-- Renaming an instruction by `id` leaves it unchanged. -/
@[simp]
private theorem renameInstr_id (instr : Instr Nat) : renameInstr id instr = instr := by
  have hm : ∀ ops : List (Operand Nat), ops.map (renameOperand id) = ops := fun ops => by
    simp [show renameOperand id = id from funext renameOperand_id]
  cases instr <;> simp [renameInstr, hm]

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
private theorem setVals_single {vals vals' : L → Word width} {d : L} {values : List (Word width)}
    (h : setVals vals [d] values = some vals') :
    ∃ value, values = [value] ∧ vals' = setVal vals d value :=
  match values, h with
  | [value], h =>
    ⟨value, rfl, by
      simp only [setVals, Option.some.injEq] at h
      exact h.symm⟩

/-- Setting the same words into two valuations preserves agreement and makes destinations agree. -/
private theorem setVals_agree :
    ∀ {vals vals' after after' : L → Word width} {dsts : List L} {values : List (Word width)},
      setVals vals dsts values = some after →
        setVals vals' dsts values = some after' →
        ∀ x, (vals' x = vals x ∨ x ∈ dsts) → after' x = after x
  | _, _, _, _, [], [], h, h', _, hx => by
    simp only [setVals, Option.some.injEq] at h h'
    subst h h'
    exact hx.resolve_right (by simp)
  | _, _, _, _, [], _ :: _, h, _, _, _ | _, _, _, _, _ :: _, [], h, _, _, _ => by cases h
  | _, _, _, _, dst :: dsts, value :: values, h, h', x, hx => by
    simp only [setVals] at h h'
    refine setVals_agree h h' x ?_
    by_cases hd : x = dst
    · subst hd
      exact .inl (by simp [setVal])
    · exact
        (hx.imp_right fun hm => (List.mem_cons.mp hm).resolve_left hd).imp_left fun heq => by
          simp [setVal, hd, heq]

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

/-- Post-step valuation agreement on `liveAfter` implies agreement on `liveAt live old1.pc`. -/
public theorem LiveRunOut.vals_liveAt {old1 : State Nat width} {new1 : State M width}
    {live : List (List Nat)} (out : LiveRunOut c old1 new1)
    (hOut : c.outVals = fun x => x ∈ liveAfter c.code live c.old.pc c.instr) :
    ∀ x ∈ liveAt live old1.pc, new1.vals (c.loc x) = old1.vals x := fun x hx =>
  out.vals x
    (by
      rw [hOut]
      exact liveAt_succ_sub out.succ x hx)

/-- Full state equality up to `pc` and `vals` derived from a `LiveRunOut`. -/
public theorem LiveRunOut.eq_with_pc_vals {old1 new1 : State Nat width} {c : LiveRelCtx Nat width}
    (out : LiveRunOut c old1 new1) :
    new1 =
      { old1 with
        pc := new1.pc, vals := new1.vals } := by
  cases new1
  simp only [State.mk.injEq, true_and]
  exact ⟨out.mem, out.world, out.cost, out.calls⟩

/-- Under identity label renaming with identical label positions and equal starting `pc`, a
`LiveRunOut` preserves equal `pc`. -/
public theorem LiveRunOut.samePc {old1 new1 : State Nat width} {c : LiveRelCtx Nat width}
    (out : LiveRunOut c old1 new1) (hflab : c.flab = id) (hpc : c.new.pc = c.old.pc)
    (hlabels : ∀ l, findLabel c.code' l = findLabel c.code l) : new1.pc = old1.pc := by
  cases out.pcMode with
  | fallthrough h1 h2 _ => rw [h2, hpc, h1]
  | jumped l _ hq hq' =>
    rw [hflab, id_eq, hlabels, hq] at hq'
    exact (Option.some.inj hq').symm

/-- An operand whose slots belong to `usesOf c.instr` evaluates identically on both sides. -/
private theorem LiveRelPre.evalOp (pre : LiveRelPre c) {op : Operand Nat}
    (sub : ∀ x ∈ operandLocs op, x ∈ usesOf c.instr) :
    Operand.eval c.new.vals (renameOperand c.loc op) = Operand.eval c.old.vals op :=
  eval_rename fun x hx => pre.reads x (sub x hx)

/-- An operand list whose slots belong to `usesOf c.instr` evaluates identically on both sides. -/
private theorem LiveRelPre.evalOps (pre : LiveRelPre c) {ops : List (Operand Nat)}
    (sub : ∀ x ∈ ops.flatMap operandLocs, x ∈ usesOf c.instr) :
    Operand.evalList c.new.vals (ops.map (renameOperand c.loc)) =
      Operand.evalList c.old.vals ops := by
  simp only [Operand.evalList, List.map_map]
  exact
    List.map_congr_left fun _ ho =>
      eval_rename fun _ hx => pre.reads _ (sub _ (List.mem_flatMap.mpr ⟨_, ho, hx⟩))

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

/-- Fallthrough `LiveKeptOut` witness for a single-slot defining instruction. -/
private theorem LiveRelPre.finishSet1 (pre : LiveRelPre c) {d : Nat} {val : Word width}
    (hd : defsOf c.instr = [d])
    (hNew : step c.dst c.code' c.new = some (c.new.next (setVal c.new.vals (c.loc d) val)))
    (hMov : ∀ y, c.instr = .mov d (.loc y) → val = c.old.vals y) :
    LiveKeptOut c (c.old.next (setVal c.old.vals d val)) :=
  ⟨_, hNew, pre.mem, pre.world, pre.cost, pre.calls, pre.valsSet1 hd val hMov,
    .fallthrough rfl rfl
      (by cases hI : c.instr <;> rw [hI] at hd <;> simp_all [defsOf, fallsThrough])⟩

/-- Single-step relational simulation for pure register and load instructions. -/
private theorem LiveRelCtx.step_kept_data (c : LiveRelCtx M width) (pre : LiveRelPre c)
    {cfg : Config Nat width} (hstep : step c.src c.code c.old = some cfg)
    (hKind :
      match c.instr with
      | .mov .. | .bin .. | .frameAddr .. | .load .. | .loadIdx .. => True
      | _ => False) :
    LiveKeptOut c cfg := by
  have hi := pre.atOld
  have hj := pre.atNew
  cases hI : c.instr with
  | mov d src
  | bin d op lhs rhs
  | frameAddr d off =>
    rw [hI] at hi hj
    first
    | rw [step_mov c.src hi] at hstep
    | rw [step_bin c.src hi] at hstep
    | rw [step_frameAddr c.src hi] at hstep
    cases hstep
    refine pre.finishSet1 (by simp [hI, defsOf]) ?_ ?_
    · first
      | rw [step_mov c.dst hj, pre.evalOp fun _ hx => by simp [hI, usesOf, hx]]
      |
        rw [step_bin c.dst hj, pre.evalOp fun _ hx => by simp [hI, usesOf, hx],
          pre.evalOp fun _ hx => by simp [hI, usesOf, hx]]
      | rw [step_frameAddr c.dst hj, pre.settings.dataAddr]
    · first
      | ( intro _ hm
          cases hI.symm.trans hm
          rfl)
      | simp [hI]
  | load d w addr off
  | loadIdx d w b idx sc off =>
    rw [hI] at hi hj
    first
    | rw [step_load c.src hi] at hstep
    | rw [step_loadIdx c.src hi] at hstep
    obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    refine pre.finishSet1 (by simp [hI, defsOf]) ?_ (by simp [hI])
    first
    |
      simpa [pre.evalOp (op := addr) fun _ hx => by simp [hI, usesOf, hx], pre.mem, hv] using
        step_load c.dst hj
    |
      simpa [pre.evalOp (op := b) fun _ hx => by simp [hI, usesOf, hx],
        pre.evalOp (op := idx) fun _ hx => by simp [hI, usesOf, hx], pre.mem, hv] using
        step_loadIdx c.dst hj
  | _ => simp [hI] at hKind

/-- Single-step relational simulation for stores, calls, and syscalls. -/
private theorem LiveRelCtx.step_kept_call (c : LiveRelCtx M width) (pre : LiveRelPre c)
    {cfg : Config Nat width} (hstep : step c.src c.code c.old = some cfg)
    (hKind :
      match c.instr with
      | .store .. | .storeIdx .. | .call .. | .syscall .. => True
      | _ => False) :
    LiveKeptOut c cfg := by
  have hi := pre.atOld
  have hj := pre.atNew
  cases hI : c.instr with
  | store w addr off src
  | storeIdx w b idx sc off src =>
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
    obtain ⟨_, hm, rfl⟩ := Option.map_eq_some_iff.mp hstep
    rw [hm, Option.map_some] at hNew
    exact
      ⟨_, hNew, rfl, pre.world, pre.cost, pre.calls, pre.noDefOk (by simp [hI, defsOf]),
        .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩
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
  | _ => simp [hI] at hKind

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
  have finishJump :
    ∀ {l},
      jumpTarget c.instr = some l →
        defsOf c.instr = [] →
        c.old.jump c.code l = some cfg →
        step c.dst c.code' c.new = c.new.jump c.code' (c.flab l) → LiveKeptOut c cfg :=
    fun ht hnd hOld hNew => by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hOld
    obtain ⟨p', hp'⟩ := pre.labels _ p ht hp
    exact
      ⟨{ c.new with pc := p' }, by simp only [hNew, State.jump, hp', Option.map_some], pre.mem,
        pre.world, pre.cost, pre.calls, pre.noDefOk hnd, .jumped _ ht hp hp'⟩
  cases hI : c.instr with
  | label _
  | tick _ =>
    rw [hI] at hi hj
    first
    | ( rw [step_label c.src hi] at hstep
        cases hstep
        exact
          ⟨_, step_label c.dst hj, pre.mem, pre.world, pre.cost, pre.calls,
            pre.noDefOk (by simp [hI, defsOf]), .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩)
    | ( rw [step_tick c.src hi] at hstep
        cases hstep
        exact
          ⟨_, step_tick c.dst hj, pre.mem, pre.world, congrArg (· + _) pre.cost, pre.calls,
            pre.noDefOk (by simp [hI, defsOf]), .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩)
  | jmp l =>
    rw [hI] at hi hj
    rw [step_jmp c.src hi] at hstep
    exact finishJump (by simp [hI, jumpTarget]) (by simp [hI, defsOf]) hstep (step_jmp c.dst hj)
  | jnz cond l
  | jcmp cmp lhs rhs l =>
    rw [hI] at hi hj
    first
    | ( rw [step_jnz c.src hi] at hstep
        have hNew := step_jnz c.dst hj
        rw [pre.evalOp fun _ hx => by simp [hI, usesOf, hx]] at hNew)
    | ( rw [step_jcmp c.src hi] at hstep
        have hNew := step_jcmp c.dst hj
        rw [pre.evalOp fun _ hx => by simp [hI, usesOf, hx],
          pre.evalOp fun _ hx => by simp [hI, usesOf, hx]] at hNew)
    split at hstep
    · rw [ite_eq_left ‹_›] at hNew
      exact finishJump (by simp [hI, jumpTarget]) (by simp [hI, defsOf]) hstep hNew
    · rw [ite_eq_right ‹_›] at hNew
      cases hstep
      exact
        ⟨_, hNew, pre.mem, pre.world, pre.cost, pre.calls, pre.noDefOk (by simp [hI, defsOf]),
          .fallthrough rfl rfl (by simp [hI, fallsThrough])⟩
  | ret vals =>
    rw [hI] at hi hj
    rw [step_ret c.src hi] at hstep
    cases hstep
    simpa only [LiveKeptOut, pre.evalOps fun _ hx => by simpa [hI, usesOf] using hx, pre.mem,
      pre.world, pre.cost] using step_ret c.dst hj
  | _ => simp [hI] at hKind

/-- Unified single-step relational simulation for any kept instruction under slot renaming `c.loc`
and label renaming `c.flab`. -/
public theorem LiveRelCtx.step_kept (c : LiveRelCtx M width) (pre : LiveRelPre c)
    {cfg : Config Nat width} (hstep : step c.src c.code c.old = some cfg) : LiveKeptOut c cfg := by
  cases hI : c.instr
  case mov | bin | frameAddr | load | loadIdx => exact c.step_kept_data pre hstep (by simp [hI])
  case store | storeIdx | call | syscall => exact c.step_kept_call pre hstep (by simp [hI])
  case label | tick | jmp | jnz | jcmp | ret => exact c.step_kept_ctl pre hstep (by simp [hI])

/-- Turn a `LiveKeptOut` witness into a `CfgSim` target step using a multi-step continuation for
`.running` states. -/
public theorem LiveKeptOut.toStep {Rel : State Nat width → State M width → Prop}
    {cfg : Config Nat width} (hOut : LiveKeptOut c cfg)
    (hRun :
      ∀ old1 new1,
        cfg = .running old1 →
          LiveRunOut c old1 new1 →
          ∃ steps' new2,
            runSteps c.dst c.code' steps' (.running c.new) = some (.running new2) ∧ Rel old1 new2) :
    ∃ steps' cfg',
      runSteps c.dst c.code' steps' (.running c.new) = some cfg' ∧ ConfigRel Rel cfg cfg' := by
  cases cfg with
  | returned out => exact ⟨1, .returned out, (runSteps_one ..).trans hOut, rfl⟩
  | running old1 =>
    obtain ⟨new1, out⟩ := hOut
    obtain ⟨steps', new2, hStep⟩ := hRun old1 new1 rfl out
    exact ⟨steps', .running new2, hStep.1, hStep.2⟩

/-- Turn a `LiveKeptOut` witness into a one-step `CfgSim` target match when `.running` states
satisfy `Rel`. -/
public theorem LiveKeptOut.toStepOne {Rel : State Nat width → State M width → Prop}
    {cfg : Config Nat width} (hOut : LiveKeptOut c cfg)
    (hRun : ∀ old1 new1, cfg = .running old1 → LiveRunOut c old1 new1 → Rel old1 new1) :
    ∃ steps' cfg',
      runSteps c.dst c.code' steps' (.running c.new) = some cfg' ∧ ConfigRel Rel cfg cfg' :=
  hOut.toStep fun old1 new1 hEq out =>
    ⟨1, new1, (runSteps_one ..).trans out.stepped, hRun old1 new1 hEq out⟩

end LiveRelStep

/-- Construct a `LiveRelCtx Nat width` with identity slot renaming and a shared setting. -/
public abbrev LiveRelCtx.ofId {width : Nat} (flab : Nat → Nat) (setting : Setting Nat width)
    (code code' : List (Instr Nat)) (old new : State Nat width) (instr : Instr Nat)
    (outVals : Nat → Prop) : LiveRelCtx Nat width :=
  { loc := id, flab, src := setting, dst := setting, code, code', old, new, instr, outVals }

/-- Preconditions for an identity-renaming relational step on a `LiveRelCtx Nat width`.
This is proof-only evidence. -/
public structure LiveIdPre {width : Nat} (c : LiveRelCtx Nat width) : Prop where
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

/-- Single-step relational simulation for identity slot renaming and a shared setting over `Nat`. -/
public theorem LiveRelCtx.step_id {width : Nat} (c : LiveRelCtx Nat width)
    (hId : c.loc = id ∧ c.dst = c.src) (pre : LiveIdPre c) {cfg : Config Nat width}
    (hstep : step c.src c.code c.old = some cfg) : LiveKeptOut c cfg := by
  obtain ⟨hloc, hset⟩ := hId
  refine
    c.step_kept
      { settings := ⟨by rw [hset], by rw [hset], by rw [hset], by rw [hset]⟩
        mem := pre.mem, world := pre.world, cost := pre.cost, calls := pre.calls
        atOld := pre.atOld, atNew := by simpa [hloc, renameInstr_id] using pre.atNew
        reads := by simpa [hloc] using pre.reads, labels := pre.labels
        noDefOk := fun hnd x hx => by
          simpa [hloc] using (pre.closed x hx).resolve_left (by simp [hnd])
        singleDefOk := fun d hd x hx hne => by
          simpa [hloc] using ⟨(pre.closed x hx).resolve_left (by simp [hd, hne]), Or.inl hne⟩
        callOk := fun sym args dsts cCall hI v1 v2 rs hv1 hv2 x hx => by
          simp only [hloc, id_eq, List.map_id] at hv2 ⊢
          exact
            setVals_agree hv1 hv2 x
              ((pre.closed x hx).elim (fun hd => .inr (by simpa [defsOf, hI] using hd)) fun heq =>
                .inl (by simp only [callBase, hset, pre.calls, heq])) }
      hstep

/-! ## Validated per-PC CFG dataflow and liveness simulation -/

/-- State agreement between `old` and `new` on `pc`, memory, world, cost, call count, and every
slot live at `old.pc`. This is proof-only evidence. -/
public structure LiveAgree {width : Nat} (live : List (List Nat)) (old new : State Nat width) :
    Prop where
  /-- both states sit at the same program counter -/
  pc : new.pc = old.pc
  /-- both states have identical memory -/
  mem : new.mem = old.mem
  /-- both states have identical external world state -/
  world : new.world = old.world
  /-- both states have identical accumulated cost -/
  cost : new.cost = old.cost
  /-- both states have identical call counts -/
  calls : new.calls = old.calls
  /-- both states agree on every slot live at `old.pc` -/
  vals : ∀ x ∈ liveAt live old.pc, new.vals x = old.vals x

/-- A validated per-PC CFG fact-table simulation domain over location type `M`. Each program
counter `pc` carries a static fact `factAt pc : Fact`, `Rel f old new` relates source and target
states under `f`, and `stepAt` simulates every valid instruction step into zero or more target
steps preserving `Rel`. This is a mix: settings, codes, `factAt`, and `Rel` are data, while
`stepAt` is proof-only evidence. -/
public structure CfgFactDomain (M : Type) [DecidableEq M] (width : Nat) (Fact : Type) where
  /-- source execution setting -/
  srcSetting : Setting Nat width
  /-- target execution setting -/
  dstSetting : Setting M width
  /-- original instruction sequence -/
  srcCode : List (Instr Nat)
  /-- transformed instruction sequence -/
  dstCode : List (Instr M)
  /-- static dataflow or liveness fact attached to each source program counter -/
  factAt : Nat → Fact
  /-- relational invariant between source and target states under a fact -/
  Rel : Fact → State Nat width → State M width → Prop
  /-- every valid source instruction step simulates into zero or more target steps preserving
  `Rel` at the successor's fact -/
  stepAt :
    ∀ (old : State Nat width) (new : State M width) (instr : Instr Nat) (cfg : Config Nat width),
      Rel (factAt old.pc) old new →
        srcCode[old.pc]? = some instr →
        step srcSetting srcCode old = some cfg →
        ∃ steps' cfg',
          runSteps dstSetting dstCode steps' (.running new) = some cfg' ∧
            ConfigRel (fun s s' => Rel (factAt s.pc) s s') cfg cfg'

/-- View a `CfgFactDomain` as a `CfgSim`, discharging out-of-bounds `pc` via `step_none`. -/
@[expose]
public def CfgFactDomain.toCfgSim {M : Type} [DecidableEq M] {width : Nat} {Fact : Type}
    (dom : CfgFactDomain M width Fact) : CfgSim Nat M width
    where
  srcSetting := dom.srcSetting
  dstSetting := dom.dstSetting
  srcCode := dom.srcCode
  dstCode := dom.dstCode
  Inv := fun s s' => dom.Rel (dom.factAt s.pc) s s'
  stepSim := fun old new cfg hrel hstep => by
    cases hi : dom.srcCode[old.pc]? with
    | none => simp [step_none dom.srcSetting hi] at hstep
    | some instr => exact dom.stepAt old new instr cfg hrel hi hstep

/-- Whole-function per-PC CFG fact simulation bundle for `keeps_of_cfgFact`. This is a mix:
`factAt` and `Rel` are data, while `entry` and `stepAt` are proof-only evidence. -/
public structure CfgFactPass (width : Nat) (Fact : Type) (fn : Fn Nat)
    (code' : List (Instr Nat)) where
  /-- static dataflow or liveness fact attached to each source program counter -/
  factAt : Nat → Fact
  /-- relational invariant between source and target states under a setting and fact -/
  Rel : Setting Nat width → Fact → State Nat width → State Nat width → Prop
  /-- entry reaches a `Rel`-related target state at `factAt 0` -/
  entry :
    ∀ (setting : Setting Nat width) (st : State Nat width),
      st.pc = 0 →
        ∃ steps0 st',
          runSteps setting code' steps0 (.running st) = some (.running st') ∧
            Rel setting (factAt 0) st st'
  /-- every valid source instruction step simulates into zero or more target steps preserving
  `Rel` at the successor's fact -/
  stepAt :
    ∀ (setting : Setting Nat width) (old new : State Nat width) (instr : Instr Nat)
      (cfg : Config Nat width),
      Rel setting (factAt old.pc) old new →
        fn.code[old.pc]? = some instr →
        step setting fn.code old = some cfg →
        ∃ steps' cfg',
          runSteps setting code' steps' (.running new) = some cfg' ∧
            ConfigRel (fun s s' => Rel setting (factAt s.pc) s s') cfg cfg'

/-- Any per-PC validated CFG fact simulation over `Nat` slots whose entry reaches `factAt 0`
preserves what a function returns, via `CfgFactDomain.toCfgSim`. -/
public theorem keeps_of_cfgFact {width : Nat} {Fact : Type} {fn : Fn Nat} {code' : List (Instr Nat)}
    (pass : CfgFactPass width Fact fn code') : Keeps width fn (withCode fn code') :=
  keeps_of_runSteps fun setting st steps out hpc hrun => by
    obtain ⟨steps0, st', hEntry⟩ := pass.entry setting st hpc
    let dom : CfgFactDomain Nat width Fact :=
      ⟨setting, setting, fn.code, code', pass.factAt, pass.Rel setting, pass.stepAt setting⟩
    obtain ⟨steps1, hrun1⟩ :=
      dom.toCfgSim.runSteps_returned (state := st) (state' := st')
        (by simpa [dom, CfgFactDomain.toCfgSim, hpc] using hEntry.2)
        (by simpa [dom, CfgFactDomain.toCfgSim] using hrun)
    refine ⟨steps0 + steps1, ?_⟩
    rw [runSteps_add, hEntry.1, Option.bind_some]
    exact hrun1

/-! ## Strong-induction loop-transform simulation -/

/-- Context for a strong-induction relational simulation between `srcCode` and `dstCode` returning
`out`. This is data. -/
public structure LoopSimCtx (width : Nat) where
  /-- execution setting shared by both codes -/
  setting : Setting Nat width
  /-- original instruction sequence -/
  srcCode : List (Instr Nat)
  /-- transformed instruction sequence -/
  dstCode : List (Instr Nat)
  /-- state relation maintained across simulation steps -/
  Rel : State Nat width → State Nat width → Prop
  /-- expected return value and cost -/
  out : Returned width

/-- Strong induction hypothesis for `ctx` strictly below step budget `fuel`. -/
public abbrev LoopSimCtx.IH {width : Nat} (ctx : LoopSimCtx width) (fuel : Nat) : Prop :=
  ∀ f',
    f' < fuel →
      ∀ a b,
        ctx.Rel a b →
          runSteps ctx.setting ctx.srcCode f' (.running a) = some (.returned ctx.out) →
          ∃ nf, runSteps ctx.setting ctx.dstCode nf (.running b) = some (.returned ctx.out)

/-- A returning run of `ctx.srcCode` from `old` within `fuel` steps, paired with the strong
induction hypothesis below `fuel`. This is a mix: `fuel` is data, while `ran` and `ih` are
proof-only evidence. -/
public structure StrongAt {width : Nat} (ctx : LoopSimCtx width) (old : State Nat width) where
  /-- remaining step budget in `ctx.srcCode` -/
  fuel : Nat
  /-- `ctx.srcCode` returns `ctx.out` from `old` within `fuel` steps -/
  ran : runSteps ctx.setting ctx.srcCode fuel (.running old) = some (.returned ctx.out)
  /-- strong induction hypothesis for strictly shorter runs -/
  ih : ctx.IH fuel

/-- Run a `LoopSimCtx` by strong induction on `fuel` to match any returning trace of `ctx.srcCode`
in `ctx.dstCode`. -/
public theorem LoopSimCtx.run_strong {width fuel : Nat} (ctx : LoopSimCtx width)
    (hStep :
      ∀ (old new : State Nat width),
        StrongAt ctx old →
          ctx.Rel old new →
          ∃ nf, runSteps ctx.setting ctx.dstCode nf (.running new) = some (.returned ctx.out))
    {old new : State Nat width} (hrel : ctx.Rel old new)
    (hrun : runSteps ctx.setting ctx.srcCode fuel (.running old) = some (.returned ctx.out)) :
    ∃ nf, runSteps ctx.setting ctx.dstCode nf (.running new) = some (.returned ctx.out) := by
  induction fuel using Nat.strongRecOn generalizing old new with
  | ind fuel ih => exact hStep old new ⟨fuel, hrun, ih⟩ hrel

/-- Advance a `LoopSimCtx` from `at_` and `new` by matching one source step into a target run
preserving `ConfigRel ctx.Rel`. -/
public theorem StrongAt.step_cfg {width : Nat} {ctx : LoopSimCtx width} {old new : State Nat width}
    (at_ : StrongAt ctx old)
    (hStep :
      ∀ cfg,
        step ctx.setting ctx.srcCode old = some cfg →
          ∃ steps' cfg',
            runSteps ctx.setting ctx.dstCode steps' (.running new) = some cfg' ∧
              ConfigRel ctx.Rel cfg cfg') :
    ∃ nf, runSteps ctx.setting ctx.dstCode nf (.running new) = some (.returned ctx.out) := by
  have hrun := at_.ran
  cases hf : at_.fuel with
  | zero => simp [hf, runSteps] at hrun
  | succ f =>
    simp only [hf, runSteps] at hrun
    cases hstep : step ctx.setting ctx.srcCode old with
    | none => simp [hstep] at hrun
    | some cfg =>
      rw [hstep] at hrun
      obtain ⟨steps', cfg', hMatch⟩ := hStep cfg hstep
      cases cfg <;> cases cfg' <;> try exact False.elim hMatch.2
      · obtain ⟨nf, hnf⟩ := at_.ih f (by omega) _ _ hMatch.2 hrun
        exact ⟨steps' + nf, by rw [runSteps_add, hMatch.1, Option.bind_some, hnf]⟩
      · simp only [runSteps_returned, Option.some.injEq, Config.returned.injEq] at hrun
        exact ⟨steps', by simpa [hMatch.2.trans hrun] using hMatch.1⟩

/-! ## Scaled `Ranked` preservation helpers -/

/-- A zero-charge control-flow edge in `code` from `pc` to `q`. This is a mix: `pc`, `instr`,
and `q` are data, while the remaining fields are proof-only evidence. -/
public structure ZeroChargeEdge (code : List (Instr Nat)) where
  /-- source program counter -/
  pc : Nat
  /-- instruction at `pc` -/
  instr : Instr Nat
  /-- successor program counter -/
  q : Nat
  /-- `instr` sits at `pc` in `code` -/
  atPc : code[pc]? = some instr
  /-- `instr` has zero tick charge -/
  ch0 : instr.charge = 0
  /-- `q` is a successor of `instr` at `pc` -/
  succ : q ∈ instr.succs code pc
  /-- `q` is a valid index in `code` -/
  valid : (code[q]?).isSome

/-- Construct `Ranked code rank span` by proving the rank bound and decrease on every
`ZeroChargeEdge`. -/
public theorem ranked_of_edges {code : List (Instr Nat)} {rank : Nat → Nat} {span : Nat}
    (below : ∀ pc instr, code[pc]? = some instr → rank pc < span)
    (falls : ∀ e : ZeroChargeEdge code, rank e.q < rank e.pc) : Ranked code rank span :=
  ⟨below, fun pc instr hpc hch q hq hval => falls ⟨pc, instr, q, hpc, hch, hq, hval⟩⟩

/-- Scaling a strict rank inequality `r < s` by `k + 2` leaves room for an additive offset up to
`k + 1`. -/
public theorem scaled_add_lt {r s k off : Nat} (hlt : r < s) (hoff : off ≤ k + 1) :
    r * (k + 2) + off < s * (k + 2) := by
  have hm := Nat.mul_le_mul_right (k + 2) hlt
  rw [Nat.succ_mul] at hm
  omega

end Millipede.Backend.Opt
