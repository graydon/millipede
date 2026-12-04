module

public import Millipede.Core.Program
public import Millipede.Meta.Sem

@[expose] public section

/-!
# The interface of the Core passes

A pass `Opt.Pass` rewrites Core terms over any callee signatures and proves two laws for every oracle,
meaning of the callees, environment and world.
`denote` says that the result has the same value and world as the input, and so the same event
trace. `safe` says that the input's obligations imply the result's, so a pass may drop
obligations but never add one.

A pass runs only under the cost models that its `costOk` admits, which for most passes is every
model. The resource laws are not proved for each pass. `Pass.apply costModel frameModel p` keeps a
pass's result only when its static step bounds and its stack bound are at most those of the input,
which is decided at compile time like the budget check, and otherwise returns the input. Every
applied pass therefore relates its output `q` to its input `p` by
`Program.Sim costModel frameModel q p`, which says that they have the same root type and the same
denotations of `init` and `step`, that `q` is safe when `p` is, and that `q` has no larger cost or
stack bound. `Sim` is reflexive and transitive, so any sequence of applied passes is `Sim` to the
source, and `Sim.events`, `Sim.safe`, `Sim.stepCost_le` and `Sim.stackOwn_le` carry the four
clauses of `SoundFor` from the optimised program back to the source.

The compiler checks again on the optimised program what the lowering needs of its input. When the
optimised pipeline refuses, the compiler falls back to the source program, so a pass never makes
an accepted program refused. `Config` selects the passes, and with every pass off the optimiser is
the identity.

## Theorem map

`Sim.refl` and `Sim.trans` make `Program.Sim` a preorder, and `Sim.events`,
`Sim.safe`, `Sim.stepCost_le` and `Sim.stackOwn_le` carry its four clauses back to the source.
`Pass.apply_sim` says that an applied pass is `Sim` to its input, and `applyAll_sim` and
`rounds_sim` extend that to a list of passes and to rounds, which `Config.optimize_sim` cites.
-/

namespace Millipede.Opt

/-- A Core pass and its semantic laws. This is a mix: `name`, `run`, `costOk` and `switch` are
data the compiler uses, and `denote` and `safe` are proof-only laws. -/
structure Pass where
  /-- the pass's name -/
  name : String
  /-- the rewrite of a term -/
  run : {fnSigs : List FSig} → {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  /-- the rewritten term has the term's meaning, at every meaning of the callees -/
  denote : ∀ (oracle : Oracle) {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
    (run e).denote oracle calleeSems env w = e.denote oracle calleeSems env w
  /-- the rewritten term's obligations hold where the term's do, at every meaning of the callees -/
  safe : ∀ (oracle : Oracle) {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
    e.safe oracle calleeSems env w → (run e).safe oracle calleeSems env w
  /-- the cost models under which the pass runs -/
  costOk : CostModel → Bool := fun _ => true
  /-- the name of the switch that turns the pass on, which several passes may share -/
  switch : String := name

/-- The identity pass. -/
def Pass.id : Pass := ⟨"id", fun e => e, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ h => h, fun _ => true, "id"⟩

/-- The pass that runs `Q` after `P`. -/
def Pass.comp (P Q : Pass) : Pass where
  name := P.name ++ ";" ++ Q.name
  run e := Q.run (P.run e)
  denote oracle _ _ _ _ e env w := (Q.denote oracle _ env w).trans (P.denote oracle e env w)
  safe oracle _ _ _ _ e env w h := Q.safe oracle _ env w (P.safe oracle e env w h)
  costOk costModel := P.costOk costModel && Q.costOk costModel
  switch := P.switch

/-- `P` run `n + 1` times, for a rewrite that exposes another at a parent node. -/
def Pass.iter (P : Pass) : Nat → Pass
  | 0 => P
  | n + 1 => { P.comp (P.iter n) with name := P.name }

/-- The pass applied to both bodies of a program. -/
def Pass.onProg (P : Pass) (p : Program) : Program :=
  { p with init := P.run p.init, step := P.run p.step }

/-- The resource guard, which holds when `q`'s static step bounds and stack bound with own
data, `Program.stackOwn`, are at most `p`'s. -/
def _root_.Millipede.Program.Within (q : Program) (costModel : CostModel) (frameModel : FrameModel) (p : Program) : Bool :=
  decide (q.init.cost costModel .nil .copy ≤ p.init.cost costModel .nil .copy) &&
    decide (q.step.cost costModel .nil q.stepHb ≤ p.step.cost costModel .nil p.stepHb) &&
    decide (q.stackOwn frameModel ≤ p.stackOwn frameModel)

/-- Applies a pass at cost model `costModel` and frame model `frameModel`, returning its result when
it is within the input's bounds and the input otherwise. -/
def Pass.apply (P : Pass) (costModel : CostModel) (frameModel : FrameModel) (p : Program) : Program :=
  if (P.onProg p).Within costModel frameModel p then P.onProg p else p

/-! ## The relation between an optimised program and its source -/

/-- The facts that make `q`, whose bodies are `init` and `step`, an optimisation of `p` at
`costModel` and `frameModel`. This is proof-only evidence. -/
structure _root_.Millipede.Program.SimFacts (costModel : CostModel) (frameModel : FrameModel)
    (q p : Program) (init : Exp [] [] p.State) (step : Exp [] [p.State] p.State) : Prop where
  /-- `init` has the denotation of `p`'s `init` -/
  initDenote : ∀ oracle env w, init.denote oracle .nil env w = p.init.denote oracle .nil env w
  /-- `step` has the denotation of `p`'s `step` -/
  stepDenote : ∀ oracle env w, step.denote oracle .nil env w = p.step.denote oracle .nil env w
  /-- `init` is safe wherever `p`'s `init` is -/
  initSafe : ∀ oracle env w, p.init.safe oracle .nil env w → init.safe oracle .nil env w
  /-- `step` is safe wherever `p`'s `step` is -/
  stepSafe : ∀ oracle env w, p.step.safe oracle .nil env w → step.safe oracle .nil env w
  /-- the step bound of `init` is at most that of `p`'s `init` -/
  initCost : init.cost costModel .nil .copy ≤ p.init.cost costModel .nil .copy
  /-- the step bound of `step` is at most that of `p`'s `step` -/
  stepCost : step.cost costModel .nil q.stepHb ≤ p.step.cost costModel .nil p.stepHb
  /-- the stack bound of `q`, with each activation's own data, is at most that of `p` -/
  stackOwn : q.stackOwn frameModel ≤ p.stackOwn frameModel

/-- `q` is an optimisation of `p` at `costModel` and `frameModel`: it is `p` with new bodies
`init` and `step`, which have the same denotations, at least `p`'s safety, and no larger step
bounds or stack bound. -/
def _root_.Millipede.Program.Sim (costModel : CostModel) (frameModel : FrameModel) (q p : Program) : Prop :=
  ∃ (init : Exp [] [] p.State) (step : Exp [] [p.State] p.State),
    q = { p with init, step } ∧ q.SimFacts costModel frameModel p init step

namespace Sim

variable {costModel : CostModel} {frameModel : FrameModel}

theorem refl (p : Program) : p.Sim costModel frameModel p :=
  ⟨p.init, p.step, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ h => h,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem trans {r q p : Program} (h₁ : r.Sim costModel frameModel q) (h₂ : q.Sim costModel frameModel p) : r.Sim costModel frameModel p := by
  -- Each fact of `r` against `p` chains the fact of `r` against `q` with that of `q` against `p`.
  obtain ⟨_, _, rfl, outer⟩ := h₂
  obtain ⟨init, step, rfl, inner⟩ := h₁
  exact ⟨init, step, rfl,
    { initDenote := fun oracle env w =>
        (inner.initDenote oracle env w).trans (outer.initDenote oracle env w)
      stepDenote := fun oracle env w =>
        (inner.stepDenote oracle env w).trans (outer.stepDenote oracle env w)
      initSafe := fun oracle env w h => inner.initSafe oracle env w (outer.initSafe oracle env w h)
      stepSafe := fun oracle env w h => inner.stepSafe oracle env w (outer.stepSafe oracle env w h)
      initCost := Nat.le_trans inner.initCost outer.initCost
      stepCost := Nat.le_trans inner.stepCost outer.stepCost
      stackOwn := Nat.le_trans inner.stackOwn outer.stackOwn }⟩

/-- The runs of the two programs agree. -/
theorem run_with {p : Program} {i : Exp [] [] p.State} {s : Exp [] [p.State] p.State}
    (hi : ∀ oracle env w, i.denote oracle .nil env w = p.init.denote oracle .nil env w)
    (hs : ∀ oracle env w, s.denote oracle .nil env w = p.step.denote oracle .nil env w) (oracle : Oracle) :
    ∀ n, Program.run { p with init := i, step := s } oracle n = p.run oracle n
  | 0 => congrArg RunState.ofPair (hi oracle _ _)
  | n + 1 => by simp only [Program.run]; rw [run_with hi hs oracle n]; exact congrArg RunState.ofPair (hs oracle _ _)

/-- An optimisation has the same event traces as its source. -/
theorem events {q p : Program} (h : q.Sim costModel frameModel p) (oracle : Oracle) : q.events oracle = p.events oracle := by
  obtain ⟨_, _, rfl, facts⟩ := h
  funext n; simp only [Program.events]; rw [run_with facts.initDenote facts.stepDenote]

/-- Safety carries over from the source to an optimisation. -/
theorem safe {q p : Program} (h : q.Sim costModel frameModel p) (hp : p.Safe) : q.Safe := by
  obtain ⟨_, _, rfl, facts⟩ := h
  intro oracle
  exact ⟨facts.initSafe oracle _ _ (hp oracle).1, fun n => by
    rw [run_with facts.initDenote facts.stepDenote]; exact facts.stepSafe oracle _ _ ((hp oracle).2 n)⟩

/-- An optimisation has no larger step bound than its source. -/
theorem stepCost_le {q p : Program} (h : q.Sim costModel frameModel p) (k : Nat) (oracle : Oracle) :
    q.stepCost k oracle costModel ≤ p.stepCost k oracle costModel := by
  obtain ⟨_, _, rfl, facts⟩ := h
  cases k
  · exact facts.initCost
  · exact facts.stepCost

/-- An optimisation has no larger own-data stack bound than its source. `Program.Within`
tests it, and the stack bound of a compiled program cites it. -/
def stackOwn_le.Statement : Prop :=
  ∀ (costModel : CostModel) (frameModel : FrameModel) (q p : Program),
    q.Sim costModel frameModel p → q.stackOwn frameModel ≤ p.stackOwn frameModel

/-- An optimisation has no larger own-data stack bound than its source, because `SimFacts`
records it. -/
theorem stackOwn_le : stackOwn_le.Statement := by
  intro _ _ _ _ h
  obtain ⟨_, _, rfl, facts⟩ := h; exact facts.stackOwn

end Sim

/-- An applied pass is an optimisation of its input. -/
theorem Pass.apply_sim (P : Pass) (costModel : CostModel) (frameModel : FrameModel) (p : Program) :
    (P.apply costModel frameModel p).Sim costModel frameModel p := by
  unfold Pass.apply
  split
  · next h =>
    simp only [Program.Within, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, rfl, fun oracle => P.denote oracle _, fun oracle => P.denote oracle _, fun oracle => P.safe oracle _,
      fun oracle => P.safe oracle _, h.1.1, h.1.2, h.2⟩
  · exact Sim.refl p

/-- Applies a list of passes in order. -/
def applyAll (costModel : CostModel) (frameModel : FrameModel) : List Pass → Program → Program
  | [], p => p
  | P :: Ps, p => applyAll costModel frameModel Ps (P.apply costModel frameModel p)

theorem applyAll_sim (costModel : CostModel) (frameModel : FrameModel) :
    ∀ (Ps : List Pass) (p : Program), (applyAll costModel frameModel Ps p).Sim costModel frameModel p
  | [], p => Sim.refl p
  | P :: Ps, p => Sim.trans (applyAll_sim costModel frameModel Ps _) (P.apply_sim costModel frameModel p)

/-- Repeats a list of passes `n` times, so that a later round folds what an earlier one exposed. -/
def rounds (costModel : CostModel) (frameModel : FrameModel) (Ps : List Pass) : Nat → Program → Program
  | 0, p => p
  | n + 1, p => rounds costModel frameModel Ps n (applyAll costModel frameModel Ps p)

theorem rounds_sim (costModel : CostModel) (frameModel : FrameModel) (Ps : List Pass) :
    ∀ (n : Nat) (p : Program), (rounds costModel frameModel Ps n p).Sim costModel frameModel p
  | 0, p => Sim.refl p
  | n + 1, p => Sim.trans (rounds_sim costModel frameModel Ps n _) (applyAll_sim costModel frameModel Ps p)

end Millipede.Opt
