module

public import Millipede.Link.ModuleOf

@[expose] public section

/-!
# Views that differ only at the imports

The open semantics runs a call of an import as the import's meaning in one step, so it never enters
the function that stands for the import in a view. Two views that agree on every function from
`base` on, where every function below `base` is an import, therefore have the same open run from
an entry at or above `base`. The view before the passes has stubs without code for its imports,
and the view a body's simulation reads has the linearized callees of calls by signature there,
so this carries the open call of an own function between them.

## Theorem map

- `SameOwn.ostep`: one open step from a state at or above `base` is the same in both views and
  stays at or above `base`.
- `SameOwn.run`: the open runs from such a state are equal, by induction on the steps.
- `SameOwn.oreturns`, `SameOwn.callsMeet`, `SameOwn.apartWhile`: the open call's return, its
  imports' preconditions and its guard carry across, because each reads the view only at the
  states of the run.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Lin

/-- The running function and every suspended activation of `s` are at or above `base`. -/
def OwnAt (base : Nat) (s : Lin.State) : Prop := base ≤ s.fn ∧ ∀ a ∈ s.stack, base ≤ a.fn

/-- The views `P` and `P'` with the imports `I` agree from `base` on, and every function below
`base` is an import (proof-only evidence). -/
structure SameOwn (P P' : Lin.Prog) (I : ImpMap) (base : Nat) : Prop where
  /-- every function below `base` is an import -/
  imps : ∀ g, g < base → (I g).isSome = true
  /-- the views have the same functions from `base` on -/
  funs : ∀ g, base ≤ g → P.funs[g]? = P'.funs[g]?

namespace SameOwn

variable {P P' : Lin.Prog} {I : ImpMap} {base : Nat} {costModel : CostModel} {oracle : Oracle}

theorem symm (h : SameOwn P P' I base) : SameOwn P' P I base := ⟨h.imps, fun g hg => (h.funs g hg).symm⟩

theorem impAt (h : SameOwn P P' I base) {s : Lin.State} (hs : OwnAt base s) :
    impAt P I s = impAt P' I s := by
  simp only [X64.impAt, h.funs s.fn hs.1]

/-- One open step from a state at or above `base` is the same in both views, and its result is at or
above `base`: a call below `base` is a call of an import, which stays in its function. -/
theorem ostep (h : SameOwn P P' I base) {s : Lin.State} (hs : OwnAt base s) :
    ostep costModel P I oracle s = ostep costModel P' I oracle s ∧
      ∀ s', ostep costModel P I oracle s = some s' → OwnAt base s' := by
  have hf := h.funs s.fn hs.1
  unfold X64.ostep
  split
  · exact ⟨rfl, fun s' e => by cases e; exact hs⟩
  rename_i hw0
  have hw : s.world.halted = false := by simpa using hw0
  rw [← h.impAt hs]
  cases hi : X64.impAt P I s with
  | some x => exact ⟨rfl, fun s' e => by cases e; exact hs⟩
  | none =>
    simp only [Lin.step, hw, Bool.false_eq_true, ite_false, hf]
    cases hfn : P'.funs[s.fn]? with
    | none => exact ⟨rfl, fun _ e => by cases e⟩
    | some fn =>
      simp only
      cases hc : fn.code[s.pc]? with
      | none => exact ⟨rfl, fun _ e => by cases e⟩
      | some i =>
        simp only
        -- a call below `base` would be a call of an import
        have hcall : ∀ g args d, i = .call g args d → base ≤ g := fun g args d hi' => by
          refine Nat.le_of_not_lt fun hlt => ?_
          have := h.imps g hlt
          cases hI : I g <;> simp_all [X64.impAt]
        split
        · cases i with
          | call g args d =>
            have hg := hcall g args d rfl
            refine ⟨by simp only [Lin.exec, h.funs g hg], fun s' e => ?_⟩
            simp only [Lin.exec, Option.some.injEq] at e; subst e
            exact ⟨hg, fun a ha => by
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · exact hs.1
              · exact hs.2 a ha⟩
          | ret =>
            refine ⟨rfl, fun s' e => ?_⟩
            simp only [Lin.exec] at e
            split at e
            · cases e
            · rename_i a st hst
              simp only [Option.some.injEq] at e; subst e
              exact ⟨hs.2 a (by simp [hst]), fun b hb => hs.2 b (by simp [hst, hb])⟩
          | _ => exact ⟨rfl, fun s' e => by simp only [Lin.exec, Option.some.injEq] at e; subst e; exact hs⟩
        · exact ⟨rfl, fun _ e => by cases e⟩

/-- The open runs of the two views from a state at or above `base` are equal, and every state of
the run is at or above `base`. -/
theorem run (h : SameOwn P P' I base) : ∀ (n : Nat) {s : Lin.State}, OwnAt base s →
    (osem costModel P I).run oracle s n = (osem costModel P' I).run oracle s n ∧
      ∀ s', (osem costModel P I).run oracle s n = some s' → OwnAt base s'
  | 0, s, hs => ⟨rfl, fun s' e => by cases e; exact hs⟩
  | n + 1, s, hs => by
    obtain ⟨he, ho⟩ := h.ostep (costModel := costModel) (oracle := oracle) hs
    simp only [Sem.run_succ]
    change (X64.ostep costModel P I oracle s).bind _ = (X64.ostep costModel P' I oracle s).bind _ ∧ _
    rw [← he]
    cases hx : X64.ostep costModel P I oracle s with
    | none => exact ⟨rfl, fun _ e => by cases e⟩
    | some x =>
      have := h.run n (ho x hx)
      exact ⟨this.1, this.2⟩

theorem ownAt_entry {g : Nat} (hg : base ≤ g) (f : Frame) (hp : Heap) (w : World) (b : Blocks) :
    OwnAt base (linEntry g f hp w b) := ⟨hg, by simp [linEntry]⟩

/-- The open call of a function at or above `base` returns alike in both views. -/
theorem oreturns (h : SameOwn P P' I base) {g : Nat} (hg : base ≤ g) {f : Frame} {hp : Heap} {w : World}
    {b : Blocks} {o : Outcome} {clk : Nat} (hr : OReturns costModel P' I oracle g f hp w b o clk) :
    OReturns costModel P I oracle g f hp w b o clk := by
  obtain ⟨n, s, hrun, hc, hm, hw, hend⟩ := hr
  have R := h.run (costModel := costModel) (oracle := oracle) n (ownAt_entry hg f hp w b)
  rw [← R.1] at hrun
  refine ⟨n, s, hrun, hc, hm, hw, ?_⟩
  rwa [h.funs s.fn (R.2 s hrun).1]

/-- Every call of an import of the open call of a function at or above `base` meets its
precondition in one view when it does in the other. -/
theorem callsMeet (h : SameOwn P P' I base) {s₀ : Lin.State} (h₀ : OwnAt base s₀)
    (hm : CallsMeet costModel P' I oracle s₀) : CallsMeet costModel P I oracle s₀ := by
  intro n s im args d hrun hw hi
  have R := h.run (costModel := costModel) (oracle := oracle) n h₀
  rw [h.impAt (R.2 s hrun)] at hi
  exact hm n s im args d (R.1 ▸ hrun) hw hi

/-- The guard `OApartWhile` of the open call of a function at or above `base` carries across. -/
theorem apartWhile (h : SameOwn P P' I base) {s₀ : Lin.State} (h₀ : OwnAt base s₀)
    (ha : OApartWhile costModel P I oracle s₀) : OApartWhile costModel P' I oracle s₀ := by
  intro n s hrun hpre
  have hs := (h.run (costModel := costModel) (oracle := oracle) n h₀)
  rw [← hs.1] at hrun
  have hown := hs.2 s hrun
  have hsep := ha n s hrun fun m x im args d hlt hx hw hi => by
    have R := h.run (costModel := costModel) (oracle := oracle) m h₀
    rw [h.impAt (R.2 x hx)] at hi
    exact hpre m x im args d hlt (R.1 ▸ hx) hw hi
  exact ⟨hsep.1, fun hw im args d hi => hsep.2 hw im args d (by rwa [h.impAt hown])⟩

end SameOwn

end Millipede.Comp.X64
