module

public import Millipede.Compile.BorrowSoundGood

/-!
# The invariant, term by term

A term keeps the invariant, `Keeps`, when every run of it from a good visit has only good visits
and ends in an outcome that keeps the invariant in the sense of `Ghost.post`. Each constructor
is proved on its own (`exit_keeps` for `break`, `continue` and `return`), and
`Millipede.Compile.BorrowSoundParts` composes them by induction over the term into
`Borrow.NoAlias.Preserved`. `Millipede/Tests/BorrowHoles.lean` evaluates `Ghost.post` along runs
of the accepted examples.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- Every function a term calls gives back a result and final values that hold no reference. -/
@[expose]
public def CallsRefFree (ctx : Ctx) (e : Exp) : Prop :=
  ∀ sym ∈ e.callees,
    ∀ passed world r,
      (∀ v ∈ passed, refFree v = true) →
        ctx.env sym passed world = some r → refFree r.result ∧ ∀ v ∈ r.finals, refFree v

/-- A term keeps the invariant: from a good visit, its run's visits and its outcome are good. -/
@[expose]
public def Keeps (ctx : Ctx) (e : Exp) : Prop :=
  ∀ (g : Ghost) (st : State),
    CallsRefFree ctx e →
      CVisit.good ⟨⟨e, st⟩, g⟩ = true →
      (∀ cv ∈ cvisits ctx g e st, cv.good = true) ∧
        ∀ out, e.eval ctx st = some out → g.post e out = true

/-- Every term of a list keeps the invariant. -/
@[expose]
public def KeepsArms (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => Keeps ctx arm ∧ KeepsArms ctx rest

/-! ## `break`, `continue` and `return` -/

private theorem Ghost.pairOk_mono {g : Ghost} {live live' : List Nat} (hsub : ∀ h ∈ live', h ∈ live)
    {a b : Nat × Held} (h : g.pairOk live a b = true) : g.pairOk live' a b = true := by
  simp only [Ghost.pairOk] at h ⊢
  grind

/-- The invariant with fewer live variables follows from the invariant with more. -/
public theorem Ghost.inv_mono {g : Ghost} {live live' : List Nat} {st : State}
    (hsub : ∀ h ∈ live', h ∈ live) (h : g.inv live st = true) : g.inv live' st = true := by
  simp only [Ghost.inv, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun a ha b hb => Ghost.pairOk_mono hsub (h.2 a ha b hb)⟩

/-- A term that leaves at once, with the state ticked, keeps the invariant when the variables
it uses are only live at it. -/
private theorem keeps_of_exit {ctx : Ctx} {e : Exp}
    (hvisits : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (heval :
      ∀ st out,
        e.eval ctx st = some out →
          out.state = st.tick ∧ ∃ v, out.signal = .brk ∨ out.signal = .cont ∨ out.signal = .ret v) :
    Keeps ctx e := by
  intro g st _ hgood
  refine ⟨by simp [hvisits, hgood], fun out hout => ?_⟩
  obtain ⟨hst, v, hsig⟩ := heval st out hout
  simp only [CVisit.good, Bool.and_eq_true] at hgood
  have : g.inv g.liveAfter st.tick = true :=
    Ghost.inv_mono (fun h hh => List.mem_append_left _ hh) hgood.1.1
  rcases hsig with hsig | hsig | hsig <;> simp [Ghost.post, hsig, hst, this]

/-- `break`, `continue`, and `return` all keep the invariant. -/
public theorem exit_keeps (ctx : Ctx) :
    Keeps ctx .brk ∧ Keeps ctx .cont ∧ ∀ a, Keeps ctx (.ret a) := by
  refine
      ⟨keeps_of_exit (fun _ _ => by simp [cvisits]) ?_,
        keeps_of_exit (fun _ _ => by simp [cvisits]) ?_, fun a =>
        keeps_of_exit (fun _ _ => by simp [cvisits]) ?_⟩ <;>
    intro st out h <;>
    simp only [Exp.eval, Option.map_eq_some_iff, Option.some.injEq] at h
  all_goals
    first
    | ( subst h
        simp)
    | ( obtain ⟨v, _, rfl⟩ := h
        exact ⟨rfl, v, by simp⟩)

end Millipede.Borrow.NoAlias
