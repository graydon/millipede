module

public import Millipede.Compile.BorrowSoundGood
public import Millipede.Core.SemProofs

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
public abbrev KeepsArms (ctx : Ctx) : ExpList → Prop :=
  ExpList.Forall (Keeps ctx)

/-! ## Loop visit invariant and early exits -/

/-- Every visit emitted by `visitIterate` satisfies `Q` when a state invariant `P` holds initially
and each iteration under `P` produces `Q`-satisfying visits and preserves `P`. -/
public theorem visitIterate_inv {α : Type} {visitBody : Nat → State → List α}
    {body : Nat → State → Option Outcome} {P : State → Prop} {Q : α → Prop}
    (step : ∀ i s, P s → (∀ x ∈ visitBody i s, Q x) ∧ ∀ out, body i s = some out → P out.state) :
    ∀ {count i : Nat} {s : State}, P s → ∀ x ∈ visitIterate visitBody body count i s, Q x
  | 0, _, _, _, _, hx => by cases hx
  | count + 1, i, s, hs, x, hx => by
    simp only [visitIterate, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (step i s hs).1 x hx
    · split at hx <;>
        first
        | exact visitIterate_inv step ((step i s hs).2 _ ‹_›) x hx
        | cases hx

/-- The invariant with fewer live variables follows from the invariant with more. -/
public theorem Ghost.inv_mono {g : Ghost} {live live' : List Nat} {st : State}
    (hsub : ∀ h ∈ live', h ∈ live) (h : g.inv live st = true) : g.inv live' st = true :=
  Ghost.inv_iff.mpr ((Ghost.inv_iff.mp h).mono hsub)

/-- A term that leaves at once, with the state ticked, keeps the invariant when the variables
it uses are only live at it. -/
private theorem keeps_of_exit {ctx : Ctx} {e : Exp}
    (hvisits : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (heval :
      ∀ st out, e.eval ctx st = some out → out.state = st.tick ∧ ∀ v, out.signal ≠ .normal v) :
    Keeps ctx e := fun g st _ hgood =>
  ⟨by simp [hvisits, hgood], fun out hout => by
    obtain ⟨hst, hsig⟩ := heval st out hout
    simp only [CVisit.good, Bool.and_eq_true] at hgood
    have hinv : g.inv g.liveAfter st.tick = true :=
      Ghost.inv_mono (fun _ => List.mem_append_left _) hgood.1.1
    cases h : out.signal <;>
      first
      | exact absurd h (hsig _)
      | simp [Ghost.post, h, hst, hinv]⟩

/-- `break`, `continue`, and `return` all keep the invariant. -/
public theorem exit_keeps (ctx : Ctx) :
    Keeps ctx .brk ∧ Keeps ctx .cont ∧ ∀ a, Keeps ctx (.ret a) := by
  refine
      ⟨keeps_of_exit (fun _ _ => rfl) ?_, keeps_of_exit (fun _ _ => rfl) ?_, fun a =>
        keeps_of_exit (fun _ _ => rfl) ?_⟩ <;>
    intro st out h <;>
    simp only [Exp.eval, Option.map_eq_some_iff, Option.some.injEq] at h
  all_goals
    first
    | grind
    | ( obtain ⟨_, _, rfl⟩ := h
        simp)

end Millipede.Borrow.NoAlias
