module

public import Millipede.Core.LibProgram
public import Millipede.Core.SiteFacts

@[expose] public section

/-!
# Coherent tables from closures

`mp def f` emits two terms of `f`. The term `f.lexp` calls each callee by name, as a member of the
callee signatures, and the closure `f.closure` gives one closed body and symbol per callee. The
term `f.exp`, which the frontend lowers, is `f.lexp.close f.closure`, so its call sites carry the
callees' terms.

A table of named functions agrees with the call sites of a closed term when it agrees with every
member of the closure. `Closure.AllOk T K` states that for each member of `K`, and
`Exp.close_coh` derives `Exp.Coh` of a closed term from it, so `mp program` proves its table
coherent from the closures of the reached functions without reading a body.

A term that closes to `f.exp` means, under the meaning of the closure's bodies, what `f.exp` means,
by `Exp.denote_of_close`. A library of by-name terms has the closure of the `exp` terms when each
entry closes to its function's `exp` term, by `FLib.closure_cons_of`.
-/

namespace Millipede

/-- Whether a term calls only by name, with no call that carries a body. -/
def Exp.named {Δ : List FSig} : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Bool
  | _, _, .let_ e₁ e₂ => e₁.named && e₂.named
  | _, _, .ite _ e₁ e₂ => e₁.named && e₂.named
  | _, _, .callB _ _ _ => false
  | _, _, .match_ _ eE eO => eE.named && eO.named
  | _, _, .extMut _ _ k => k.named
  | _, _, .assign _ _ k => k.named
  | _, _, .case _ _ eP eQ => eP.named && eQ.named
  | _, _, .put _ _ _ k => k.named
  | _, _, .take (dflt := _) _ _ k => k.named
  | _, _, .borrowShr _ b k => b.named && k.named
  | _, _, .borrowMut _ b k => b.named && k.named
  | _, _, .callRefB _ _ _ _ _ => false
  | _, _, .callRef _ _ k => k.named
  | _, _, .loop _ _ _ c b k => c.named && b.named && k.named
  | _, _, _ => true

/-- Evidence: every member of the closure is a site that is right for the table, as a chain of
conjunctions that a list of proofs fills. -/
def Closure.AllOk (T : FnTable) : {Δ : List FSig} → Closure Δ → Prop
  | _, .nil => True
  | _, .cons (s := s) n b K => T.SiteOk ⟨n, s.ps, s.r, b⟩ ∧ Closure.AllOk T K

/-- Every member of a closure that is right for the table is a right site. -/
theorem Closure.AllOk.get {T : FnTable} {Δ : List FSig} {K : Closure Δ} (h : K.AllOk T)
    {s : FSig} (m : FMem s Δ) : T.SiteOk ⟨K.name m, s.ps, s.r, K.body m⟩ := by
  induction K with
  | nil => cases m
  | cons n b K ih => cases m with
    | here => exact h.1
    | there m => exact ih h.2 m

/-- A term that calls only by name, closed under a closure whose members are right for the table,
is coherent with the table. -/
theorem Exp.close_coh {T : FnTable} {Δ : List FSig} {K : Closure Δ} (hK : K.AllOk T)
    {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) (he : e.named = true) : (e.close K).Coh T := by
  induction e <;> simp only [Exp.named, Bool.and_eq_true, Bool.false_eq_true] at he <;>
    simp only [Exp.close, Exp.Coh, *, and_self, and_true]
  case call m args => exact FnTable.siteOk_coh (hK.get m)
  case callRef m args k ih => exact FnTable.siteOk_coh (hK.get m)

/-- A function's closed term is coherent with the table when its closure's members are right for
the table: the form in which `mp program` cites `f.close_eq` and `f.lexp_named`. -/
theorem Exp.coh_of_close {T : FnTable} {Δ : List FSig} {K : Closure Δ} {ps : List Ty} {r : Ty}
    {e : Exp Δ ps r} {c : Exp [] ps r} (hc : e.close K = c) (he : e.named = true)
    (hK : K.AllOk T) : c.Coh T :=
  hc ▸ Exp.close_coh hK e he

/-- A term that closes to `c` means under the meaning of the closure's bodies what `c` means: the
form in which a fact about `f.exp` carries to `f.lexp` through `f.close_eq`. -/
theorem Exp.denote_of_close {Δ : List FSig} {K : Closure Δ} {Γ : List Ty} {t : Ty}
    {e : Exp Δ Γ t} {c : Exp [] Γ t} (hc : e.close K = c) (ω : Oracle) (env : Env Γ)
    (w : World) : e.denote ω (K.sem ω) env w = c.denote ω .nil env w := by
  rw [← hc, Exp.close_denote]

/-- The library whose newest entry closes, under the closures of the entries before it, to `c`
has the closure that adds `c` to theirs. `mp program` proves the closure of its library from each
function's `f.close_eq`, with `hρ` by computation on the concrete closures. -/
theorem FLib.closure_cons_of {Δ Δf : List FSig} {L : FLib [] Δ} {Kc : Closure Δ}
    (hL : L.closure = Kc) (n : String) (s : FSig) (ρ : FRen Δf Δ) {Kf : Closure Δf}
    (hρ : Kc.pull ρ = Kf) {b : Exp Δf s.ps s.r} {c : Exp [] s.ps s.r} (hc : b.close Kf = c) :
    (L.cons n s ρ b).closure = .cons n c Kc := by
  simp only [FLib.closure, hL, hρ, hc]

end Millipede
