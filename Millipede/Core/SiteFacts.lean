import Millipede.Core.WfFastSound
import Millipede.Core.Effects
import Millipede.Meta.Sem

/-!
# Facts about a term from facts about its callees

Purity, the absence of partial operations and the extern symbols are folds over a term that enter
the body of every callee. Each has a shallow form here that treats a call as a leaf, and a lemma
that gives the fact about the whole term from the shallow form and the fact about each callee at
the term's call sites, as `Exp.sites` lists them. The kernel then evaluates only the term itself,
and a callee's fact is the theorem stated once at the callee's definition.
-/

namespace Millipede

/-- `Exp.isPure` with each callee assumed pure. -/
def Exp.isPureS : {Γ : List Ty} → {t : Ty} → Exp Γ t → Bool
  | _, _, .atom _ => true
  | _, _, .let_ e₁ e₂ => e₁.isPureS && e₂.isPureS
  | _, _, .ite _ e₁ e₂ => e₁.isPureS && e₂.isPureS
  | _, _, .prim _ _ => true
  | _, _, .call _ _ _ => true
  | _, _, .ok _ => true
  | _, _, .err _ => true
  | _, _, .match_ _ eE eO => eE.isPureS && eO.isPureS
  | _, _, .ext _ _ => false
  | _, _, .extMut _ _ _ => false
  | _, _, .mk _ _ => true
  | _, _, .read _ => true
  | _, _, .assign _ _ k => k.isPureS
  | _, _, .case _ _ eP eQ => eP.isPureS && eQ.isPureS
  | _, _, .put _ _ _ k => k.isPureS
  | _, _, .take (dflt := _) _ _ k => k.isPureS
  | _, _, .borrowShr _ body k => body.isPureS && k.isPureS
  | _, _, .borrowMut _ body k => body.isPureS && k.isPureS
  | _, _, .callRef _ _ _ _ k => k.isPureS
  | _, _, .guard _ => true
  | _, _, .loop _ _ _ c body k => c.isPureS && body.isPureS && k.isPureS

/-- `Exp.total` with each callee assumed total. -/
def Exp.totalS : {Γ : List Ty} → {t : Ty} → Exp Γ t → Bool
  | _, _, .atom _ => true
  | _, _, .let_ e₁ e₂ => e₁.totalS && e₂.totalS
  | _, _, .ite _ e₁ e₂ => e₁.totalS && e₂.totalS
  | _, _, .prim p _ => p.total
  | _, _, .call _ _ _ => true
  | _, _, .ok _ => true
  | _, _, .err _ => true
  | _, _, .match_ _ eE eO => eE.totalS && eO.totalS
  | _, _, .ext _ args => args.total
  | _, _, .extMut _ _ _ => false
  | _, _, .mk _ _ => true
  | _, _, .read p => p.total
  | _, _, .assign p _ k => p.total && k.totalS
  | _, _, .case _ _ eP eQ => eP.totalS && eQ.totalS
  | _, _, .put _ _ _ _ => false
  | _, _, .take (dflt := _) _ _ _ => false
  | _, _, .borrowShr p body k => p.total && body.totalS && k.totalS
  | _, _, .borrowMut p body k => p.total && body.totalS && k.totalS
  | _, _, .callRef _ _ _ _ _ => false
  | _, _, .guard _ => true
  | _, _, .loop _ _ _ c body k => c.totalS && body.totalS && k.totalS

/-- The extern symbols that `e` calls outside its callees, with repeats. -/
def Exp.symsS : {Γ : List Ty} → {t : Ty} → Exp Γ t → List String
  | _, _, .atom _ => []
  | _, _, .let_ e₁ e₂ => e₁.symsS ++ e₂.symsS
  | _, _, .ite _ e₁ e₂ => e₁.symsS ++ e₂.symsS
  | _, _, .prim _ _ => []
  | _, _, .call _ _ _ => []
  | _, _, .ok _ => []
  | _, _, .err _ => []
  | _, _, .match_ _ eE eO => eE.symsS ++ eO.symsS
  | _, _, .ext sig _ => [sig.sym]
  | _, _, .extMut sig _ k => sig.sym :: k.symsS
  | _, _, .mk _ _ => []
  | _, _, .read _ => []
  | _, _, .assign _ _ k => k.symsS
  | _, _, .case _ _ eP eQ => eP.symsS ++ eQ.symsS
  | _, _, .put _ _ _ k => k.symsS
  | _, _, .take (dflt := _) _ _ k => k.symsS
  | _, _, .borrowShr _ body k => body.symsS ++ k.symsS
  | _, _, .borrowMut _ body k => body.symsS ++ k.symsS
  | _, _, .callRef _ _ _ _ k => k.symsS
  | _, _, .guard _ => []
  | _, _, .loop _ _ _ c body k => c.symsS ++ body.symsS ++ k.symsS

/-- A term is pure when it is pure with its callees assumed pure and each callee is pure. -/
theorem Exp.isPure_of_sites {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ (vw : List Bool), e.isPureS = true →
      Sites.All (fun s => s.body.isPure = true) (e.sites vw) → e.isPure = true := by
  induction e <;> intro vw h hS <;>
    simp only [Exp.isPureS, Exp.isPure, Exp.sites, Sites.All.append, Sites.All, Bool.and_eq_true]
      at h hS ⊢
  all_goals grind

/-- A term has no partial operation when it has none with its callees assumed total and each
callee has none. -/
theorem Exp.total_of_sites {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ (vw : List Bool), e.totalS = true →
      Sites.All (fun s => s.body.total = true) (e.sites vw) → e.total = true := by
  induction e <;> intro vw h hS <;>
    simp only [Exp.totalS, Exp.total, Exp.sites, Sites.All.append, Sites.All, Bool.and_eq_true]
      at h hS ⊢
  all_goals grind

/-- Every extern symbol of a term is in `L` when every symbol outside its callees is and every
symbol of each callee is. -/
theorem Exp.syms_sub_of_sites {Γ : List Ty} {t : Ty} (L : List String) (e : Exp Γ t) :
    ∀ (vw : List Bool), (e.symsS.all L.contains) = true →
      Sites.All (fun s => (s.body.syms.all L.contains) = true) (e.sites vw) →
      (e.syms.all L.contains) = true := by
  induction e <;> intro vw h hS <;>
    simp only [Exp.symsS, Exp.syms, Exp.sites, Sites.All.append, Sites.All, List.all_append,
      List.all_cons, List.all_nil, Bool.and_eq_true] at h hS ⊢
  all_goals grind

/-- Every symbol of a list is in `L'` when every one is in `L` and `L` is contained in `L'`. -/
theorem syms_all_mono {l L L' : List String} (h : (l.all L.contains) = true)
    (hL : (L.all L'.contains) = true) : (l.all L'.contains) = true := by
  simp only [List.all_eq_true, List.contains_iff_mem] at h hL ⊢
  exact fun s hs => hL s (h s hs)

/-- `e.NoCalls S` when every symbol of `e` is in `L` and no symbol of `L` is in `S`. -/
theorem Exp.noCalls_of_sub {Γ : List Ty} {t : Ty} (e : Exp Γ t) (S L : List String)
    (h : (e.syms.all L.contains) = true) (hL : (L.all fun s => !S.contains s) = true) :
    e.NoCalls S :=
  e.noCalls_of_syms S (List.all_eq_true.mpr fun s hs =>
    List.all_eq_true.mp hL s (List.contains_iff_mem.mp (List.all_eq_true.mp h s hs)))

end Millipede
