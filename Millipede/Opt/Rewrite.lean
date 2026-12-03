module

public import Millipede.Opt.Pass
public import Millipede.Opt.Subst

@[expose] public section

/-!
# Bottom-up rewriting

`Exp.bu f e` rewrites every subterm of `e` bottom-up, the children of a node first, callee bodies
included, and then `f` at the node. A local rule is a `Pass` whose laws hold at every node, and
`Pass.bu R` is the pass that applies it everywhere. `Exp.bu` rewrites terms over any list of callee
signatures, and it does not enter a callee named by its signature, whose body is not in the term.
Its laws follow from `R`'s by one induction, since a node whose children have the same denotations
and at most their obligations has the same denotation and at most its obligations.

## Theorem map

`bu_denote` and `bu_safe` give the laws of `Pass.bu R` from those of the rule, through
`bu_denote_of` and `bu_safe_of`, which hold for any rule whose laws hold at one node.
-/

namespace Millipede.Opt

open Millipede

/-- Rewrites bottom-up with `f`. -/
def _root_.Millipede.Exp.bu {fnSigs : List FSig} (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t) :
    {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .atom a => f (.atom a)
  | _, _, .let_ e₁ e₂ => f (.let_ (e₁.bu f) (e₂.bu f))
  | _, _, .ite c e₁ e₂ => f (.ite c (e₁.bu f) (e₂.bu f))
  | _, _, .prim p args => f (.prim p args)
  | _, _, .callB n body args => f (.callB n (body.bu f) args)
  | _, _, .ok a => f (.ok a)
  | _, _, .err a => f (.err a)
  | _, _, .match_ s eE eO => f (.match_ s (eE.bu f) (eO.bu f))
  | _, _, .ext sig args => f (.ext sig args)
  | _, _, .extMut sig args k => f (.extMut sig args (k.bu f))
  | _, _, .mk c args => f (.mk c args)
  | _, _, .read p => f (.read p)
  | _, _, .assign p a k => f (.assign p a (k.bu f))
  | _, _, .case s sp eP eQ => f (.case s sp (eP.bu f) (eQ.bu f))
  | _, _, .put p i a k => f (.put p i a (k.bu f))
  | _, _, .take (dflt := _) p i k => f (.take p i (k.bu f))
  | _, _, .borrowShr p b k => f (.borrowShr p (b.bu f) (k.bu f))
  | _, _, .borrowMut p b k => f (.borrowMut p (b.bu f) (k.bu f))
  | _, _, .borrowMut2 p b k => f (.borrowMut2 p (b.bu f) (k.bu f))
  | _, _, .callRefB n req b args k => f (.callRefB n req (b.bu f) args (k.bu f))
  | _, _, .guard g => f (.guard g)
  | _, _, .loop n cs init c b k => f (.loop n cs init (c.bu f) (b.bu f) (k.bu f))
  | _, _, .call m args => f (.call m args)
  | _, _, .callRef m args k => f (.callRef m args (k.bu f))

section
variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} (oracle : Oracle) (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t)
  (hf : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
    (f e).denote oracle calleeSems env w = e.denote oracle calleeSems env w)

include hf in
/-- A rule that keeps the denotation at every node keeps it when applied everywhere. -/
theorem bu_denote_of {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), (e.bu f).denote oracle calleeSems env w = e.denote oracle calleeSems env w := by
  induction e <;> intro env w
  all_goals rw [Exp.bu, hf]
  all_goals simp only [Exp.denote, *]

include hf in
/-- A rule that keeps the denotation and the obligations at every node keeps them when applied
everywhere. -/
theorem bu_safe_of
    (hs : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
      e.safe oracle calleeSems env w → (f e).safe oracle calleeSems env w) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), e.safe oracle calleeSems env w → (e.bu f).safe oracle calleeSems env w := by
  induction e <;> intro env w h
  all_goals rw [Exp.bu]
  all_goals apply hs
  all_goals simp only [Exp.safe, bu_denote_of oracle f hf] at h ⊢
  case loop ihc ihb ihk =>
    exact ⟨loopSafe_imp _ _ _ _ _ _ (fun _ _ _ h => ihc _ _ h) (fun _ _ _ h => ihb _ _ h) _ _ _ _
      h.1, ihk _ _ h.2⟩
  all_goals grind

end

theorem bu_denote (R : Pass) (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ (env : Env varTypes) (w : World), (e.bu R.run).denote oracle .nil env w = e.denote oracle .nil env w :=
  bu_denote_of oracle R.run (R.denote oracle) e

theorem bu_safe (R : Pass) (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ (env : Env varTypes) (w : World), e.safe oracle .nil env w → (e.bu R.run).safe oracle .nil env w :=
  bu_safe_of oracle R.run (R.denote oracle) (R.safe oracle) e

/-- A local rule applied everywhere, bottom-up. -/
def Pass.bu (R : Pass) : Pass where
  name := R.name
  run e := e.bu R.run
  denote oracle _ _ e := bu_denote R oracle e
  safe oracle _ _ e := bu_safe R oracle e

end Millipede.Opt
