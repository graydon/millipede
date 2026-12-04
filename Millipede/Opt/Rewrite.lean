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
and at most their obligations has the same denotation and at most its obligations. `Exp.buO imports f`
does the same but leaves the body at a call of a callee named in `imports` as it is, which is how
a module's optimiser treats the functions it imports.

## Theorem map

`bu_denote` and `bu_safe` give the laws of `Pass.bu R` from those of the rule, through
`bu_denote_of` and `bu_safe_of`, which hold for any rule whose laws hold at one node. Those two
are `buO_denote_of` and `buO_safe_of`, the laws of `Exp.buO`, at no imports (`Exp.buO_nil`).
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

/-- `Exp.bu f` that leaves the body of a call of a callee named in `imports` as it is. The
optimiser of a module rewrites with it, so that the body of an imported callee at its call sites
stays the body that the exporting module was compiled from. With `imports` empty it is `Exp.bu`. -/
def _root_.Millipede.Exp.buO {fnSigs : List FSig} (imports : List String)
    (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t) :
    {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .atom a => f (.atom a)
  | _, _, .let_ e₁ e₂ => f (.let_ (e₁.buO imports f) (e₂.buO imports f))
  | _, _, .ite c e₁ e₂ => f (.ite c (e₁.buO imports f) (e₂.buO imports f))
  | _, _, .prim p args => f (.prim p args)
  | _, _, .callB n body args => f (.callB n (if imports.contains n then body else body.buO imports f) args)
  | _, _, .ok a => f (.ok a)
  | _, _, .err a => f (.err a)
  | _, _, .match_ s eE eO => f (.match_ s (eE.buO imports f) (eO.buO imports f))
  | _, _, .ext sig args => f (.ext sig args)
  | _, _, .extMut sig args k => f (.extMut sig args (k.buO imports f))
  | _, _, .mk c args => f (.mk c args)
  | _, _, .read p => f (.read p)
  | _, _, .assign p a k => f (.assign p a (k.buO imports f))
  | _, _, .case s sp eP eQ => f (.case s sp (eP.buO imports f) (eQ.buO imports f))
  | _, _, .put p i a k => f (.put p i a (k.buO imports f))
  | _, _, .take (dflt := _) p i k => f (.take p i (k.buO imports f))
  | _, _, .borrowShr p b k => f (.borrowShr p (b.buO imports f) (k.buO imports f))
  | _, _, .borrowMut p b k => f (.borrowMut p (b.buO imports f) (k.buO imports f))
  | _, _, .borrowMut2 p b k => f (.borrowMut2 p (b.buO imports f) (k.buO imports f))
  | _, _, .callRefB n req b args k =>
    f (.callRefB n req (if imports.contains n then b else b.buO imports f) args (k.buO imports f))
  | _, _, .guard g => f (.guard g)
  | _, _, .loop n cs init c b k => f (.loop n cs init (c.buO imports f) (b.buO imports f) (k.buO imports f))
  | _, _, .call m args => f (.call m args)
  | _, _, .callRef m args k => f (.callRef m args (k.buO imports f))

/-- With no imports callee, `Exp.buO` is `Exp.bu`. -/
theorem _root_.Millipede.Exp.buO_nil {fnSigs : List FSig}
    (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : e.buO [] f = e.bu f := by
  induction e <;> simp only [Exp.buO, Exp.bu, List.contains_nil, Bool.false_eq_true, ↓reduceIte, *]

section
variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} (oracle : Oracle) (imports : List String)
  (f : ∀ {varTypes : List Ty} {t : Ty}, Exp fnSigs varTypes t → Exp fnSigs varTypes t)
  (hf : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
    (f e).denote oracle calleeSems env w = e.denote oracle calleeSems env w)

include hf in
/-- A rule that keeps the denotation at every node keeps it when applied everywhere, whichever
callee bodies are left as they are. -/
theorem buO_denote_of {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), (e.buO imports f).denote oracle calleeSems env w = e.denote oracle calleeSems env w := by
  induction e <;> intro env w
  all_goals rw [Exp.buO, hf]
  all_goals (try split) <;> simp only [Exp.denote, *]

include hf in
/-- A rule that keeps the denotation and the obligations at every node keeps them when applied
everywhere, whichever callee bodies are left as they are. -/
theorem buO_safe_of
    (hs : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
      e.safe oracle calleeSems env w → (f e).safe oracle calleeSems env w) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), e.safe oracle calleeSems env w → (e.buO imports f).safe oracle calleeSems env w := by
  induction e <;> intro env w h
  all_goals rw [Exp.buO]
  all_goals apply hs
  all_goals (try split) <;> simp only [Exp.safe, buO_denote_of oracle imports f hf] at h ⊢
  case loop ihc ihb ihk =>
    exact ⟨loopSafe_imp _ _ _ _ _ _ (fun _ _ _ h => ihc _ _ h) (fun _ _ _ h => ihb _ _ h) _ _ _ _
      h.1, ihk _ _ h.2⟩
  all_goals grind

include hf in
/-- A rule that keeps the denotation at every node keeps it when applied everywhere. -/
theorem bu_denote_of {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), (e.bu f).denote oracle calleeSems env w = e.denote oracle calleeSems env w :=
  Exp.buO_nil f e ▸ buO_denote_of oracle [] f hf e

include hf in
/-- A rule that keeps the denotation and the obligations at every node keeps them when applied
everywhere. -/
theorem bu_safe_of
    (hs : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World),
      e.safe oracle calleeSems env w → (f e).safe oracle calleeSems env w) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), e.safe oracle calleeSems env w → (e.bu f).safe oracle calleeSems env w :=
  Exp.buO_nil f e ▸ buO_safe_of oracle [] f hf hs e

end

theorem bu_denote (R : Pass) (oracle : Oracle) {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), (e.bu R.run).denote oracle calleeSems env w = e.denote oracle calleeSems env w :=
  bu_denote_of oracle R.run (R.denote oracle) e

theorem bu_safe (R : Pass) (oracle : Oracle) {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), e.safe oracle calleeSems env w → (e.bu R.run).safe oracle calleeSems env w :=
  bu_safe_of oracle R.run (R.denote oracle) (R.safe oracle) e

/-- A local rule applied everywhere, bottom-up. -/
def Pass.bu (R : Pass) : Pass where
  name := R.name
  run e := e.bu R.run
  denote oracle _ _ _ _ e := bu_denote R oracle e
  safe oracle _ _ _ _ e := bu_safe R oracle e

/-- A local rule applied everywhere, bottom-up, except inside the bodies of the callees named in
`imports`. -/
def Pass.buO (imports : List String) (R : Pass) : Pass where
  name := R.name
  run e := e.buO imports R.run
  denote oracle _ _ _ _ e := buO_denote_of oracle imports R.run (R.denote oracle) e
  safe oracle _ _ _ _ e := buO_safe_of oracle imports R.run (R.denote oracle) (R.safe oracle) e

end Millipede.Opt
