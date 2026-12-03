module

public import Millipede.Opt.Config
public import Millipede.Core.SiteFacts

@[expose] public section

/-!
# A rewrite split at the call sites

`Exp.bu R e` enters the body of every callee at every call site, so its time grows with the call
tree. This file splits it in two. `Exp.buNC R e` applies the rule at every node of `e` without
entering a callee's body, and `Exp.mapCalls g e` replaces the body `b` of each call site of `e` by
`g b`, again without entering bodies. When the rule reads nothing of a callee's body, `bu_eq`
proves that `e.bu R` is `(e.buNC R).mapCalls (·.bu R)`, so the rewritten body of a callee can be
computed once and put at each of its sites.

The rules of `fold` and `strength` read nothing of a callee's body. The rule of `dce` reads whether
a callee is pure, which `Exp.pureN` takes from a function of the callee's name, and `bu_eq_of`
covers it when that function is right at the term's call sites. A rule may drop or move call
sites but never makes one, which `Exp.calls` states.

## Theorem map

`Exp.bu_eq_of` is the headline: `e.bu R` equals `(e.buNC R).mapCalls (·.bu R)` when the rule
`Rn` that reads callee names makes no call site (`KeepsCalls`) and is right at the term's call
sites. Each rule then gets its two lemmas, `…_mapCalls`, which commutes it with `mapCalls`, and
`…_keeps`, which says it makes no call site, as `foldRule_keeps`, `strengthRule_keeps`,
`dceRuleN_keeps` and `scRule_keeps`. TabPass.lean and TabInline.lean cite them to run the passes
through a table.
-/

namespace Millipede

open Opt

/-- A rewrite of callee bodies, which keeps the parameter and result types. -/
abbrev BodyMap := ∀ {ps : List Ty} {r : Ty}, Exp [] ps r → Exp [] ps r

/-- A rewrite of terms in every context. -/
abbrev TermMap := ∀ {varTypes : List Ty} {t : Ty}, Exp [] varTypes t → Exp [] varTypes t

/-- Replaces the body `b` of each call site by `g b`, without entering bodies. -/
def Exp.mapCalls (g : BodyMap) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Exp [] varTypes t
  | _, _, .atom a => .atom a
  | _, _, .let_ e₁ e₂ => .let_ (e₁.mapCalls g) (e₂.mapCalls g)
  | _, _, .ite c e₁ e₂ => .ite c (e₁.mapCalls g) (e₂.mapCalls g)
  | _, _, .prim p args => .prim p args
  | _, _, .callB n body args => .callB n (g body) args
  | _, _, .ok a => .ok a
  | _, _, .err a => .err a
  | _, _, .match_ s eE eO => .match_ s (eE.mapCalls g) (eO.mapCalls g)
  | _, _, .ext sig args => .ext sig args
  | _, _, .extMut sig args k => .extMut sig args (k.mapCalls g)
  | _, _, .mk c args => .mk c args
  | _, _, .read p => .read p
  | _, _, .assign p a k => .assign p a (k.mapCalls g)
  | _, _, .case s sp eP eQ => .case s sp (eP.mapCalls g) (eQ.mapCalls g)
  | _, _, .put p i a k => .put p i a (k.mapCalls g)
  | _, _, .take (dflt := _) p i k => .take p i (k.mapCalls g)
  | _, _, .borrowShr p b k => .borrowShr p (b.mapCalls g) (k.mapCalls g)
  | _, _, .borrowMut p b k => .borrowMut p (b.mapCalls g) (k.mapCalls g)
  | _, _, .borrowMut2 p b k => .borrowMut2 p (b.mapCalls g) (k.mapCalls g)
  | _, _, .callRefB n req b args k => .callRefB n req (g b) args (k.mapCalls g)
  | _, _, .guard g' => .guard g'
  | _, _, .loop n cs init c b k => .loop n cs init (c.mapCalls g) (b.mapCalls g) (k.mapCalls g)

/-- `Exp.bu f` without entering the bodies of callees. -/
def Exp.buNC (f : TermMap) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Exp [] varTypes t
  | _, _, .atom a => f (.atom a)
  | _, _, .let_ e₁ e₂ => f (.let_ (e₁.buNC f) (e₂.buNC f))
  | _, _, .ite c e₁ e₂ => f (.ite c (e₁.buNC f) (e₂.buNC f))
  | _, _, .prim p args => f (.prim p args)
  | _, _, .callB n body args => f (.callB n body args)
  | _, _, .ok a => f (.ok a)
  | _, _, .err a => f (.err a)
  | _, _, .match_ s eE eO => f (.match_ s (eE.buNC f) (eO.buNC f))
  | _, _, .ext sig args => f (.ext sig args)
  | _, _, .extMut sig args k => f (.extMut sig args (k.buNC f))
  | _, _, .mk c args => f (.mk c args)
  | _, _, .read p => f (.read p)
  | _, _, .assign p a k => f (.assign p a (k.buNC f))
  | _, _, .case s sp eP eQ => f (.case s sp (eP.buNC f) (eQ.buNC f))
  | _, _, .put p i a k => f (.put p i a (k.buNC f))
  | _, _, .take (dflt := _) p i k => f (.take p i (k.buNC f))
  | _, _, .borrowShr p b k => f (.borrowShr p (b.buNC f) (k.buNC f))
  | _, _, .borrowMut p b k => f (.borrowMut p (b.buNC f) (k.buNC f))
  | _, _, .borrowMut2 p b k => f (.borrowMut2 p (b.buNC f) (k.buNC f))
  | _, _, .callRefB n req b args k => f (.callRefB n req b args (k.buNC f))
  | _, _, .guard g => f (.guard g)
  | _, _, .loop n cs init c b k => f (.loop n cs init (c.buNC f) (b.buNC f) (k.buNC f))

/-- A call site with its body rewritten by `g`. -/
def FnDef.map (g : BodyMap) (f : FnDef) : FnDef := ⟨f.name, f.params, f.ret, g f.body⟩

@[simp] theorem FnDef.map_name (g : BodyMap) (f : FnDef) : (f.map g).name = f.name := rfl

theorem Exp.mapCalls_mapCalls (g h : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).mapCalls h = e.mapCalls (fun b => h (g b)) := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, *]

theorem Exp.calls_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).calls = e.calls.map (FnDef.map g) := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.calls, List.map_append, List.map_cons,
    List.map_nil, FnDef.map, *]

/-- A rule that never makes a call site: every site of its result is a site of its input. -/
def KeepsCalls (R : TermMap) : Prop :=
  ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), ∀ f ∈ (R e).calls, f ∈ e.calls

theorem Exp.calls_buNC {R : TermMap} (hR : KeepsCalls R) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ f ∈ (e.buNC R).calls, f ∈ e.calls := by
  induction e
  fmem_nil
  all_goals intro f hf
  all_goals have := hR _ f hf
  all_goals simp only [Exp.calls, List.mem_append, List.mem_cons] at this ⊢
  all_goals grind

/-- `bu` is `buNC` followed by the rewritten bodies at the call sites, for a rule `R` that agrees
at every node, after the bodies are rewritten, with a rule `Rn` that reads no body. The agreement
may depend on a property `P` of the call sites. -/
theorem Exp.bu_eq_of (R Rn : TermMap) (P : FnDef → Prop) (hRn : KeepsCalls Rn)
    (hR : ∀ {varTypes : List Ty} {t : Ty} (x : Exp [] varTypes t), (∀ f ∈ x.calls, P f) →
      R (x.mapCalls (·.bu R)) = (Rn x).mapCalls (·.bu R))
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : ∀ f ∈ e.calls, P f) :
    e.bu R = (e.buNC Rn).mapCalls (·.bu R) := by
  have hR' : ∀ {varTypes : List Ty} {t : Ty} (x y : Exp [] varTypes t), y = x.mapCalls (·.bu R) →
      (∀ f ∈ x.calls, P f) → R y = (Rn x).mapCalls (·.bu R) := fun x _ h hp => h ▸ hR x hp
  induction e with
  | callB n b args =>
    simp only [Exp.bu, Exp.buNC]
    exact hR' _ _ rfl he
  | callRefB n req b args k _ ih =>
    simp only [Exp.calls, List.mem_cons] at he
    simp only [Exp.bu, Exp.buNC]
    rw [ih (fun f hf => he f (.inr hf))]
    refine hR' _ _ rfl fun f hf => ?_
    simp only [Exp.calls, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact he _ (.inl rfl)
    · exact he f (.inr (Exp.calls_buNC hRn k f hf))
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ | case _ _ _ _ ih₁ ih₂
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ | borrowMut2 _ _ _ ih₁ ih₂ =>
    simp only [Exp.calls, List.mem_append] at he
    simp only [Exp.bu, Exp.buNC]
    rw [ih₁ fun f hf => he f (.inl hf), ih₂ fun f hf => he f (.inr hf)]
    refine hR' _ _ rfl fun f hf => ?_
    simp only [Exp.calls, List.mem_append] at hf
    rcases hf with hf | hf
    · exact he f (.inl (Exp.calls_buNC hRn _ f hf))
    · exact he f (.inr (Exp.calls_buNC hRn _ f hf))
  | extMut _ _ _ ih | assign _ _ _ ih | put _ _ _ _ ih | take _ _ _ ih =>
    simp only [Exp.calls] at he
    simp only [Exp.bu, Exp.buNC]
    rw [ih he]
    exact hR' _ _ rfl fun f hf => he f (Exp.calls_buNC hRn _ f hf)
  | loop N cs init c b k ihc ihb ihk =>
    simp only [Exp.calls, List.mem_append] at he
    simp only [Exp.bu, Exp.buNC]
    rw [ihc fun f hf => he f (.inl (.inl hf)), ihb fun f hf => he f (.inl (.inr hf)),
      ihk fun f hf => he f (.inr hf)]
    refine hR' _ _ rfl fun f hf => ?_
    simp only [Exp.calls, List.mem_append] at hf
    rcases hf with (hf | hf) | hf
    · exact he f (.inl (.inl (Exp.calls_buNC hRn _ f hf)))
    · exact he f (.inl (.inr (Exp.calls_buNC hRn _ f hf)))
    · exact he f (.inr (Exp.calls_buNC hRn _ f hf))
  | atom | prim | ok | err | ext | mk | read | guard => exact hR' _ _ rfl he
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m

/-! ## The rules of the passes read no body -/

theorem Exp.subst_mapCalls (g : BodyMap) {varTypes scopeTypes : List Ty} {t : Ty} (substMap : Sub varTypes scopeTypes) (e : Exp [] varTypes t) :
    (e.mapCalls g).subst substMap = (e.subst substMap).map (·.mapCalls g) := by
  induction e generalizing scopeTypes
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.subst, *]
  all_goals simp [Option.bind_map, Option.map_bind, Function.comp_def, Exp.mapCalls]

theorem Exp.calls_subst {varTypes scopeTypes : List Ty} {t : Ty} (substMap : Sub varTypes scopeTypes) (e : Exp [] varTypes t) {e' : Exp [] scopeTypes t}
    (h : e.subst substMap = some e') : e'.calls = e.calls := by
  induction e generalizing scopeTypes
  fmem_nil
  all_goals simp only [Exp.subst, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  all_goals grind [Exp.calls]

theorem Exp.litVal?_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).litVal? = e.litVal? := by
  cases e <;> try rfl
  fmem_nil
  all_goals rename_i a; cases a <;> rfl

theorem instOr_mapCalls (g : BodyMap) {varTypes : List Ty} {s t : Ty} (v : s.carrier) (k : Exp [] (s :: varTypes) t)
    (d : Exp [] varTypes t) : instOr v (k.mapCalls g) (d.mapCalls g) = (instOr v k d).mapCalls g := by
  unfold instOr
  rw [Exp.subst_mapCalls]
  cases k.subst _ <;> rfl

theorem foldRule_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    foldRule (e.mapCalls g) = (foldRule e).mapCalls g := by
  cases e with
  | let_ e₁ e₂ =>
    simp only [Exp.mapCalls, foldRule, Exp.litVal?_mapCalls]
    cases e₁.litVal? with
    | none => rfl
    | some v => exact instOr_mapCalls g v e₂ (.let_ e₁ e₂)
  | ite c e₁ e₂ =>
    cases c with
    | var => rfl
    | lit b => cases b <;> rfl
  | match_ s eE eO =>
    cases s with
    | var => rfl
    | lit r =>
      cases r with
      | error e => exact instOr_mapCalls g e eE (.match_ (.lit (.error e)) eE eO)
      | ok a => exact instOr_mapCalls g a eO (.match_ (.lit (.ok a)) eE eO)
  | case s sp eP eQ =>
    cases s with
    | var => rfl
    | lit v =>
      simp only [Exp.mapCalls, foldRule]
      split
      · exact instOr_mapCalls g _ eP (.case (.lit v) sp eP eQ)
      · exact instOr_mapCalls g _ eQ (.case (.lit v) sp eP eQ)
  | call m _ => nomatch m
  | callRef m _ _ => nomatch m
  | _ => rfl

/-- The calls of `instOr v k d` are those of `k` or those of `d`. -/
theorem instOr_calls {varTypes : List Ty} {s t : Ty} (v : s.carrier) (k : Exp [] (s :: varTypes) t) (d : Exp [] varTypes t)
    (hd : ∀ f ∈ k.calls, f ∈ d.calls) : ∀ f ∈ (instOr v k d).calls, f ∈ d.calls := by
  unfold instOr
  cases h : k.subst _ with
  | none => exact fun _ hf => hf
  | some k' => rw [Option.getD_some, Exp.calls_subst _ k h]; exact hd

theorem foldRule_keeps : KeepsCalls foldRule := by
  intro varTypes t e f hf
  cases e with
  | let_ e₁ e₂ =>
    simp only [foldRule] at hf
    split at hf
    · exact instOr_calls _ _ _ (fun f hf => by simp [Exp.calls, hf]) f hf
    · exact hf
  | ite c e₁ e₂ =>
    cases c with
    | var => exact hf
    | lit b => cases b <;> simp_all [foldRule, Exp.calls]
  | match_ s eE eO =>
    cases s with
    | var => exact hf
    | lit r => cases r <;> exact instOr_calls _ _ _ (fun f hf => by simp [Exp.calls, hf]) f hf
  | case s sp eP eQ =>
    cases s with
    | var => exact hf
    | lit v =>
      simp only [foldRule] at hf
      split at hf <;> exact instOr_calls _ _ _ (fun f hf => by simp [Exp.calls, hf]) f hf
  | _ => exact hf

/-- `Exp.mkOk` reads no callee body. -/
theorem Exp.mkOk_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).mkOk = e.mkOk := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.mkOk, *]

theorem strengthPrim_mapCalls (g : BodyMap) {varTypes ps : List Ty} {r : Ty} (p : Prim ps r)
    (args : Args varTypes ps) : (strengthPrim p args).mapCalls g = strengthPrim p args := by
  unfold strengthPrim; split <;> (try split) <;> rfl

theorem strengthPrim_calls {varTypes ps : List Ty} {r : Ty} (p : Prim ps r) (args : Args varTypes ps) :
    (strengthPrim p args).calls = [] := by
  unfold strengthPrim; split <;> (try split) <;> rfl

theorem strengthRule_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    strengthRule (e.mapCalls g) = (strengthRule e).mapCalls g := by
  cases e <;> try rfl
  fmem_nil
  exact (strengthPrim_mapCalls g _ _).symm

theorem strengthRule_keeps : KeepsCalls strengthRule := by
  intro varTypes t e f hf
  cases e <;> try exact hf
  fmem_nil
  simp [strengthRule, strengthPrim_calls] at hf

/-- `Exp.pure` with the purity of each callee's body given by a function of its name. -/
def Exp.pureN (w : String → Bool) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Bool
  | _, _, .atom (t := t) _ => !t.linear
  | _, _, .prim _ _ => true
  | _, _, .mk (ps := ps) (t := t) _ _ => !t.linear && ps.all (!·.linear)
  | _, _, .read (t := t) _ => !t.linear
  | _, _, .let_ (s := s) e₁ e₂ => !s.linear && e₁.pureN w && e₂.pureN w
  | _, _, .ite _ e₁ e₂ => e₁.pureN w && e₂.pureN w
  | _, _, .callB (ps := ps) (r := r) n _ _ => !r.linear && ps.all (!·.linear) && w n
  | _, _, .case (t := t) _ _ eP eQ => !t.linear && eP.pureN w && eQ.pureN w
  | _, _, _ => false

theorem Exp.pure_mapCalls (g : BodyMap) (w : String → Bool) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (h : ∀ f ∈ e.calls, w f.name = (g f.body).pure) : (e.mapCalls g).pure = e.pureN w := by
  induction e
  fmem_nil
  all_goals simp only [Exp.calls, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at h <;> simp only [Exp.mapCalls, Exp.pure, Exp.pureN] <;> grind

/-- The `dce` rule with the purity of callees given by a function of their names. -/
def dceRuleN (w : String → Bool) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Exp [] varTypes t
  | _, _, .let_ e₁ e₂ =>
    if e₁.pureN w then (e₂.subst (Sub.under none)).getD (.let_ e₁ e₂) else .let_ e₁ e₂
  | _, _, e => e

theorem dceRuleN_keeps (w : String → Bool) : KeepsCalls (dceRuleN w) := by
  intro varTypes t e f hf
  cases e <;> try exact hf
  fmem_nil
  rename_i e₁ e₂
  simp only [dceRuleN] at hf
  split at hf
  · cases h : e₂.subst (Sub.under none) with
    | none => simp_all
    | some k => simp only [h, Option.getD_some, Exp.calls_subst _ _ h] at hf; simp [Exp.calls, hf]
  · exact hf

theorem dceRule_mapCalls (g : BodyMap) (w : String → Bool) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (h : ∀ f ∈ e.calls, w f.name = (g f.body).pure) :
    dceRule (e.mapCalls g) = (dceRuleN w e).mapCalls g := by
  cases e <;> try rfl
  fmem_nil
  rename_i e₁ e₂
  simp only [Exp.calls, List.mem_append] at h
  simp only [Exp.mapCalls, dceRule, dceRuleN, Exp.pure_mapCalls g w e₁ fun f hf => h f (.inl hf)]
  split
  · rw [Exp.subst_mapCalls]; cases e₂.subst _ <;> rfl
  · rfl

/-! ## More facts about `mapCalls` -/

theorem Exp.buNC_mapCalls (g : BodyMap) {R : TermMap}
    (hR : ∀ {varTypes : List Ty} {t : Ty} (x : Exp [] varTypes t), R (x.mapCalls g) = (R x).mapCalls g)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : (e.mapCalls g).buNC R = (e.buNC R).mapCalls g := by
  have hR' : ∀ {varTypes : List Ty} {t : Ty} (x y : Exp [] varTypes t), y = x.mapCalls g → R y = (R x).mapCalls g :=
    fun x _ h => h ▸ hR x
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.buNC, *] <;> exact hR' _ _ rfl

theorem Exp.mapCalls_congr {g₁ g₂ : BodyMap} {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (h : ∀ f ∈ e.calls, f.map g₁ = f.map g₂) : e.mapCalls g₁ = e.mapCalls g₂ := by
  induction e
  fmem_nil
  all_goals simp only [Exp.calls, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at h <;> simp only [Exp.mapCalls]
  case callB n b args =>
    have := h _ rfl
    simp only [FnDef.map, FnDef.mk.injEq, heq_eq_eq, true_and] at this
    rw [this]
  case callRefB n req b args k _ ihk =>
    have := h _ (.inl rfl)
    simp only [FnDef.map, FnDef.mk.injEq, heq_eq_eq, true_and] at this
    rw [this, ihk fun f hf => h f (.inr hf)]
  all_goals grind

theorem Exp.mapCalls_self {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : e.mapCalls (fun b => b) = e := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, *]

theorem Exp.slotWords_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).slotWords = e.slotWords := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.slotWords, *]

/-- Replacing the bodies of a term's call sites keeps its own data, which counts no callee body. -/
theorem Exp.ownData_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).ownData = e.ownData := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.ownData, *]

theorem Exp.tailVar_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ x, (e.mapCalls g).tailVar x = e.tailVar x := by
  induction e
  fmem_nil
  all_goals intro x <;> simp only [Exp.mapCalls, Exp.tailVar, *]
  all_goals rename_i a; cases a <;> rfl

/-! ## The rule of `shortc` reads no body -/

theorem scArgs?_mapCalls (g : BodyMap) {varTypes : List Ty} {s : Ty} (b : Exp [] varTypes s)
    (args : Args (s :: varTypes) [.bool, .bool]) :
    scArgs? (b.mapCalls g) args = (scArgs? b args).map fun ab => (ab.1, ab.2.mapCalls g) := by
  rcases args with _ | ⟨a, _ | ⟨y, _ | _⟩⟩
  cases y with
  | lit => rfl
  | var m =>
    cases m with
    | there => rfl
    | here => simp only [scArgs?, Option.map_map]; rfl

theorem scPrim?_mapCalls (g : BodyMap) {varTypes ps : List Ty} {s r : Ty} (b : Exp [] varTypes s) (p : Prim ps r)
    (args : Args (s :: varTypes) ps) :
    scPrim? (b.mapCalls g) p args = (scPrim? b p args).map (·.mapCalls g) := by
  cases p <;> simp only [scPrim?, scArgs?_mapCalls, Option.map_map] <;> rfl

theorem scBody_mapCalls (g : BodyMap) {varTypes : List Ty} {s t : Ty} (b : Exp [] varTypes s) (e₂ : Exp [] (s :: varTypes) t) :
    scBody (b.mapCalls g) (e₂.mapCalls g) = (scBody b e₂).map (·.mapCalls g) := by
  cases e₂ <;> try rfl
  fmem_nil
  case prim args p => exact scPrim?_mapCalls g b p args
  case let_ e k =>
    cases e <;> try rfl
    fmem_nil
    case prim args p =>
      simp only [Exp.mapCalls, scBody, scPrim?_mapCalls, Exp.subst_mapCalls]
      cases scPrim? b p args <;> cases k.subst _ <;> simp [Option.bind, Option.map, Exp.mapCalls]
    case ite c x f =>
      simp only [Exp.mapCalls, scBody, Exp.subst_mapCalls]
      cases c.subst _ <;> cases k.subst _ <;> try rfl
      cases x.subst _ <;> cases f.subst _ <;> rfl
  case ite c x f =>
    simp only [Exp.mapCalls, scBody, Exp.subst_mapCalls]
    cases c.subst _ <;> try rfl
    cases x.subst _ <;> cases f.subst _ <;> rfl

theorem Exp.isAtom_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).isAtom = e.isAtom := by
  induction e
  fmem_nil
  all_goals rfl

theorem Exp.scOp_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).scOp = e.scOp := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.scOp, Exp.isAtom_mapCalls, *]

theorem Exp.scOp_calls {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (h : e.scOp = true) : e.calls = [] := by
  induction e
  fmem_nil
  all_goals simp only [Exp.scOp, Bool.and_eq_true, Bool.or_eq_true, reduceCtorEq] at h <;>
    simp only [Exp.calls, List.append_eq_nil_iff]
  case let_ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  case ite e₁ e₂ ih₁ ih₂ =>
    exact ⟨h.1.elim (fun h => by cases e₁ <;> simp_all [Exp.isAtom, Exp.calls]) ih₁,
      h.2.elim (fun h => by cases e₂ <;> simp_all [Exp.isAtom, Exp.calls]) ih₂⟩

theorem scRule_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    scRule (e.mapCalls g) = (scRule e).mapCalls g := by
  cases e <;> try rfl
  fmem_nil
  rename_i e₁ e₂
  simp only [Exp.mapCalls, scRule, Exp.scOp_mapCalls, scBody_mapCalls]
  split
  · cases scBody e₁ e₂ <;> rfl
  · rfl

theorem scPrim?_calls {varTypes ps : List Ty} {s r : Ty} {b : Exp [] varTypes s} {p : Prim ps r}
    {args : Args (s :: varTypes) ps} {h : Exp [] varTypes r} (hh : scPrim? b p args = some h) :
    ∀ f ∈ h.calls, f ∈ b.calls := by
  unfold scPrim? at hh
  split at hh
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    exact scArgs?_elim hab (fun b _ ab => ∀ f ∈ (Exp.ite ab.1 (.atom (.lit true)) ab.2).calls,
      f ∈ b.calls) (fun _ _ _ _ => by simp [Exp.calls])
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    exact scArgs?_elim hab (fun b _ ab => ∀ f ∈ (Exp.ite ab.1 ab.2 (.atom (.lit false))).calls,
      f ∈ b.calls) (fun _ _ _ _ => by simp [Exp.calls])
  · cases hh

theorem scBody_calls {varTypes : List Ty} {s t : Ty} {b : Exp [] varTypes s} (hb : b.calls = []) {e₂ : Exp [] (s :: varTypes) t}
    {e' : Exp [] varTypes t} (he : scBody b e₂ = some e') : ∀ f ∈ e'.calls, f ∈ e₂.calls := by
  intro f hf
  unfold scBody at he
  split at he
  · have := scPrim?_calls he f hf; simp [hb] at this
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨h, hh, k', hk, rfl⟩ := he
    simp only [Exp.calls, List.mem_append, Exp.calls_subst _ _ hk] at hf ⊢
    rcases hf with hf | hf
    · have := scPrim?_calls hh f hf; simp [hb] at this
    · exact .inr hf
  · split at he
    · rename_i c' k' hc hk
      split at he <;> cases he <;> rename_i hsub <;>
        simp_all [Exp.calls, Exp.calls_subst _ _ hk, Exp.calls_subst _ _ hsub]
    · cases he
  · split at he
    · split at he <;> cases he <;> rename_i hsub <;>
        simp_all [Exp.calls, Exp.calls_subst _ _ hsub]
    · cases he
  · cases he

theorem scRule_keeps : KeepsCalls scRule := by
  intro varTypes t e f hf
  cases e <;> try exact hf
  fmem_nil
  rename_i e₁ e₂
  simp only [scRule] at hf
  split at hf
  · rename_i ho
    cases h : scBody e₁ e₂ with
    | none => simpa [h] using hf
    | some e' =>
      simp only [h, Option.getD_some] at hf
      simpa [Exp.calls] using .inr (scBody_calls (e₁.scOp_calls ho) h f hf)
  · exact hf

end Millipede
