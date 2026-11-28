module

public import Millipede.Core.Cost
public import Millipede.Core.Safe

@[expose] public section

/-!
# Library bodies, renaming and maps

A library `FLib Δi Δ` holds each function's body typed against its own callee list and placed by a
renaming, so a pass that reads or rewrites bodies works on a `BodyAt`, which is a body with its
callee list and its renaming into the functions before it. `FLib.body L m` returns the body of the
member `m`, or `none` when `m` is an import, whose body is in another module. `Exp.rename ρ` moves a
term to a larger callee list, and its denotation, obligations and steps are those of the original
under the environments read back through `ρ`.

`FLib.map f L` rewrites every body of `L` with `f`, which sees the library before the body. When `f`
keeps each body's meaning under the meaning of the library before it, the rewritten library has the
same meaning, by `FLib.map_sem`, and when `f` keeps a body's obligations under its callee's
precondition, a library whose bodies meet their preconditions still does, by `FLib.map_safe`.
`FLib.cost` folds each body's static step bound into a cost environment, so a caller is charged a
callee's bound without reading its body.
-/

namespace Millipede

variable {Δi : List FSig}

/-! ## Renamings -/

@[simp] theorem CostEnv.pull_get {Δ Δ' : List FSig} (C : CostEnv Δ') (ρ : FRen Δ Δ') {s : FSig}
    (m : FMem s Δ) : (C.pull ρ).get m = C.get (ρ.get m) := by
  induction m with
  | here => cases ρ; rfl
  | there k ih => cases ρ; exact ih _

@[simp] theorem CostEnv.pull_weaken {s' : FSig} {Δ Δ' : List FSig} (c : Nat) (C : CostEnv Δ')
    (ρ : FRen Δ Δ') : (CostEnv.cons (s := s') c C).pull ρ.weaken = C.pull ρ := by
  induction ρ with
  | nil => rfl
  | cons m ρ ih => simp only [FRen.weaken, CostEnv.pull, CostEnv.get, ih]

/-- The renaming that sends each member to itself. -/
def FRen.id : (Δ : List FSig) → FRen Δ Δ
  | [] => .nil
  | _ :: Δ => .cons .here (FRen.id Δ).weaken

@[simp] theorem FEnv.pull_id {Δ : List FSig} (S : FEnv Δ) : S.pull (FRen.id Δ) = S := by
  induction S with
  | nil => rfl
  | cons f S ih => simp only [FRen.id, FEnv.pull, FEnv.get, FEnv.pull_weaken, ih]

@[simp] theorem CostEnv.pull_id {Δ : List FSig} (C : CostEnv Δ) : C.pull (FRen.id Δ) = C := by
  induction C with
  | nil => rfl
  | cons c C ih => simp only [FRen.id, CostEnv.pull, CostEnv.get, CostEnv.pull_weaken, ih]

/-- Weaker obligations per iteration give weaker loop obligations. -/
theorem loopSafe_imp {σ : Type} (cS bS cS' bS' : UInt64 → σ → World → Prop)
    (cond : UInt64 → σ → World → Bool × World) (body : UInt64 → σ → World → σ × World)
    (hc : ∀ i st w, cS i st w → cS' i st w) (hb : ∀ i st w, bS i st w → bS' i st w) :
    ∀ n i st w, loopSafe cS bS cond body n i st w → loopSafe cS' bS' cond body n i st w
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, _, ⟨h₁, h₂⟩ => ⟨hc _ _ _ h₁, fun h => ⟨hb _ _ _ (h₂ h).1,
      loopSafe_imp cS bS cS' bS' cond body hc hb n _ _ _ (h₂ h).2⟩⟩

/-- Moves a term to the callee list `Δ'` along `ρ`. A body carried by `callB` is moved too. -/
def Exp.rename {Δ Δ' : List FSig} (ρ : FRen Δ Δ') : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t →
    Exp Δ' Γ t
  | _, _, .atom a => .atom a
  | _, _, .let_ e₁ e₂ => .let_ (e₁.rename ρ) (e₂.rename ρ)
  | _, _, .ite c e₁ e₂ => .ite c (e₁.rename ρ) (e₂.rename ρ)
  | _, _, .prim p args => .prim p args
  | _, _, .callB n body args => .callB n (body.rename ρ) args
  | _, _, .call m args => .call (ρ.get m) args
  | _, _, .ok a => .ok a
  | _, _, .err a => .err a
  | _, _, .match_ s eE eO => .match_ s (eE.rename ρ) (eO.rename ρ)
  | _, _, .ext sig args => .ext sig args
  | _, _, .extMut sig args k => .extMut sig args (k.rename ρ)
  | _, _, .mk c args => .mk c args
  | _, _, .read p => .read p
  | _, _, .assign p a k => .assign p a (k.rename ρ)
  | _, _, .case s sp eP eQ => .case s sp (eP.rename ρ) (eQ.rename ρ)
  | _, _, .put p i a k => .put p i a (k.rename ρ)
  | _, _, .take (dflt := _) p i k => .take p i (k.rename ρ)
  | _, _, .borrowShr p b k => .borrowShr p (b.rename ρ) (k.rename ρ)
  | _, _, .borrowMut p b k => .borrowMut p (b.rename ρ) (k.rename ρ)
  | _, _, .callRefB n req b args k => .callRefB n req (b.rename ρ) args (k.rename ρ)
  | _, _, .callRef m args k => .callRef (ρ.get m) args (k.rename ρ)
  | _, _, .guard g => .guard g
  | _, _, .loop n cs init c b k => .loop n cs init (c.rename ρ) (b.rename ρ) (k.rename ρ)

section
variable {Δ Δ' : List FSig} (ρ : FRen Δ Δ') (ω : Oracle)

theorem Exp.rename_denote (S : FEnv Δ') {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) :
    ∀ (env : Env Γ) (w : World), (e.rename ρ).denote ω S env w = e.denote ω (S.pull ρ) env w := by
  induction e <;> intro env w <;> simp only [Exp.rename, Exp.denote, FEnv.pull_get, *]

theorem Exp.rename_safe (S : FEnv Δ') {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) :
    ∀ (env : Env Γ) (w : World), (e.rename ρ).safe ω S env w ↔ e.safe ω (S.pull ρ) env w := by
  induction e <;> intro env w <;>
    simp only [Exp.rename, Exp.safe, Exp.rename_denote, FEnv.pull_get, *]

theorem Exp.rename_exec (S : FEnv Δ') (κ : CostModel) (C : CostEnv Δ') {Γ : List Ty} {t : Ty}
    (e : Exp Δ Γ t) : ∀ (hb : Hb) (env : Env Γ) (w : World),
      (e.rename ρ).exec ω S κ C hb env w = e.exec ω (S.pull ρ) κ (C.pull ρ) hb env w := by
  induction e <;> intro hb env w <;>
    simp only [Exp.rename, Exp.exec, FEnv.pull_get, CostEnv.pull_get, *]

theorem Exp.rename_cost (κ : CostModel) (C : CostEnv Δ') {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) :
    ∀ (hb : Hb), (e.rename ρ).cost κ C hb = e.cost κ (C.pull ρ) hb := by
  induction e <;> intro hb <;> simp only [Exp.rename, Exp.cost, CostEnv.pull_get, *]

end

/-! ## Bodies -/

/-- A body of signature `s` with its own callee list `Δf` and the renaming that places it in `Δ`. -/
structure BodyAt (Δ : List FSig) (s : FSig) where
  Δf : List FSig
  ρ : FRen Δf Δ
  body : Exp Δf s.ps s.r

/-- The body placed in a list extended at its head. -/
def BodyAt.weaken {Δ : List FSig} {s s' : FSig} (B : BodyAt Δ s) : BodyAt (s' :: Δ) s :=
  ⟨B.Δf, B.ρ.weaken, B.body⟩

/-- The meaning of a body under an environment of the list it is placed in. -/
def BodyAt.sem (ω : Oracle) {Δ : List FSig} {s : FSig} (B : BodyAt Δ s) (T : FEnv Δ) :
    Env s.ps → World → s.r.carrier × World :=
  fun env w => B.body.denote ω (T.pull B.ρ) env w

/-- The body moved to the list it is placed in. -/
def BodyAt.term {Δ : List FSig} {s : FSig} (B : BodyAt Δ s) : Exp Δ s.ps s.r := B.body.rename B.ρ

/-- The body of the member `m`, or `none` for an import. -/
def FLib.body : {Δ : List FSig} → {s : FSig} → FLib Δi Δ → FMem s Δ → Option (BodyAt Δ s)
  | _, _, .nil, _ => none
  | _, _, .cons _ _ _ ρ b, .here => some ⟨_, ρ.weaken, b⟩
  | _, _, .cons L _ _ _ _, .there m => (L.body m).map BodyAt.weaken

theorem FLib.body_sem (ω : Oracle) {Δ : List FSig} {s : FSig} (L : FLib Δi Δ) (m : FMem s Δ)
    (S : FEnv Δi) (B : BodyAt Δ s) (h : L.body m = some B) :
    (L.sem ω S).get m = B.sem ω (L.sem ω S) := by
  induction L with
  | nil => simp [FLib.body] at h
  | cons L n s' ρ b ih =>
    cases m with
    | here =>
      simp only [FLib.body, Option.some.injEq] at h; subst h
      funext env w
      simp only [FLib.sem, FEnv.get, BodyAt.sem, FEnv.pull_weaken]
    | there m =>
      simp only [FLib.body, Option.map_eq_some_iff] at h
      obtain ⟨B', h1, rfl⟩ := h
      simp only [FLib.sem, FEnv.get]
      rw [ih m B' h1]
      funext env w
      simp only [BodyAt.sem, BodyAt.weaken, FEnv.pull_weaken]

/-! ## Maps -/

/-- Rewrites every body with `f`, which sees the library before the body. -/
def FLib.map (f : ∀ {Δ : List FSig} {s : FSig}, FLib Δi Δ → BodyAt Δ s → BodyAt Δ s) :
    {Δ : List FSig} → FLib Δi Δ → FLib Δi Δ
  | _, .nil => .nil
  | _, .cons L n s ρ b => .cons (L.map f) n s (f L ⟨_, ρ, b⟩).ρ (f L ⟨_, ρ, b⟩).body

/-- A map that keeps each body's meaning under the meaning of the library before it keeps the
meaning of the library. -/
theorem FLib.map_sem (ω : Oracle) (S : FEnv Δi)
    (f : ∀ {Δ : List FSig} {s : FSig}, FLib Δi Δ → BodyAt Δ s → BodyAt Δ s)
    (hf : ∀ {Δ : List FSig} {s : FSig} (L : FLib Δi Δ) (B : BodyAt Δ s),
      (f L B).sem ω (L.sem ω S) = B.sem ω (L.sem ω S)) {Δ : List FSig} (L : FLib Δi Δ) :
    (L.map f).sem ω S = L.sem ω S := by
  induction L with
  | nil => rfl
  | cons L n s ρ b ih =>
    simp only [FLib.map, FLib.sem, ih]
    exact congrArg (FEnv.cons · (L.sem ω S)) (hf L ⟨_, ρ, b⟩)

/-- Every body of the library meets its obligations when called with its precondition. -/
def FLib.Safe (ω : Oracle) (S : FEnv Δi) : {Δ : List FSig} → FLib Δi Δ → Prop
  | _, .nil => True
  | _, .cons L _ s ρ b => L.Safe ω S ∧ ∀ env w, s.req env → b.safe ω ((L.sem ω S).pull ρ) env w

/-- The obligations of a body of the library under the meaning of the library. -/
theorem FLib.body_safe (ω : Oracle) (S : FEnv Δi) {Δ : List FSig} {s : FSig} (L : FLib Δi Δ)
    (hL : L.Safe ω S) (m : FMem s Δ) (B : BodyAt Δ s) (h : L.body m = some B) :
    ∀ env w, s.req env → B.body.safe ω ((L.sem ω S).pull B.ρ) env w := by
  induction L with
  | nil => simp [FLib.body] at h
  | cons L n s' ρ b ih =>
    cases m with
    | here =>
      simp only [FLib.body, Option.some.injEq] at h; subst h
      simp only [FLib.sem, FEnv.pull_weaken]
      exact hL.2
    | there m =>
      simp only [FLib.body, Option.map_eq_some_iff] at h
      obtain ⟨B', h1, rfl⟩ := h
      simp only [FLib.sem, BodyAt.weaken, FEnv.pull_weaken]
      exact ih hL.1 m B' h1

/-- A map that keeps each body's meaning and, under its precondition, its obligations keeps the
safety of the library. -/
theorem FLib.map_safe (ω : Oracle) (S : FEnv Δi)
    (f : ∀ {Δ : List FSig} {s : FSig}, FLib Δi Δ → BodyAt Δ s → BodyAt Δ s)
    (hf : ∀ {Δ : List FSig} {s : FSig} (L : FLib Δi Δ) (B : BodyAt Δ s),
      (f L B).sem ω (L.sem ω S) = B.sem ω (L.sem ω S))
    (hs : ∀ {Δ : List FSig} {s : FSig} (L : FLib Δi Δ) (B : BodyAt Δ s), L.Safe ω S →
      (∀ env w, s.req env → B.body.safe ω ((L.sem ω S).pull B.ρ) env w) →
      ∀ env w, s.req env → (f L B).body.safe ω ((L.sem ω S).pull (f L B).ρ) env w)
    {Δ : List FSig} (L : FLib Δi Δ) (hL : L.Safe ω S) : (L.map f).Safe ω S := by
  induction L with
  | nil => trivial
  | cons L n s ρ b ih =>
    refine ⟨ih hL.1, ?_⟩
    rw [FLib.map_sem ω S f hf L]
    exact hs L ⟨_, ρ, b⟩ hL.1 hL.2

/-! ## Costs -/

/-- The static step bound of each body, under the bounds of the bodies before it. -/
def FLib.cost (κ : CostModel) : {Δ : List FSig} → FLib Δi Δ → CostEnv Δi → CostEnv Δ
  | _, .nil, C => C
  | _, .cons L _ _ ρ b, C => .cons (b.cost κ ((L.cost κ C).pull ρ) .copy) (L.cost κ C)

/-- A library member's bound is its body's static bound. -/
theorem FLib.body_cost (κ : CostModel) {Δ : List FSig} {s : FSig} (L : FLib Δi Δ) (m : FMem s Δ)
    (C : CostEnv Δi) (B : BodyAt Δ s) (h : L.body m = some B) :
    (L.cost κ C).get m = B.body.cost κ ((L.cost κ C).pull B.ρ) .copy := by
  induction L with
  | nil => simp [FLib.body] at h
  | cons L n s' ρ b ih =>
    cases m with
    | here =>
      simp only [FLib.body, Option.some.injEq] at h; subst h
      simp only [FLib.cost, CostEnv.get, CostEnv.pull_weaken]
    | there m =>
      simp only [FLib.body, Option.map_eq_some_iff] at h
      obtain ⟨B', h1, rfl⟩ := h
      simp only [FLib.cost, CostEnv.get, BodyAt.weaken, CostEnv.pull_weaken]
      exact ih m B' h1

end Millipede
