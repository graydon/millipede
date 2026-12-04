module

public import Millipede.Core.Cost
public import Millipede.Core.Safe

@[expose] public section

/-!
# Library bodies, renaming and maps

A library `FLib Δi fnSigs` holds each function's body typed against its own callee list and placed
by a renaming, so a pass that reads or rewrites bodies works on a `BodyAt`, which is a body with its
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

## Theorem map

`FLib.body_sem`, `FLib.body_safe` and `FLib.body_cost` give the meaning, the obligations and the
static bound of one member from its body, through the renaming lemmas `Exp.rename_denote`,
`Exp.rename_safe` and `Exp.rename_cost`. The headline theorems `FLib.map_sem` and `FLib.map_safe`
rest on them.
-/

namespace Millipede

variable {importSigs : List FSig}

/-! ## Renamings -/

@[simp] theorem CostEnv.pull_get {fnSigs fnSigs' : List FSig} (calleeCosts : CostEnv fnSigs') (fnRen : FRen fnSigs fnSigs') {s : FSig}
    (m : FMem s fnSigs) : (calleeCosts.pull fnRen).get m = calleeCosts.get (fnRen.get m) := by
  induction m with
  | here => cases fnRen; rfl
  | there k ih => cases fnRen; exact ih _

@[simp] theorem CostEnv.pull_weaken {s' : FSig} {fnSigs fnSigs' : List FSig} (c : CallCost s'.params) (calleeCosts : CostEnv fnSigs')
    (fnRen : FRen fnSigs fnSigs') : (CostEnv.cons (s := s') c calleeCosts).pull fnRen.weaken = calleeCosts.pull fnRen := by
  induction fnRen with
  | nil => rfl
  | cons m fnRen ih => simp only [FRen.weaken, CostEnv.pull, CostEnv.get, ih]

/-- The renaming that sends each member to itself. -/
def FRen.id : (fnSigs : List FSig) → FRen fnSigs fnSigs
  | [] => .nil
  | _ :: fnSigs => .cons .here (FRen.id fnSigs).weaken

@[simp] theorem FEnv.pull_id {fnSigs : List FSig} (calleeSems : FEnv fnSigs) : calleeSems.pull (FRen.id fnSigs) = calleeSems := by
  induction calleeSems with
  | nil => rfl
  | cons f calleeSems ih => simp only [FRen.id, FEnv.pull, FEnv.get, FEnv.pull_weaken, ih]

@[simp] theorem CostEnv.pull_id {fnSigs : List FSig} (calleeCosts : CostEnv fnSigs) : calleeCosts.pull (FRen.id fnSigs) = calleeCosts := by
  induction calleeCosts with
  | nil => rfl
  | cons c calleeCosts ih => simp only [FRen.id, CostEnv.pull, CostEnv.get, CostEnv.pull_weaken, ih]

/-- Moves a term to the callee list `fnSigs'` along `fnRen`. A body carried by `callB` is moved too.
-/
def Exp.rename {fnSigs fnSigs' : List FSig} (fnRen : FRen fnSigs fnSigs') : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t →
    Exp fnSigs' varTypes t
  | _, _, .atom a => .atom a
  | _, _, .let_ e₁ e₂ => .let_ (e₁.rename fnRen) (e₂.rename fnRen)
  | _, _, .ite c e₁ e₂ => .ite c (e₁.rename fnRen) (e₂.rename fnRen)
  | _, _, .prim p args => .prim p args
  | _, _, .callB n body args => .callB n (body.rename fnRen) args
  | _, _, .call m args => .call (fnRen.get m) args
  | _, _, .ok a => .ok a
  | _, _, .err a => .err a
  | _, _, .match_ s eE eO => .match_ s (eE.rename fnRen) (eO.rename fnRen)
  | _, _, .ext sig args => .ext sig args
  | _, _, .extMut sig args k => .extMut sig args (k.rename fnRen)
  | _, _, .mk c args => .mk c args
  | _, _, .read p => .read p
  | _, _, .assign p a k => .assign p a (k.rename fnRen)
  | _, _, .case s sp eP eQ => .case s sp (eP.rename fnRen) (eQ.rename fnRen)
  | _, _, .put p i a k => .put p i a (k.rename fnRen)
  | _, _, .take (dflt := _) p i k => .take p i (k.rename fnRen)
  | _, _, .borrowShr p b k => .borrowShr p (b.rename fnRen) (k.rename fnRen)
  | _, _, .borrowMut p b k => .borrowMut p (b.rename fnRen) (k.rename fnRen)
  | _, _, .borrowMut2 p b k => .borrowMut2 p (b.rename fnRen) (k.rename fnRen)
  | _, _, .callRefB n req b args k => .callRefB n req (b.rename fnRen) args (k.rename fnRen)
  | _, _, .callRef m args k => .callRef (fnRen.get m) args (k.rename fnRen)
  | _, _, .guard g => .guard g
  | _, _, .loop n cs init c b k => .loop n cs init (c.rename fnRen) (b.rename fnRen) (k.rename fnRen)

section
variable {fnSigs fnSigs' : List FSig} (fnRen : FRen fnSigs fnSigs') (oracle : Oracle)

theorem Exp.rename_denote (calleeSems : FEnv fnSigs') {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), (e.rename fnRen).denote oracle calleeSems env w = e.denote oracle (calleeSems.pull fnRen) env w := by
  induction e <;> intro env w <;> simp only [Exp.rename, Exp.denote, FEnv.pull_get, *]

theorem Exp.rename_safe (calleeSems : FEnv fnSigs') {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), (e.rename fnRen).safe oracle calleeSems env w ↔ e.safe oracle (calleeSems.pull fnRen) env w := by
  induction e <;> intro env w <;>
    simp only [Exp.rename, Exp.safe, Exp.rename_denote, FEnv.pull_get, *]

theorem Exp.rename_exec (calleeSems : FEnv fnSigs') (costModel : CostModel) (calleeCosts : CostEnv fnSigs') {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : ∀ (hb : Hb) (env : Env varTypes) (w : World),
      (e.rename fnRen).exec oracle calleeSems costModel calleeCosts hb env w = e.exec oracle (calleeSems.pull fnRen) costModel (calleeCosts.pull fnRen) hb env w := by
  induction e <;> intro hb env w <;>
    simp only [Exp.rename, Exp.exec, FEnv.pull_get, CostEnv.pull_get, *]

theorem Exp.rename_cost (costModel : CostModel) (calleeCosts : CostEnv fnSigs') {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (hb : Hb), (e.rename fnRen).cost costModel calleeCosts hb = e.cost costModel (calleeCosts.pull fnRen) hb := by
  induction e <;> intro hb <;> simp only [Exp.rename, Exp.cost, CostEnv.pull_get, *]

end

/-! ## Bodies -/

/-- A body of signature `s` with its own callee list `bodySigs` and the renaming that places it in
`fnSigs`. This is data, which `FLib.body` returns. -/
structure BodyAt (fnSigs : List FSig) (s : FSig) where
  /-- the callee list that the body is typed against -/
  bodySigs : List FSig
  /-- the renaming of the body's callees into the functions of `fnSigs` -/
  fnRen : FRen bodySigs fnSigs
  /-- the body itself -/
  body : Exp bodySigs s.params s.ret

/-- The body placed in a list extended at its head. -/
def BodyAt.weaken {fnSigs : List FSig} {s s' : FSig} (B : BodyAt fnSigs s) : BodyAt (s' :: fnSigs) s :=
  ⟨B.bodySigs, B.fnRen.weaken, B.body⟩

/-- The meaning of a body under an environment of the list it is placed in. -/
def BodyAt.sem (oracle : Oracle) {fnSigs : List FSig} {s : FSig} (B : BodyAt fnSigs s) (T : FEnv fnSigs) :
    Env s.params → World → s.ret.carrier × World :=
  fun env w => B.body.denote oracle (T.pull B.fnRen) env w

/-- The body moved to the list it is placed in. -/
def BodyAt.term {fnSigs : List FSig} {s : FSig} (B : BodyAt fnSigs s) : Exp fnSigs s.params s.ret := B.body.rename B.fnRen

/-- The body of the member `m`, or `none` for an import. -/
def FLib.body : {fnSigs : List FSig} → {s : FSig} → FLib importSigs fnSigs → FMem s fnSigs → Option (BodyAt fnSigs s)
  | _, _, .nil, _ => none
  | _, _, .cons _ _ _ fnRen b, .here => some ⟨_, fnRen.weaken, b⟩
  | _, _, .cons L _ _ _ _, .there m => (L.body m).map BodyAt.weaken

theorem FLib.body_sem (oracle : Oracle) {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (m : FMem s fnSigs)
    (calleeSems : FEnv importSigs) (B : BodyAt fnSigs s) (h : L.body m = some B) :
    (L.sem oracle calleeSems).get m = B.sem oracle (L.sem oracle calleeSems) := by
  induction L with
  | nil => simp [FLib.body] at h
  | cons L n s' fnRen b ih =>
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
def FLib.map (f : ∀ {fnSigs : List FSig} {s : FSig}, FLib importSigs fnSigs → BodyAt fnSigs s → BodyAt fnSigs s) :
    {fnSigs : List FSig} → FLib importSigs fnSigs → FLib importSigs fnSigs
  | _, .nil => .nil
  | _, .cons L n s fnRen b => .cons (L.map f) n s (f L ⟨_, fnRen, b⟩).fnRen (f L ⟨_, fnRen, b⟩).body

/-- A map that keeps each body's meaning under the meaning of the library before it keeps the
meaning of the library. -/
theorem FLib.map_sem (oracle : Oracle) (calleeSems : FEnv importSigs)
    (f : ∀ {fnSigs : List FSig} {s : FSig}, FLib importSigs fnSigs → BodyAt fnSigs s → BodyAt fnSigs s)
    (hf : ∀ {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s),
      (f L B).sem oracle (L.sem oracle calleeSems) = B.sem oracle (L.sem oracle calleeSems)) {fnSigs : List FSig} (L : FLib importSigs fnSigs) :
    (L.map f).sem oracle calleeSems = L.sem oracle calleeSems := by
  induction L with
  | nil => rfl
  | cons L n s fnRen b ih =>
    simp only [FLib.map, FLib.sem, ih]
    exact congrArg (FEnv.cons · (L.sem oracle calleeSems)) (hf L ⟨_, fnRen, b⟩)

/-- Every body of the library meets its obligations when called with its precondition. -/
def FLib.Safe (oracle : Oracle) (calleeSems : FEnv importSigs) : {fnSigs : List FSig} → FLib importSigs fnSigs → Prop
  | _, .nil => True
  | _, .cons L _ s fnRen b => L.Safe oracle calleeSems ∧ ∀ env w, s.req env → b.safe oracle ((L.sem oracle calleeSems).pull fnRen) env w

/-- The obligations of a body of the library under the meaning of the library. -/
theorem FLib.body_safe (oracle : Oracle) (calleeSems : FEnv importSigs) {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs)
    (hL : L.Safe oracle calleeSems) (m : FMem s fnSigs) (B : BodyAt fnSigs s) (h : L.body m = some B) :
    ∀ env w, s.req env → B.body.safe oracle ((L.sem oracle calleeSems).pull B.fnRen) env w := by
  induction L with
  | nil => simp [FLib.body] at h
  | cons L n s' fnRen b ih =>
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
theorem FLib.map_safe (oracle : Oracle) (calleeSems : FEnv importSigs)
    (f : ∀ {fnSigs : List FSig} {s : FSig}, FLib importSigs fnSigs → BodyAt fnSigs s → BodyAt fnSigs s)
    (hf : ∀ {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s),
      (f L B).sem oracle (L.sem oracle calleeSems) = B.sem oracle (L.sem oracle calleeSems))
    (hs : ∀ {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (B : BodyAt fnSigs s), L.Safe oracle calleeSems →
      (∀ env w, s.req env → B.body.safe oracle ((L.sem oracle calleeSems).pull B.fnRen) env w) →
      ∀ env w, s.req env → (f L B).body.safe oracle ((L.sem oracle calleeSems).pull (f L B).fnRen) env w)
    {fnSigs : List FSig} (L : FLib importSigs fnSigs) (hL : L.Safe oracle calleeSems) : (L.map f).Safe oracle calleeSems := by
  induction L with
  | nil => trivial
  | cons L n s fnRen b ih =>
    refine ⟨ih hL.1, ?_⟩
    rw [FLib.map_sem oracle calleeSems f hf L]
    exact hs L ⟨_, fnRen, b⟩ hL.1 hL.2

/-! ## Costs -/

/-- The static step bound of each body, under the bounds of the bodies before it. -/
def FLib.cost (costModel : CostModel) : {fnSigs : List FSig} → FLib importSigs fnSigs → CostEnv importSigs → CostEnv fnSigs
  | _, .nil, C => C
  | _, .cons L _ _ fnRen b, C => .consts (b.cost costModel ((L.cost costModel C).pull fnRen) .copy) (L.cost costModel C)

/-- A library member's charge is its body's static bound at every argument. -/
theorem FLib.body_cost (costModel : CostModel) {fnSigs : List FSig} {s : FSig} (L : FLib importSigs fnSigs) (m : FMem s fnSigs)
    (calleeCosts : CostEnv importSigs) (B : BodyAt fnSigs s) (h : L.body m = some B) :
    (L.cost costModel calleeCosts).get m = .const (B.body.cost costModel ((L.cost costModel calleeCosts).pull B.fnRen) .copy) := by
  induction L with
  | nil => simp [FLib.body] at h
  | cons L n s' fnRen b ih =>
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
