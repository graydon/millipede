module

public import Millipede.Core.Cost
public import Millipede.Core.Safe

@[expose] public section

/-!
# Library bodies, renamings and inline tables

A library `FLib Δi fnSigs` holds each function's body typed against its own callee list and placed
by a renaming, so a pass that reads or rewrites bodies works on a `BodyAt`, which is a body with its
callee list and its renaming into the functions before it. `FLib.body L m` returns the body of the
member `m`, or `none` when `m` is an import, whose body is in another module. `Exp.rename ρ` moves a
term to a larger callee list, and its denotation, obligations and steps are those of the original
under the environments read back through `ρ`.

`FLib.cost` folds each body's static step bound into a cost environment, so a caller is charged a
callee's bound without reading its body. An inline table (`InlTable`) gives some functions of a
callee list the body that replaces their calls. A module lists its inlined functions as `InlFn`
entries, and `FLib.importTable` reads off the entries of a library's imports.

## Theorem map

The renaming lemmas `Exp.rename_denote`, `Exp.rename_safe`, `Exp.rename_exec` and
`Exp.rename_cost` say that a renamed term has the denotation, obligations, steps and static bound
of the original under the environments read back through the renaming.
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

/-- Every body of the library meets its obligations when called with its precondition. -/
def FLib.Safe (oracle : Oracle) (calleeSems : FEnv importSigs) : {fnSigs : List FSig} → FLib importSigs fnSigs → Prop
  | _, .nil => True
  | _, .cons L _ s fnRen b => L.Safe oracle calleeSems ∧ ∀ env w, s.req env → b.safe oracle ((L.sem oracle calleeSems).pull fnRen) env w

/-! ## Costs -/

/-- The static step bound of each body, under the bounds of the bodies before it. -/
def FLib.cost (costModel : CostModel) : {fnSigs : List FSig} → FLib importSigs fnSigs → CostEnv importSigs → CostEnv fnSigs
  | _, .nil, C => C
  | _, .cons L _ _ fnRen b, C => .consts (b.cost costModel ((L.cost costModel C).pull fnRen) .copy) (L.cost costModel C)

/-! ## Inline tables -/

/-- Two members of one signature list at the same index are the same member. -/
theorem FMem.eq_of_idx : ∀ {fnSigs : List FSig} {s s' : FSig} (a : FMem s fnSigs) (b : FMem s' fnSigs),
    a.idx = b.idx → (⟨s, a⟩ : (s : FSig) × FMem s fnSigs) = ⟨s', b⟩
  | _ :: _, _, _, .here, .here, _ => rfl
  | _ :: _, _, _, .there a, .there b, h => by
    have := FMem.eq_of_idx a b (by simpa [FMem.idx] using h)
    cases this; rfl
  | _ :: _, _, _, .here, .there b, h => by simp [FMem.idx] at h
  | _ :: _, _, _, .there a, .here, h => by simp [FMem.idx] at h

/-- The first member of `fnSigs` that the renaming sends to `m`. -/
def FRen.lookup : {fnSigs fnSigs' : List FSig} → FRen fnSigs fnSigs' → {s : FSig} → FMem s fnSigs' → Option (FMem s fnSigs)
  | _, _, .nil, _, _ => none
  | _, _, .cons m' fnRen, _, m =>
    if h : m'.idx = m.idx then some (by
      have hs : _ = _ := congrArg Sigma.fst (FMem.eq_of_idx m' m h); simp only at hs; subst hs; exact .here)
    else (fnRen.lookup m).map .there

/-- The renaming `other` read back through `fnRen`, when `fnRen` reaches every member that `other`
reaches. -/
def FRen.lookupAll {fnSigs fnSigs' : List FSig} (fnRen : FRen fnSigs fnSigs') :
    {otherSigs : List FSig} → FRen otherSigs fnSigs' → Option (FRen otherSigs fnSigs)
  | _, .nil => some .nil
  | _, .cons m other => do pure (.cons (← fnRen.lookup m) (← fnRen.lookupAll other))

/-- The renaming that sends each member of `fnSigs` to the same member of `fnSigs ++ more`. -/
def FRen.inl : (fnSigs more : List FSig) → FRen fnSigs (fnSigs ++ more)
  | [], _ => .nil
  | _ :: fnSigs, more => .cons .here (FRen.inl fnSigs more).weaken

/-- The members that a renaming reaches, in order. -/
def FRen.toList : {fnSigs fnSigs' : List FSig} → FRen fnSigs fnSigs' → List ((s : FSig) × FMem s fnSigs')
  | _, _, .nil => []
  | _, _, .cons m fnRen => ⟨_, m⟩ :: fnRen.toList

/-- The renaming that reaches the members `ms`, in order. -/
def FRen.ofList {fnSigs' : List FSig} : (ms : List ((s : FSig) × FMem s fnSigs')) → FRen (ms.map (·.1)) fnSigs'
  | [] => .nil
  | m :: ms => .cons m.2 (FRen.ofList ms)

/-- The renaming of `fnSigs ++ more` that reaches the members of both renamings in turn. -/
def FRen.append {fnSigs' more : List FSig} : {fnSigs : List FSig} → FRen fnSigs fnSigs' → FRen more fnSigs' →
    FRen (fnSigs ++ more) fnSigs'
  | _, .nil, other => other
  | _, .cons m fnRen, other => .cons m (fnRen.append other)

/-- The renaming into `fnSigs'` of one into `s' :: fnSigs'` that never reaches its head. -/
def FRen.unweaken? {s' : FSig} : {fnSigs fnSigs' : List FSig} → FRen fnSigs (s' :: fnSigs') → Option (FRen fnSigs fnSigs')
  | _, _, .nil => some .nil
  | _, _, .cons .here _ => none
  | _, _, .cons (.there m) fnRen => fnRen.unweaken?.map (.cons m)

/-- For each function of the callee list `fnSigs`, the body that a call of it is replaced by, when
the function is inlined. This is data. -/
abbrev InlTable (fnSigs : List FSig) : Type 1 := ∀ {s : FSig}, FMem s fnSigs → Option (BodyAt fnSigs s)

/-- The table under which nothing is inlined. -/
def InlTable.none {fnSigs : List FSig} : InlTable fnSigs := fun _ => Option.none

/-- A function of the callee list `fnSigs` whose calls are inlined, with the body that replaces
them. This is data. -/
structure InlFn (fnSigs : List FSig) : Type 1 where
  /-- the function's signature -/
  {s : FSig}
  /-- the function -/
  mem : FMem s fnSigs
  /-- the body placed in `fnSigs` -/
  body : BodyAt fnSigs s

/-- The body of `e` when `e` is the function `m`. -/
def InlFn.at? {fnSigs : List FSig} (e : InlFn fnSigs) {s : FSig} (m : FMem s fnSigs) : Option (BodyAt fnSigs s) :=
  if h : e.mem.idx = m.idx then some (by
    have hs : _ = _ := congrArg Sigma.fst (FMem.eq_of_idx e.mem m h); simp only at hs; subst hs; exact e.body)
  else Option.none

/-- The table of the functions `es`, the first entry winning. -/
def InlTable.ofList {fnSigs : List FSig} (es : List (InlFn fnSigs)) : InlTable fnSigs := fun m => es.findSome? (·.at? m)

/-- The table of the functions below the head of `s' :: fnSigs`, each entry kept when its body does
not call the head. -/
def InlTable.tail {s' : FSig} {fnSigs : List FSig} (T : InlTable (s' :: fnSigs)) : InlTable fnSigs :=
  fun m => (T (.there m)).bind fun B => B.fnRen.unweaken?.map fun fnRen => ⟨B.bodySigs, fnRen, B.body⟩

/-- The table of the imports of library `L`, read off the table `T` of all its functions. -/
def FLib.importTable : {fnSigs : List FSig} → FLib importSigs fnSigs → InlTable fnSigs → InlTable importSigs
  | _, .nil, T => T
  | _, .cons L _ _ _ _, T => L.importTable T.tail

end Millipede
