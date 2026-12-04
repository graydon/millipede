module

public import Millipede.Top.RefExtras
public import Millipede.Compile.LowerTabFold
public import Millipede.Compile.WfTab

@[expose] public section

/-!
# The checks of added functions over a table

The front checks each function it adds to a module's program (`Mod.checkExtras`) and lists the
names that their calls with reference arguments reach (`Mod.byValueCallees`). Each check walks a
body with the bodies of its callees at every call site, so a body that calls a chain of functions
takes time exponential in the chain's depth. The forms here read each callee of a table once,
keeping its value in a memo, and are proved equal to the plain checks when the table agrees with
every body that it checks.

## Theorem map

`Mod.checkExtrasT_eq` and `Mod.byValueCalleesT_eq` are the headlines. The first rests on
`Exp.wfT_eq`, which checks a body with the fast checker over the table, and on `FM.allL_spec`
with `Flat.memOkT_spec` and `Flat.certifiedT_spec`. The second rests on `FM.flatL_spec` and
`Exp.refCalleesT_spec`, the fold of `Exp.refCallees` over the table.
-/

namespace Millipede

namespace FM

universe u

variable {K : Type} [BEq K] [Hashable K] {β : Type u}

/-- Whether `g` holds of every element of `xs`, each value computed with the memo of the ones
before it. -/
def allL (xs : List β) (g : β → FM K Bool) : FM K Bool :=
  xs.foldr (fun x acc => bind2 (· && ·) (g x) acc) (pure true)

theorem allL_spec {R : K → Bool → Prop} {xs : List β} {g : β → FM K Bool} {P : β → Bool}
    (h : ∀ x ∈ xs, Spec R (g x) (P x)) : Spec R (allL xs g) (xs.all P) := by
  induction xs with
  | nil => exact pure_spec _
  | cons x xs ih =>
    simp only [allL, List.foldr_cons, List.all_cons] at ih ⊢
    exact bind2_spec _ (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The lists that `g` gives for the elements of `xs`, concatenated, each computed with the memo of
the ones before it. -/
def flatL {γ : Type} (xs : List β) (g : β → FM K (List γ)) : FM K (List γ) :=
  xs.foldr (fun x acc => bind2 (· ++ ·) (g x) acc) (pure [])

theorem flatL_spec {γ : Type} {R : K → List γ → Prop} {xs : List β} {g : β → FM K (List γ)}
    {P : β → List γ} (h : ∀ x ∈ xs, Spec R (g x) (P x)) : Spec R (flatL xs g) (xs.flatMap P) := by
  induction xs with
  | nil => exact pure_spec _
  | cons x xs ih =>
    simp only [flatL, List.foldr_cons, List.flatMap_cons] at ih ⊢
    exact bind2_spec _ (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

end FM

/-! ## The borrow checker over a table -/

/-- `Exp.wf` of a term through the fast checker, with each callee of the table checked once, and
through the checker when the fast checker does not accept the term. -/
def Exp.wfT (T : FnTable) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : Bool :=
  (e.chkWf && FM.run (e.okAllT T (varTypes.map fun _ => false))) || e.wf

/-- The borrow checker over a table agrees with the checker on a term whose call sites agree with
the table. When the fast checker accepts the term and each call site's body, the term passes the
checker (`Exp.wf_of_chk`); otherwise `Exp.wfT` is the checker itself. -/
theorem Exp.wfT_eq {T : FnTable} (hT : T.Coh) {varTypes : List Ty} {t : Ty} {e : Exp [] varTypes t}
    (h : e.Coh T) : e.wfT T = e.wf := by
  unfold Exp.wfT
  rw [FM.run_eq (Exp.okAllT_spec T hT e _ h)]
  cases hf : (e.chkWf && e.okAll (varTypes.map fun _ => false))
  · simp
  · simp only [Bool.and_eq_true] at hf
    simp [Exp.wf_of_chk e hf.1 (Exp.okAll_sound _ _ hf.2)]

/-! ## The checks of added functions -/

/-- `Mod.checkExtras` over the table `T`: the checks of `Mod.extrasNamed` and `Mod.extrasChecked`,
with each callee of `T` read once by `Exp.memOk`, `Exp.certified` and the borrow checker. -/
def Mod.checkExtrasT (T extras : FnTable) : Except String Unit :=
  if decide (extras.map (·.name)).Nodup &&
      FM.run (FM.allL extras fun (f : FnDef) => FM.map (fun b => b && f.name != "" && f.name != Mod.entrySym &&
        !f.name.toList.contains '#' && !f.name.toList.contains '%') (Flat.memOkT T f.body)) then
    if extras.all (fun f => f.body.wfT T) && FM.run (FM.allL extras fun (f : FnDef) => Flat.certifiedT T f.body) then
      pure ()
    else throw "modules: an added function's body fails the borrow checker or lacks its certificates"
  else throw "modules: two added functions with one name, or an added function the modules cannot name"

theorem Mod.all_and_split {β : Type u} (l : List β) (P Q : β → Bool) :
    (l.all fun x => P x && Q x) = (l.all P && l.all Q) := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp only [List.all_cons, ih]; cases P g <;> cases Q g <;> simp

theorem Mod.all_congr_mem {β : Type u} {l : List β} {P Q : β → Bool} (h : ∀ x ∈ l, P x = Q x) :
    l.all P = l.all Q := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons, h g List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Over a table that agrees with itself and with the body of every added function, the checks of
the added functions give the answer of `Mod.checkExtras`. -/
theorem Mod.checkExtrasT_eq {T extras : FnTable} (hT : T.Coh) (hx : ∀ f ∈ extras, f.body.Coh T) :
    Mod.checkExtrasT T extras = Mod.checkExtras extras := by
  have hm := FM.run_eq (FM.allL_spec (P := fun (f : FnDef) => f.body.memOk && f.name != "" &&
      f.name != Mod.entrySym && !f.name.toList.contains '#' && !f.name.toList.contains '%')
    (xs := extras) fun f hf => FM.map_spec (fun b => b && f.name != "" && f.name != Mod.entrySym &&
        !f.name.toList.contains '#' && !f.name.toList.contains '%')
      (Flat.memOkT_spec T hT f.body (hx f hf)))
  have hc := FM.run_eq (FM.allL_spec (P := fun (f : FnDef) => f.body.certified) (xs := extras)
    fun f hf => Flat.certifiedT_spec T hT f.body (hx f hf))
  have hw : (extras.all fun f => f.body.wfT T && f.body.certified) =
      extras.all fun f => f.body.wf && f.body.certified :=
    Mod.all_congr_mem fun f hf => by rw [Exp.wfT_eq hT (hx f hf)]
  simp only [Mod.checkExtrasT, Mod.checkExtras, Mod.extrasNamed, Mod.extrasChecked, hm, hc,
    ← Mod.all_and_split, hw]
  rfl

/-! ## The callees of reference calls -/

/-- `Exp.refCallees X` with each callee of the table `T` read once, which keeps the list of each
callee's body in a memo. -/
def Exp.refCalleesT (X T : FnTable) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FM String (List String)
  | _, _, .let_ e₁ e₂ => FM.bind2 (· ++ ·) (e₁.refCalleesT X T) (e₂.refCalleesT X T)
  | _, _, .ite _ e₁ e₂ => FM.bind2 (· ++ ·) (e₁.refCalleesT X T) (e₂.refCalleesT X T)
  | _, _, .match_ _ eE eO => FM.bind2 (· ++ ·) (eE.refCalleesT X T) (eO.refCalleesT X T)
  | _, _, .extMut _ _ k => k.refCalleesT X T
  | _, _, .callB name body _ =>
    if (X.get? name).isSome then FM.pure [] else FM.callee T name name (body.refCalleesT X T)
  | _, _, .put _ _ _ k => k.refCalleesT X T
  | _, _, .take (dflt := _) _ _ k => k.refCalleesT X T
  | _, _, .borrowShr _ body k => FM.bind2 (· ++ ·) (body.refCalleesT X T) (k.refCalleesT X T)
  | _, _, .borrowMut _ body k => FM.bind2 (· ++ ·) (body.refCalleesT X T) (k.refCalleesT X T)
  | _, _, .borrowMut2 _ body k => FM.bind2 (· ++ ·) (body.refCalleesT X T) (k.refCalleesT X T)
  | _, _, .assign _ _ k => k.refCalleesT X T
  | _, _, .case _ _ eP eQ => FM.bind2 (· ++ ·) (eP.refCalleesT X T) (eQ.refCalleesT X T)
  | _, _, .callRefB name _ body _ k =>
    FM.map (name :: ·) (FM.bind2 (· ++ ·)
      (if (X.get? name).isSome then FM.pure [] else FM.callee T name name (body.refCalleesT X T))
      (k.refCalleesT X T))
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => x ++ y ++ z) (c.refCalleesT X T) (body.refCalleesT X T) (k.refCalleesT X T)
  | _, _, _ => FM.pure []

/-- The fold of `Exp.refCallees` over a table computes it on a term whose call sites agree with
the table. -/
theorem Exp.refCalleesT_spec (X T : FnTable) (hT : T.Coh) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) :
    e.Coh T → FM.Spec (FM.NameR T fun f => f.body.refCallees X) (e.refCalleesT X T) (e.refCallees X) := by
  induction e with
  | call m _ => exact nomatch m
  | callRef m _ _ _ => exact nomatch m
  | callB name body args ih =>
    intro h
    obtain ⟨hb, hf⟩ := Flat.coh_body hT h
    simp only [Exp.refCalleesT, Exp.refCallees]
    split
    · exact FM.pure_spec _
    · exact FM.callee_name_spec _ (ih hb) (Flat.coh_val (F := fun b => Exp.refCallees X b) hf)
  | callRefB name req body args k ihb ihk =>
    intro h
    obtain ⟨hb, hf⟩ := Flat.coh_body hT h.1
    simp only [Exp.refCalleesT, Exp.refCallees]
    refine FM.map_spec _ (FM.bind2_spec _ ?_ (ihk h.2))
    split
    · exact FM.pure_spec _
    · exact FM.callee_name_spec _ (ihb hb) (Flat.coh_val (F := fun b => Exp.refCallees X b) hf)
  | loop N cs init c body k ihc ihb ihk =>
    intro h
    simp only [Exp.refCalleesT, Exp.refCallees]
    exact FM.bind3_spec _ (ihc h.1) (ihb h.2.1) (ihk h.2.2)
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ | case _ _ _ _ ih₁ ih₂
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ | borrowMut2 _ _ _ ih₁ ih₂ =>
    intro h
    simp only [Exp.refCalleesT, Exp.refCallees]
    exact FM.bind2_spec _ (ih₁ h.1) (ih₂ h.2)
  | extMut _ _ _ ih | assign _ _ _ ih | put _ _ _ _ ih | take _ _ _ ih =>
    intro h
    simp only [Exp.refCalleesT, Exp.refCallees]
    exact ih h
  | atom | prim | ok | err | ext | mk | read | guard =>
    intro _; simp only [Exp.refCalleesT, Exp.refCallees]; exact FM.pure_spec _

/-- `Mod.byValueCallees` with each callee of the table `T` read once. -/
def Mod.byValueCalleesT (T extras : FnTable) (refs : List RefDef) : List String :=
  (FM.run (FM.flatL extras fun f => f.body.refCalleesT extras T)).filter
    fun n => (RefDef.find? refs n).isNone

theorem Mod.byValueCalleesT_eq {T extras : FnTable} (hT : T.Coh) (hx : ∀ f ∈ extras, f.body.Coh T)
    (refs : List RefDef) : Mod.byValueCalleesT T extras refs = Mod.byValueCallees extras refs := by
  simp only [Mod.byValueCalleesT, Mod.byValueCallees,
    FM.run_eq (FM.flatL_spec (xs := extras) fun f hf => Exp.refCalleesT_spec extras T hT f.body (hx f hf))]

end Millipede
