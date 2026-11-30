module

public import Millipede.Compile.Lower
public import Millipede.Core.SiteFacts
public import Std.Data.HashMap

@[expose] public section

/-!
# Folds over a term with each callee of the table visited once

A fold over a Core term that enters a callee's body at every call site takes time proportional to
the call tree. A fold in `FM` keeps a memo from the callee names of the table to the callee's
value, and `FM.callee` computes a callee's value only when its name is new. `FM.Spec` says that a
fold step gives value `v` from every memo that is right for the table, and `fold_spec` proves a
fold equal to the plain one for a term whose call sites agree with the table. `memNeedT` is
`Exp.memNeed` as such a fold, which the table lowering uses for the memory need of each callee.
-/

namespace Millipede


/-- A fold step with a memo from keys of callees to their values. -/
abbrev FM (K α : Type) [BEq K] [Hashable K] := Std.HashMap K α → α × Std.HashMap K α

namespace FM

variable {K α : Type} [BEq K] [Hashable K]

def pure (a : α) : FM K α := fun m => (a, m)

def map (f : α → α) (a : FM K α) : FM K α := fun m => let r := a m; (f r.1, r.2)

def bind2 (f : α → α → α) (a b : FM K α) : FM K α := fun m =>
  let ra := a m
  let rb := b ra.2
  (f ra.1 rb.1, rb.2)

def bind3 (f : α → α → α → α) (a b c : FM K α) : FM K α := fun m =>
  let ra := a m
  let rb := b ra.2
  let rc := c rb.2
  (f ra.1 rb.1 rc.1, rc.2)

/-- The value of the callee `name` with key `k`, whose body folds by `b`: from the memo when the
name is in the table and the key was seen before, and computed otherwise. -/
def callee (T : FnTable) (name : String) (k : K) (b : FM K α) : FM K α := fun m =>
  match T.get? name with
  | none => b m
  | some _ => match m[k]? with
    | some v => (v, m)
    | none => let r := b m; (r.1, r.2.insert k r.1)

/-- Every memo entry satisfies `R`, which says what the value of a key is. -/
def Inv (R : K → α → Prop) (m : Std.HashMap K α) : Prop := ∀ k v, m[k]? = some v → R k v

/-- The fold step gives `v` from every right memo and leaves the memo right. -/
def Spec (R : K → α → Prop) (x : FM K α) (v : α) : Prop :=
  ∀ m, Inv R m → (x m).1 = v ∧ Inv R (x m).2

variable {R : K → α → Prop}

theorem pure_spec (a : α) : Spec R (pure a) a := fun _ h => ⟨rfl, h⟩

theorem map_spec (f : α → α) {a : FM K α} {va : α} (ha : Spec R a va) :
    Spec R (map f a) (f va) := fun m h => by
  obtain ⟨a1, a2⟩ := ha m h
  exact ⟨by simp only [map, a1], a2⟩

theorem bind2_spec (f : α → α → α) {a b : FM K α} {va vb : α} (ha : Spec R a va)
    (hb : Spec R b vb) : Spec R (bind2 f a b) (f va vb) := fun m h => by
  obtain ⟨a1, a2⟩ := ha m h
  obtain ⟨b1, b2⟩ := hb _ a2
  exact ⟨by simp only [bind2, a1, b1], b2⟩

theorem bind3_spec (f : α → α → α → α) {a b c : FM K α} {va vb vc : α} (ha : Spec R a va)
    (hb : Spec R b vb) (hc : Spec R c vc) : Spec R (bind3 f a b c) (f va vb vc) :=
  fun m h => by
  obtain ⟨a1, a2⟩ := ha m h
  obtain ⟨b1, b2⟩ := hb _ a2
  obtain ⟨c1, c2⟩ := hc _ b2
  exact ⟨by simp only [bind3, a1, b1, c1], c2⟩

/-- A callee's value is right when its key determines it: `v` satisfies `R` at `k`, and every
value that does is `v`. -/
theorem callee_spec [LawfulBEq K] [LawfulHashable K] {T : FnTable} (name : String) (k : K)
    {b : FM K α} {v : α} (hb : Spec R b v)
    (hv : ∀ f, T.get? name = some f → R k v ∧ ∀ w, R k w → w = v) :
    Spec R (callee T name k b) v := fun m h => by
  simp only [callee]
  split
  · exact hb m h
  · rename_i f hf
    split
    · rename_i w hw
      exact ⟨(hv f hf).2 w (h k w hw), h⟩
    · obtain ⟨b1, b2⟩ := hb m h
      refine ⟨b1, fun k' w hk => ?_⟩
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hk
      split at hk
      · rename_i he; cases eq_of_beq he; cases hk; rw [b1]; exact (hv f hf).1
      · exact b2 k' w hk

/-- Runs a fold step from the empty memo. -/
def run (x : FM K α) : α := (x ∅).1

theorem run_eq {x : FM K α} {v : α} (h : Spec R x v) : run x = v :=
  (h ∅ fun n v hn => by simp at hn).1

/-- The memo entry of key `k` is the value `val k` of the table's function of `k`'s name. -/
def KeyR (T : FnTable) (nm : K → String) (val : K → FnDef → α) (k : K) (v : α) : Prop :=
  ∀ f, T.get? (nm k) = some f → val k f = v

theorem callee_key_spec [LawfulBEq K] [LawfulHashable K] {T : FnTable} {nm : K → String}
    {val : K → FnDef → α} (name : String) (k : K) (hk : nm k = name) {b : FM K α} {v : α}
    (hb : Spec (KeyR T nm val) b v) (hv : ∀ f, T.get? name = some f → val k f = v) :
    Spec (KeyR T nm val) (callee T name k b) v :=
  callee_spec name k hb fun f hf =>
    ⟨fun f' hf' => by rw [hk, hf] at hf'; cases hf'; exact hv f hf,
     fun w hw => (hw f (hk ▸ hf)).symm.trans (hv f hf)⟩

/-- The memo of a fold keyed by callee name holds the value `val` of the table's function. -/
abbrev NameR (T : FnTable) (val : FnDef → α) : String → α → Prop := KeyR T id fun _ => val

theorem callee_name_spec {T : FnTable} {val : FnDef → α} (name : String)
    {b : FM String α} {v : α} (hb : Spec (NameR T val) b v)
    (hv : ∀ f, T.get? name = some f → val f = v) : Spec (NameR T val) (callee T name name b) v :=
  callee_key_spec name name rfl hb hv

end FM

namespace Flat

/-- `Exp.memNeed` with each callee of the table visited once. -/
def memNeedT (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FM String Nat
  | _, _, .let_ (s := s) e₁ e₂ => FM.bind2 (fun x y => s.size + max x y) (memNeedT T e₁) (memNeedT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 max (memNeedT T e₁) (memNeedT T e₂)
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    FM.map (ctxSize ps + r.size + ·) (FM.callee T name name (memNeedT T body))
  | _, _, .match_ (ε := ε) (α := α) _ eE eO =>
    FM.bind2 (fun x y => (Ty.result ε α).size + max (ε.size + x) (α.size + y)) (memNeedT T eE)
      (memNeedT T eO)
  | _, _, .extMut _ _ k => FM.map (8 + ·) (memNeedT T k)
  | _, _, .assign (t := t) _ _ k => FM.map (max t.size ·) (memNeedT T k)
  | _, _, .case (t := t) (p := pt) (q := qt) _ _ eP eQ =>
    FM.bind2 (fun x y => t.size + max (pt.size + x) (qt.size + y)) (memNeedT T eP) (memNeedT T eQ)
  | _, _, .put (t := t) _ _ _ k => FM.map (max t.size ·) (memNeedT T k)
  | _, _, .take (t := t) (dflt := _) _ _ k => FM.map (t.size + ·) (memNeedT T k)
  | _, _, .borrowShr (u := u) p body k =>
    FM.bind2 (fun x y => p.slotW + u.size + max x y) (memNeedT T body) (memNeedT T k)
  | _, _, .borrowMut (u := u) p body k =>
    FM.bind2 (fun x y => p.slotW + u.size + max x y) (memNeedT T body) (memNeedT T k)
  | _, _, .callRefB (r := r) name _ body args k =>
    FM.bind2 (fun x y => args.frame (callConv body args) + r.size + max x y) (FM.callee T name name (memNeedT T body))
      (memNeedT T k)
  | _, _, .loop (s := s) _ _ _ c body k =>
    FM.bind3 (fun x y z => s.size + max (17 + s.size + max x y) z) (memNeedT T c) (memNeedT T body)
      (memNeedT T k)
  | _, _, e => FM.pure e.memNeed


/-- The callee's body of a call site whose name is in the table is the table's. -/
theorem coh_val {T : FnTable} {α : Type} {F : ∀ {ps : List Ty} {r : Ty}, Exp [] ps r → α}
    {name : String} {ps : List Ty} {r : Ty} {body : Exp [] ps r}
    (h : ∀ f, T.get? name = some f → f = ⟨name, ps, r, body⟩) :
    ∀ f, T.get? name = some f → F f.body = F body := by
  intro f hf; rw [h f hf]

/-- The body of a call site satisfies `Exp.Coh` when the site does and the table does. -/
theorem coh_body {T : FnTable} (hT : T.Coh) {name : String} {ps : List Ty} {r : Ty} {body : Exp [] ps r}
    (h : match T.get? name with | some f => f = ⟨name, ps, r, body⟩ | none => body.Coh T) :
    body.Coh T ∧ ∀ f, T.get? name = some f → f = ⟨name, ps, r, body⟩ := by
  split at h
  · rename_i f hf; subst h; exact ⟨hT _ _ hf, fun f' hf' => by rw [hf] at hf'; exact (Option.some.inj hf').symm⟩
  · rename_i hf; exact ⟨h, fun f' hf' => by rw [hf] at hf'; cases hf'⟩

/-- Proves `FM.Spec` of a fold by induction on the term, as for `memOkT_spec`. -/
macro "fold_spec" fold:ident plain:ident hT:ident : tactic => `(tactic| (
  intro varTypes t e
  induction e with
  | callB name body args ih =>
    intro h
    obtain ⟨hb, hf⟩ := coh_body $hT h
    simp only [$fold:ident, $plain:ident]
    first
    | exact FM.callee_name_spec _ (ih hb) (coh_val hf)
    | exact FM.map_spec _ (FM.callee_name_spec _ (ih hb) (coh_val hf))
  | callRefB name req body args k ihb ihk =>
    intro h
    obtain ⟨hb, hf⟩ := coh_body $hT h.1
    simp only [$fold:ident, $plain:ident]
    exact FM.bind2_spec _ (FM.callee_name_spec _ (ihb hb) (coh_val hf)) (ihk h.2)
  | loop N cs init c body k ihc ihb ihk =>
    intro h
    simp only [$fold:ident, $plain:ident]
    exact FM.bind3_spec _ (ihc h.1) (ihb h.2.1) (ihk h.2.2)
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ | case _ _ _ _ ih₁ ih₂
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ =>
    intro h
    simp only [$fold:ident, $plain:ident]
    exact FM.bind2_spec _ (ih₁ h.1) (ih₂ h.2)
  | extMut _ _ _ ih | assign _ _ _ ih | put _ _ _ _ ih | take _ _ _ ih =>
    intro h
    simp only [$fold:ident, $plain:ident]
    exact FM.map_spec _ (ih h)
  | atom | prim | ok | err | ext | mk | read | guard =>
    intro _; simp only [$fold:ident]; exact FM.pure_spec _
  | call m _ => exact nomatch m
  | callRef m _ _ _ => exact nomatch m))


theorem memNeedT_spec (T : FnTable) (hT : T.Coh) : ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.Coh T →
    FM.Spec (FM.NameR T fun f => f.body.memNeed) (memNeedT T e) e.memNeed := by
  fold_spec memNeedT Exp.memNeed hT


end Flat

end Millipede

namespace Millipede

/-! ## The memory need as a form over the call sites

`Exp.memNeed` is built from constants by `+` and `max`, and a call site enters it through its
callee's memory need, the bytes from the callee's base pointer that the callee and its own callees
use. Because `c + max a b = max (c + a) (c + b)`, the memory need is the largest of a call-free
constant and, for each call site, the site's offset plus its callee's memory need. `MemForm`
records that constant and the sites, each with the callee's name, so a linker that knows each
callee's memory need evaluates the form without the callees' bodies. -/

/-- A memory need as a form over call sites: `base`, the bytes needed apart from the calls, and
for each call site the offset at which its callee's memory need enters and the callee's name. -/
structure MemForm where
  base : Nat
  sites : List (Nat × String)
deriving Repr, Inhabited, DecidableEq

namespace MemForm

/-- The largest of `b` and each site's offset plus the value `val` gives its callee. -/
def sitesMax (val : String → Nat) : List (Nat × String) → Nat → Nat
  | [], b => b
  | (o, n) :: l, b => max (o + val n) (sitesMax val l b)

/-- The memory need that the form gives when `val` gives each callee's memory need. -/
def eval (val : String → Nat) (f : MemForm) : Nat := sitesMax val f.sites f.base

/-- The form of a constant need. -/
def const (c : Nat) : MemForm := ⟨c, []⟩

/-- The form of one call site at offset zero. -/
def site (n : String) : MemForm := ⟨0, [(0, n)]⟩

/-- The form `f` with `k` added to its value. -/
def shift (k : Nat) (f : MemForm) : MemForm := ⟨k + f.base, f.sites.map fun (o, n) => (k + o, n)⟩

/-- The form of the larger of two needs. -/
def union (a b : MemForm) : MemForm := ⟨max a.base b.base, a.sites ++ b.sites⟩

/-- The form of the larger of `c` and the need of `f`. -/
def atLeast (c : Nat) (f : MemForm) : MemForm := ⟨max c f.base, f.sites⟩

variable (val : String → Nat)

theorem sitesMax_mono (l : List (Nat × String)) (b : Nat) : b ≤ sitesMax val l b := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => simp only [sitesMax]; omega

theorem sitesMax_max (l : List (Nat × String)) (b c : Nat) :
    sitesMax val l (max b c) = max (sitesMax val l b) c := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sitesMax, ih]; omega

@[simp] theorem eval_const (c : Nat) : (const c).eval val = c := rfl

@[simp] theorem eval_site (n : String) : (site n).eval val = val n := by
  simp [eval, site, sitesMax]

@[simp] theorem eval_shift (k : Nat) (f : MemForm) : (shift k f).eval val = k + f.eval val := by
  obtain ⟨b, l⟩ := f
  simp only [eval, shift]
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, sitesMax, ih]; omega

@[simp] theorem eval_union (a b : MemForm) : (union a b).eval val = max (a.eval val) (b.eval val) := by
  obtain ⟨ba, la⟩ := a
  obtain ⟨bb, lb⟩ := b
  simp only [eval, union]
  induction la with
  | nil =>
    simp only [List.nil_append, sitesMax]
    rw [Nat.max_comm, sitesMax_max, Nat.max_comm]
  | cons x l ih => simp only [List.cons_append, sitesMax, ih]; omega

@[simp] theorem eval_atLeast (c : Nat) (f : MemForm) : (atLeast c f).eval val = max c (f.eval val) := by
  simp only [eval, atLeast]
  rw [Nat.max_comm, sitesMax_max, Nat.max_comm]

end MemForm

/-- The memory need of a term as a form over its call sites, which does not enter callee
bodies. A call's site has offset zero, and a call by reference adds the need of its rest. -/
def Exp.memForm : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → MemForm
  | _, _, .let_ (s := s) e₁ e₂ => .shift s.size (.union e₁.memForm e₂.memForm)
  | _, _, .ite _ e₁ e₂ => .union e₁.memForm e₂.memForm
  | _, _, .callB name _ _ => .site name
  | _, _, .match_ (ε := ε) (α := α) _ eE eO =>
    .shift (Ty.result ε α).size (.union (.shift ε.size eE.memForm) (.shift α.size eO.memForm))
  | _, _, .extMut _ _ k => .shift 8 k.memForm
  | _, _, .assign (t := t) _ _ k => .atLeast t.size k.memForm
  | _, _, .case (t := t) (p := pt) (q := qt) _ _ eP eQ =>
    .shift t.size (.union (.shift pt.size eP.memForm) (.shift qt.size eQ.memForm))
  | _, _, .put (t := t) _ _ _ k => .atLeast t.size k.memForm
  | _, _, .take (t := t) (dflt := _) _ _ k => .shift t.size k.memForm
  | _, _, .borrowShr (u := u) p body k => .shift (p.slotW + u.size) (.union body.memForm k.memForm)
  | _, _, .borrowMut (u := u) p body k => .shift (p.slotW + u.size) (.union body.memForm k.memForm)
  | _, _, .callRefB (r := r) name _ body args k =>
    .union (.site name) (.shift (args.frame (Flat.callConv body args) + r.size) k.memForm)
  | _, _, .loop (s := s) _ _ _ c body k =>
    .shift s.size (.union (.shift (17 + s.size) (.union c.memForm body.memForm)) k.memForm)
  | _, _, _ => .const 0

/-- `val` gives the callee of every call site of the term its memory need, the bytes from the
callee's base pointer that the callee and its own callees use. -/
def Exp.SiteVals (val : String → Nat) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.SiteVals val ∧ e₂.SiteVals val
  | _, _, .ite _ e₁ e₂ => e₁.SiteVals val ∧ e₂.SiteVals val
  | _, _, .callB (ps := ps) (r := r) name body _ => val name = Flat.ctxSize ps + r.size + body.memNeed
  | _, _, .match_ _ eE eO => eE.SiteVals val ∧ eO.SiteVals val
  | _, _, .extMut _ _ k => k.SiteVals val
  | _, _, .assign _ _ k => k.SiteVals val
  | _, _, .case _ _ eP eQ => eP.SiteVals val ∧ eQ.SiteVals val
  | _, _, .put _ _ _ k => k.SiteVals val
  | _, _, .take (dflt := _) _ _ k => k.SiteVals val
  | _, _, .borrowShr _ body k => body.SiteVals val ∧ k.SiteVals val
  | _, _, .borrowMut _ body k => body.SiteVals val ∧ k.SiteVals val
  | _, _, .callRefB (r := r) name _ body args k =>
    val name = args.frame (Flat.callConv body args) + r.size + body.memNeed ∧ k.SiteVals val
  | _, _, .loop _ _ _ c body k => c.SiteVals val ∧ body.SiteVals val ∧ k.SiteVals val
  | _, _, _ => True

/-- The form of a term gives its memory need when `val` gives each callee's. -/
theorem Exp.memForm_eval (val : String → Nat) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    e.SiteVals val → e.memForm.eval val = e.memNeed := by
  induction e <;> intro h
  all_goals try exact nomatch ‹FMem _ []›
  all_goals simp_all [Exp.memForm, Exp.SiteVals, Exp.memNeed] <;> omega

/-- The data region's size of a program as a form over the call sites of `init` and `step`. -/
def Program.memForm (p : Program) : MemForm :=
  .shift p.State.size (.union p.init.memForm (.shift p.stepTmp p.step.memForm))

/-- The form of a program gives `Program.memBytes` when `val` gives each callee's memory need. -/
theorem Program.memForm_eval (val : String → Nat) (p : Program) (hi : p.init.SiteVals val)
    (hs : p.step.SiteVals val) : p.memForm.eval val = p.memBytes := by
  simp [Program.memForm, Program.memBytes, Exp.memForm_eval val _ hi, Exp.memForm_eval val _ hs]

end Millipede
