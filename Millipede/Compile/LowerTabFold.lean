module

public import Millipede.Compile.LowerTabProof
public import Millipede.Compile.LowerLawful

@[expose] public section

/-!
# Folds over a term with each callee of the table visited once

`lower` checks `Exp.memOk` and computes `Exp.memNeed`, and `compile` checks `Exp.certified`. Each
is a fold that enters a callee's body at every call site, so it takes time proportional to the
call tree. A fold in `FM` keeps a memo from the callee names of the table to the callee's value,
and `FM.callee` computes a callee's value only when its name is new. `FM.Spec` says that a fold
step gives value `v` from every memo that is right for the table, and each fold here is proved
equal to the plain one for a term whose call sites agree with the table.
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

/-- `Exp.memOk` with each callee of the table visited once. -/
def memOkT (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp Γ t → FM String Bool
  | _, _, .let_ e₁ e₂ => FM.bind2 (· && ·) (memOkT T e₁) (memOkT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 (· && ·) (memOkT T e₁) (memOkT T e₂)
  | _, _, .call name body _ => FM.callee T name name (memOkT T body)
  | _, _, .match_ _ eE eO => FM.bind2 (· && ·) (memOkT T eE) (memOkT T eO)
  | _, _, .extMut _ args k =>
    FM.map (fun x => args.oneOut && args.memOk && decide (args.wordCount ≤ FR - REXT) && x)
      (memOkT T k)
  | _, _, .assign p _ k => FM.map (p.memOk && ·) (memOkT T k)
  | _, _, .case (t := t) _ _ eP eQ =>
    FM.bind2 (fun x y => (match t.data.shape with
     | .sum vs => decide (vs.length ≤ 2 ^ 8)
     | _ => false) && x && y) (memOkT T eP) (memOkT T eQ)
  | _, _, .put p _ _ k => FM.map (p.contig && ·) (memOkT T k)
  | _, _, .take (dflt := _) p _ k => FM.map (p.contig && ·) (memOkT T k)
  | _, _, .borrowShr p body k =>
    FM.bind2 (fun x y => p.refOk && (p.contig || body.VSafe 0 .none) && x && y)
      (memOkT T body) (memOkT T k)
  | _, _, .borrowMut (t := t) (u := u) p body k =>
    FM.bind2 (fun x y => p.refOk && (p.contig || body.VSafe 0 (borrowTl u t) && (!p.isRange || body.HB 0)) &&
      body.Conf (borrowTl u t) && x && y) (memOkT T body) (memOkT T k)
  | _, _, .callRef (r := r) name _ body args k =>
    FM.bind2 (fun x y => args.memOk && args.mutOk [] && args.viewsOk body &&
      body.Conf (callTl r args) && x && y) (FM.callee T name name (memOkT T body)) (memOkT T k)
  | _, _, .loop (s := s) N cs _ c body k =>
    FM.bind3 (fun x y z => decide (N < UInt64.size) && cs.distinct && body.Conf (loopTl s cs) && x &&
      y && z) (memOkT T c) (memOkT T body) (memOkT T k)
  | _, _, e => FM.pure e.memOk

/-- `Exp.memNeed` with each callee of the table visited once. -/
def memNeedT (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp Γ t → FM String Nat
  | _, _, .let_ (s := s) e₁ e₂ => FM.bind2 (fun x y => s.size + max x y) (memNeedT T e₁) (memNeedT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 max (memNeedT T e₁) (memNeedT T e₂)
  | _, _, .call (ps := ps) (r := r) name body _ =>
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
  | _, _, .callRef (r := r) name _ body args k =>
    FM.bind2 (fun x y => args.frame (callConv body args) + r.size + max x y) (FM.callee T name name (memNeedT T body))
      (memNeedT T k)
  | _, _, .loop (s := s) _ _ _ c body k =>
    FM.bind3 (fun x y z => s.size + max (17 + s.size + max x y) z) (memNeedT T c) (memNeedT T body)
      (memNeedT T k)
  | _, _, e => FM.pure e.memNeed

/-- `Exp.certified` with each callee of the table visited once. -/
def certifiedT (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp Γ t → FM String Bool
  | _, _, .let_ e₁ e₂ => FM.bind2 (· && ·) (certifiedT T e₁) (certifiedT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 (· && ·) (certifiedT T e₁) (certifiedT T e₂)
  | _, _, .call name body _ => FM.callee T name name (certifiedT T body)
  | _, _, .match_ _ eE eO => FM.bind2 (· && ·) (certifiedT T eE) (certifiedT T eO)
  | _, _, .extMut _ args k => FM.map (args.certified && ·) (certifiedT T k)
  | _, _, .assign p _ k => FM.map (p.certified && ·) (certifiedT T k)
  | _, _, .case _ sp eP eQ =>
    FM.bind2 (fun x y => sp.law.isSome && x && y) (certifiedT T eP) (certifiedT T eQ)
  | _, _, .put p _ _ k => FM.map (p.certified && ·) (certifiedT T k)
  | _, _, .take (dflt := _) p _ k => FM.map (p.certified && ·) (certifiedT T k)
  | _, _, .borrowShr p body k =>
    FM.bind2 (fun x y => p.certified && x && y) (certifiedT T body) (certifiedT T k)
  | _, _, .borrowMut p body k =>
    FM.bind2 (fun x y => p.certified && x && y) (certifiedT T body) (certifiedT T k)
  | _, _, .callRef name _ body args k =>
    FM.bind2 (fun x y => args.certified && x && y) (FM.callee T name name (certifiedT T body))
      (certifiedT T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => x && y && z) (certifiedT T c) (certifiedT T body) (certifiedT T k)
  | _, _, e => FM.pure e.certified

/-- The callee's body of a call site whose name is in the table is the table's. -/
theorem coh_val {T : FnTable} {α : Type} {F : ∀ {ps : List Ty} {r : Ty}, Exp ps r → α}
    {name : String} {ps : List Ty} {r : Ty} {body : Exp ps r}
    (h : ∀ f, T.get? name = some f → f = ⟨name, ps, r, body⟩) :
    ∀ f, T.get? name = some f → F f.body = F body := by
  intro f hf; rw [h f hf]

/-- The body of a call site satisfies `Exp.Coh` when the site does and the table does. -/
theorem coh_body {T : FnTable} (hT : T.Coh) {name : String} {ps : List Ty} {r : Ty} {body : Exp ps r}
    (h : match T.get? name with | some f => f = ⟨name, ps, r, body⟩ | none => body.Coh T) :
    body.Coh T ∧ ∀ f, T.get? name = some f → f = ⟨name, ps, r, body⟩ := by
  split at h
  · rename_i f hf; subst h; exact ⟨hT _ _ hf, fun f' hf' => by rw [hf] at hf'; exact (Option.some.inj hf').symm⟩
  · rename_i hf; exact ⟨h, fun f' hf' => by rw [hf] at hf'; cases hf'⟩

/-- Proves `FM.Spec` of a fold by induction on the term, as for `memOkT_spec`. -/
macro "fold_spec" fold:ident plain:ident hT:ident : tactic => `(tactic| (
  intro Γ t e
  induction e with
  | call name body args ih =>
    intro h
    obtain ⟨hb, hf⟩ := coh_body $hT h
    simp only [$fold:ident, $plain:ident]
    first
    | exact FM.callee_name_spec _ (ih hb) (coh_val hf)
    | exact FM.map_spec _ (FM.callee_name_spec _ (ih hb) (coh_val hf))
  | callRef name req body args k ihb ihk =>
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
    intro _; simp only [$fold:ident]; exact FM.pure_spec _))

theorem memOkT_spec (T : FnTable) (hT : T.Coh) : ∀ {Γ : List Ty} {t : Ty} (e : Exp Γ t), e.Coh T →
    FM.Spec (FM.NameR T fun f => f.body.memOk) (memOkT T e) e.memOk := by
  fold_spec memOkT Exp.memOk hT

theorem memNeedT_spec (T : FnTable) (hT : T.Coh) : ∀ {Γ : List Ty} {t : Ty} (e : Exp Γ t), e.Coh T →
    FM.Spec (FM.NameR T fun f => f.body.memNeed) (memNeedT T e) e.memNeed := by
  fold_spec memNeedT Exp.memNeed hT

theorem certifiedT_spec (T : FnTable) (hT : T.Coh) : ∀ {Γ : List Ty} {t : Ty} (e : Exp Γ t), e.Coh T →
    FM.Spec (FM.NameR T fun f => f.body.certified) (certifiedT T e) e.certified := by
  fold_spec certifiedT Exp.certified hT

/-- `Program.memBytes` with each callee of the table visited once. -/
def memBytesT (T : FnTable) (p : Program) : Nat :=
  FM.run (FM.bind2 (fun x y => p.State.size + max x (p.stepTmp + y)) (memNeedT T p.init)
    (memNeedT T p.step))

theorem memBytesT_eq {T : FnTable} {p : Program} (h : p.Coh T) : memBytesT T p = p.memBytes :=
  FM.run_eq (FM.bind2_spec _ (memNeedT_spec T h.1 _ h.2.1) (memNeedT_spec T h.1 _ h.2.2))

/-- `memOk` of `init` and of `step`, with each callee of the table visited once. -/
def memOkP (T : FnTable) (p : Program) : Bool :=
  FM.run (FM.bind2 (· && ·) (memOkT T p.init) (memOkT T p.step))

theorem memOkP_eq {T : FnTable} {p : Program} (h : p.Coh T) :
    memOkP T p = (p.init.memOk && p.step.memOk) :=
  FM.run_eq (FM.bind2_spec _ (memOkT_spec T h.1 _ h.2.1) (memOkT_spec T h.1 _ h.2.2))

/-- `Exp.certified` of `init` and of `step`, with each callee of the table visited once. -/
def certifiedP (T : FnTable) (p : Program) : Bool :=
  FM.run (FM.bind2 (· && ·) (certifiedT T p.init) (certifiedT T p.step))

theorem certifiedP_eq {T : FnTable} {p : Program} (h : p.Coh T) :
    certifiedP T p = (p.init.certified && p.step.certified) :=
  FM.run_eq (FM.bind2_spec _ (certifiedT_spec T h.1 _ h.2.1) (certifiedT_spec T h.1 _ h.2.2))

/-- `lower` followed by `hoist`, with each callee of the table lowered once per key. A program
that `lower` refuses is refused with `lower`'s message. -/
def lowerTab (T : FnTable) (p : Program) : Except String Tab.Prog :=
  if memOkP T p && decide (memBytesT T p < UInt64.size) then .ok (hoistTab T p)
  else (lower p).map hoist

/-- For a program whose call sites agree with the table, the table lowering is `hoist` of
`lower`. -/
theorem lowerTab_eq {T : FnTable} {p : Program} (h : p.Coh T) :
    lowerTab T p = (lower p).map hoist := by
  unfold lowerTab
  rw [memOkP_eq h, memBytesT_eq h]
  split
  · rename_i hc
    simp only [lower, hc, ite_true, Except.map, hoistTab_eq T p h]
  · rfl

end Flat

end Millipede
