module

public import Millipede.Top.Ledger
public import Millipede.Compile.CostTab

@[expose] public section

/-!
# The ledger's facts with each callee of the table visited once

The static step bound, the stack bound and the extern symbols enter a callee's body at every call
site. `Ledger.Facts.ofT` gives the ledger's facts of a program from their forms with a memo, in
which each callee of the table is visited once. For a program whose call sites agree with the
table, `Ledger.Facts.ofT_eq` proves that they are `Ledger.Facts.of`, from `Program.externsT_eq`,
`Program.cExtsT_eq` and the table forms of the stack and step bounds.
-/

namespace Millipede

/-! ## The extern symbols

`Exp.externs` lists a symbol once per call path, so the list itself grows with the call tree.
`Exp.externsT` keeps each list without repeats, which is all `Program.externs` uses. -/

/-- One step of `dedup`. -/
def dedupStep (acc : List String) (x : String) : List String :=
  if acc.contains x then acc else acc ++ [x]

theorem dedup_eq (xs : List String) : dedup xs = xs.foldl dedupStep [] := rfl

theorem mem_foldl_dedupStep {x : String} : ∀ {acc : List String} (l : List String),
    x ∈ acc ∨ x ∈ l → x ∈ l.foldl dedupStep acc
  | acc, [], h => by simpa using h
  | acc, y :: l, h => by
    refine mem_foldl_dedupStep l ?_
    rcases h with h | h
    · left; unfold dedupStep; split <;> simp [h]
    · rcases List.mem_cons.1 h with rfl | h
      · left; unfold dedupStep; split <;> simp_all
      · exact .inr h

theorem foldl_dedup (acc a : List String) :
    (a.foldl dedupStep []).foldl dedupStep acc = a.foldl dedupStep acc := by
  suffices h : ∀ r : List String,
      (r.reverse.foldl dedupStep []).foldl dedupStep acc = r.reverse.foldl dedupStep acc by
    simpa using h a.reverse
  intro r
  induction r with
  | nil => rfl
  | cons x r ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← ih]
    by_cases h : (r.reverse.foldl dedupStep []).contains x = true
    · have hm : x ∈ (r.reverse.foldl dedupStep []).foldl dedupStep acc :=
        mem_foldl_dedupStep _ (.inr (by simpa using h))
      have hm' : ((r.reverse.foldl dedupStep []).foldl dedupStep acc).contains x = true := by
        simpa using hm
      simp only [dedupStep, h, hm', ↓reduceIte]
    · simp only [dedupStep, h, Bool.false_eq_true, ↓reduceIte, List.foldl_append]; rfl

theorem dedup_append (a b : List String) : dedup (a ++ b) = dedup (dedup a ++ dedup b) := by
  simp only [dedup_eq, List.foldl_append, foldl_dedup]

theorem dedup_cons (s : String) (a : List String) : dedup (s :: a) = dedup (s :: dedup a) := by
  have h := dedup_append [s] a
  simp only [List.singleton_append] at h
  rw [h]; simp [dedup, List.foldl]

theorem FM.Spec.congr {K α : Type} [BEq K] [Hashable K] {R : K → α → Prop} {x : FM K α} {v w : α}
    (h : FM.Spec R x v) (e : v = w) : FM.Spec R x w := e ▸ h

/-- The extern symbols of a term without repeats, with each callee of the table visited once. -/
def Exp.externsT (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FM String (List String)
  | _, _, .let_ e₁ e₂ => FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T e₁) (Exp.externsT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T e₁) (Exp.externsT T e₂)
  | _, _, .callB name body _ => FM.callee T name name (Exp.externsT T body)
  | _, _, .match_ _ eE eO => FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T eE) (Exp.externsT T eO)
  | _, _, .extMut sig _ k => FM.map (fun x => dedup (sig.sym :: x)) (Exp.externsT T k)
  | _, _, .assign _ _ k => FM.map id (Exp.externsT T k)
  | _, _, .case _ _ eP eQ => FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T eP) (Exp.externsT T eQ)
  | _, _, .put _ _ _ k => FM.map id (Exp.externsT T k)
  | _, _, .take (dflt := _) _ _ k => FM.map id (Exp.externsT T k)
  | _, _, .borrowShr _ body k =>
    FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T body) (Exp.externsT T k)
  | _, _, .borrowMut _ body k =>
    FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T body) (Exp.externsT T k)
  | _, _, .borrowMut2 _ body k =>
    FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T body) (Exp.externsT T k)
  | _, _, .callRefB name _ body _ k =>
    FM.bind2 (fun x y => dedup (x ++ y)) (FM.callee T name name (Exp.externsT T body))
      (Exp.externsT T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => dedup (dedup (x ++ y) ++ z)) (Exp.externsT T c) (Exp.externsT T body)
      (Exp.externsT T k)
  | _, _, e => FM.pure (dedup e.externs)

theorem Exp.externsT_spec (T : FnTable) (hT : T.Coh) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    e.Coh T → FM.Spec (FM.NameR T fun f => dedup f.body.externs) (e.externsT T) (dedup e.externs) := by
  induction e with
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m
  | callB name body args ih =>
    intro h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h
    simp only [Exp.externsT, Exp.externs]
    exact FM.callee_name_spec _ (ih hc) (Flat.coh_val (F := fun b => dedup (Exp.externs b)) hf)
  | callRefB name req body args k ihb ihk =>
    intro h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h.1
    simp only [Exp.externsT, Exp.externs]
    exact (FM.bind2_spec _ (FM.callee_name_spec _ (ihb hc)
      (Flat.coh_val (F := fun b => dedup (Exp.externs b)) hf)) (ihk h.2)).congr
      (dedup_append _ _).symm
  | loop N cs init c body k ihc ihb ihk =>
    intro h
    simp only [Exp.externsT, Exp.externs]
    refine (FM.bind3_spec _ (ihc h.1) (ihb h.2.1) (ihk h.2.2)).congr ?_
    rw [← dedup_append c.externs, ← dedup_append (c.externs ++ _)]
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ | case _ _ _ _ ih₁ ih₂
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ | borrowMut2 _ _ _ ih₁ ih₂ =>
    intro h
    simp only [Exp.externsT, Exp.externs]
    exact (FM.bind2_spec _ (ih₁ h.1) (ih₂ h.2)).congr (dedup_append _ _).symm
  | extMut sig _ _ ih =>
    intro h
    simp only [Exp.externsT, Exp.externs]
    exact (FM.map_spec _ (ih h)).congr (dedup_cons _ _).symm
  | assign _ _ _ ih | put _ _ _ _ ih | take _ _ _ ih =>
    intro h
    simp only [Exp.externsT, Exp.externs]
    exact FM.map_spec _ (ih h)
  | atom | prim | ok | err | ext | mk | read | guard =>
    intro _; simp only [Exp.externsT]; exact FM.pure_spec _

/-- `Program.externs` with each callee of the table visited once. -/
def Program.externsT (T : FnTable) (p : Program) : List String :=
  FM.run (FM.bind2 (fun x y => dedup (x ++ y)) (p.init.externsT T) (p.step.externsT T))

theorem Program.externsT_eq {T : FnTable} {p : Program} (h : p.Coh T) :
    p.externsT T = p.externs := by
  rw [Program.externsT, FM.run_eq (FM.bind2_spec _ (Exp.externsT_spec T h.1 _ h.2.1)
    (Exp.externsT_spec T h.1 _ h.2.2)), Program.externs, ← dedup_append]

/-! ## The C functions

`Exp.cExts` lists a C function once per call site, and a callee's sites enter at every call of
it. `Exp.cExtsT` computes the same list with each callee of the table visited once, keeping its
list in the memo. -/

/-- `Exp.cExts` of a term, with each callee of the table visited once. -/
def Exp.cExtsT (T : FnTable) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FM String (List (String × CExt))
  | _, _, .let_ e₁ e₂ => FM.bind2 (· ++ ·) (Exp.cExtsT T e₁) (Exp.cExtsT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 (· ++ ·) (Exp.cExtsT T e₁) (Exp.cExtsT T e₂)
  | _, _, .callB name body _ => FM.callee T name name (Exp.cExtsT T body)
  | _, _, .match_ _ eE eO => FM.bind2 (· ++ ·) (Exp.cExtsT T eE) (Exp.cExtsT T eO)
  | _, _, .extMut sig _ k => FM.map (sig.cList ++ ·) (Exp.cExtsT T k)
  | _, _, .assign _ _ k => FM.map id (Exp.cExtsT T k)
  | _, _, .case _ _ eP eQ => FM.bind2 (· ++ ·) (Exp.cExtsT T eP) (Exp.cExtsT T eQ)
  | _, _, .put _ _ _ k => FM.map id (Exp.cExtsT T k)
  | _, _, .take (dflt := _) _ _ k => FM.map id (Exp.cExtsT T k)
  | _, _, .borrowShr _ body k => FM.bind2 (· ++ ·) (Exp.cExtsT T body) (Exp.cExtsT T k)
  | _, _, .borrowMut _ body k => FM.bind2 (· ++ ·) (Exp.cExtsT T body) (Exp.cExtsT T k)
  | _, _, .borrowMut2 _ body k => FM.bind2 (· ++ ·) (Exp.cExtsT T body) (Exp.cExtsT T k)
  | _, _, .callRefB name _ body _ k =>
    FM.bind2 (· ++ ·) (FM.callee T name name (Exp.cExtsT T body)) (Exp.cExtsT T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => x ++ y ++ z) (Exp.cExtsT T c) (Exp.cExtsT T body) (Exp.cExtsT T k)
  | _, _, e => FM.pure e.cExts

theorem Exp.cExtsT_spec (T : FnTable) (hT : T.Coh) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    e.Coh T → FM.Spec (FM.NameR T fun f => f.body.cExts) (e.cExtsT T) e.cExts := by
  induction e with
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m
  | callB name body args ih =>
    intro h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h
    simp only [Exp.cExtsT, Exp.cExts]
    exact FM.callee_name_spec _ (ih hc) (Flat.coh_val (F := fun b => Exp.cExts b) hf)
  | callRefB name req body args k ihb ihk =>
    intro h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h.1
    simp only [Exp.cExtsT, Exp.cExts]
    exact FM.bind2_spec _ (FM.callee_name_spec _ (ihb hc)
      (Flat.coh_val (F := fun b => Exp.cExts b) hf)) (ihk h.2)
  | loop N cs init c body k ihc ihb ihk =>
    intro h
    simp only [Exp.cExtsT, Exp.cExts]
    exact FM.bind3_spec _ (ihc h.1) (ihb h.2.1) (ihk h.2.2)
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ | case _ _ _ _ ih₁ ih₂
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ | borrowMut2 _ _ _ ih₁ ih₂ =>
    intro h
    simp only [Exp.cExtsT, Exp.cExts]
    exact FM.bind2_spec _ (ih₁ h.1) (ih₂ h.2)
  | extMut sig _ _ ih =>
    intro h
    simp only [Exp.cExtsT, Exp.cExts]
    exact FM.map_spec _ (ih h)
  | assign _ _ _ ih | put _ _ _ _ ih | take _ _ _ ih =>
    intro h
    simp only [Exp.cExtsT, Exp.cExts]
    exact FM.map_spec _ (ih h)
  | atom | prim | ok | err | ext | mk | read | guard =>
    intro _; simp only [Exp.cExtsT]; exact FM.pure_spec _

/-- `Program.cExts` with each callee of the table visited once. -/
def Program.cExtsT (T : FnTable) (p : Program) : List (String × CExt) :=
  (FM.run (FM.bind2 (· ++ ·) (p.init.cExtsT T) (p.step.cExtsT T))).eraseDups

theorem Program.cExtsT_eq {T : FnTable} {p : Program} (h : p.Coh T) :
    p.cExtsT T = p.cExts := by
  rw [Program.cExtsT, FM.run_eq (FM.bind2_spec _ (Exp.cExtsT_spec T h.1 _ h.2.1)
    (Exp.cExtsT_spec T h.1 _ h.2.2)), Program.cExts]

/-- `Ledger.Facts.of` with each callee of the table visited once. -/
def Ledger.Facts.ofT (T : FnTable) (p : Program) (t : Target) : Ledger.Facts :=
  let L := LedgerTarget.of t
  { externs := p.externsT T, mainData := p.mainData,
    stack := p.stackOwnT T L.phi, cost0 := p.stepCostT T 0 L.kappa,
    cost1 := p.stepCostT T 1 L.kappa, cExts := p.cExtsT T }

theorem Ledger.Facts.ofT_eq {T : FnTable} {p : Program} (h : p.Coh T) (t : Target) :
    Ledger.Facts.ofT T p t = Ledger.Facts.of p t := by
  simp only [Ledger.Facts.ofT, Ledger.Facts.of, Program.externsT_eq h, Program.stackOwnT_eq h,
    Program.cExtsT_eq h,
    Program.stepCostT_eq h _ ⟨fun _ _ => ⟨0, [], 0⟩⟩]

end Millipede
