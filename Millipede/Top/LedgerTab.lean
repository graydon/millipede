import Millipede.Top.Ledger
import Millipede.Compile.LowerTabFold

/-!
# The ledger's facts with each callee of the table visited once

The static step bound `Exp.cost` and the stack bound `Exp.stackBytes` enter a callee's body at
every call site. `Exp.costT` and `Exp.stackBytesT` compute them with a memo, keyed for the step
bound by the callee's name and the mode in which it hands back its result, and `Ledger.Facts.ofT`
gives the ledger's facts of a program from them. For a program whose call sites agree with the
table, `Ledger.Facts.ofT_eq` proves that they are `Ledger.Facts.of`.
-/

namespace Millipede

deriving instance Hashable for Hb

/-- A callee's step bound depends on its body and on the mode in which it hands back its
result. -/
structure CostKey where
  name : String
  hb : Hb
deriving DecidableEq, Hashable

/-- `Exp.cost` with each callee of the table visited once per mode. -/
def Exp.costT (κ : CostModel) (T : FnTable) : {Γ : List Ty} → {t : Ty} → Hb → Exp Γ t → FM CostKey Nat
  | _, _, hb, .let_ e₁ e₂ =>
    FM.bind2 (fun x y => κ.let_ + x + y) (Exp.costT κ T .copy e₁) (Exp.costT κ T hb.up e₂)
  | _, _, hb, .ite _ e₁ e₂ =>
    FM.bind2 (fun x y => κ.ite + max x y) (Exp.costT κ T hb e₁) (Exp.costT κ T hb e₂)
  | _, _, _, .call (ps := ps) (r := r) name body _ =>
    FM.map (κ.call + (ctxWords ps + r.words) * κ.word + ·)
      (FM.callee T name ⟨name, .copy⟩ (Exp.costT κ T .copy body))
  | _, _, hb, .match_ (ε := ε) (α := α) _ eE eO =>
    FM.bind2 (fun x y => κ.match_ + (Ty.result ε α).words * κ.word + max x y)
      (Exp.costT κ T hb.up eE) (Exp.costT κ T hb.up eO)
  | _, _, hb, .extMut _ args k => FM.map (κ.ext + args.cost κ + ·) (Exp.costT κ T hb.up k)
  | _, _, hb, .assign (t := t) p _ k =>
    FM.map (κ.mem + p.depth * κ.place + t.words * κ.word + ·) (Exp.costT κ T hb k)
  | _, _, hb, .case (t := t) _ _ eP eQ =>
    FM.bind2 (fun x y => κ.match_ + t.words * κ.word + max x y) (Exp.costT κ T hb.up eP)
      (Exp.costT κ T hb.up eQ)
  | _, _, hb, .put (t := t) p _ _ k =>
    FM.map (κ.mem + (p.depth + 1) * κ.place + t.words * κ.word + ·) (Exp.costT κ T hb k)
  | _, _, hb, .take (t := t) (dflt := _) p _ k =>
    FM.map (κ.mem + (p.depth + 1) * κ.place + t.words * κ.word + ·) (Exp.costT κ T hb.up k)
  | _, _, hb, .borrowShr p body k =>
    FM.bind2 (fun x y => κ.ref + p.depth * κ.place + x + y) (Exp.costT κ T .copy body)
      (Exp.costT κ T hb.up k)
  | _, _, hb, .borrowMut p body k =>
    FM.bind2 (fun x y => κ.ref + p.depth * κ.place + x + y) (Exp.costT κ T .split body)
      (Exp.costT κ T hb.up k)
  | _, _, hb, .callRef (os := os) name _ body args k =>
    FM.bind2 (fun x y => κ.call + args.cost κ + x + y)
      (FM.callee T name ⟨name, Hb.of !os.isEmpty⟩ (Exp.costT κ T (Hb.of !os.isEmpty) body))
      (Exp.costT κ T hb.up k)
  | _, _, hb, .loop (ts := ts) (s := s) n _ _ c body k =>
    FM.bind3 (fun x y z => κ.loop + s.words * κ.word + n * (κ.iter + s.words * κ.word + x + y) + z)
      (Exp.costT κ T .copy c) (Exp.costT κ T (Hb.of !ts.isEmpty) body) (Exp.costT κ T hb.up k)
  | _, _, hb, e => FM.pure (e.cost κ hb)

/-- The memo of `Exp.costT` holds the step bound of the table's function in the key's mode. -/
abbrev CostKey.R (κ : CostModel) (T : FnTable) : CostKey → Nat → Prop :=
  FM.KeyR T CostKey.name fun k f => f.body.cost κ k.hb

theorem Exp.costT_spec (κ : CostModel) (T : FnTable) (hT : T.Coh) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) : ∀ hb, e.Coh T → FM.Spec (CostKey.R κ T) (e.costT κ T hb) (e.cost κ hb) := by
  induction e with
  | call name body args ih =>
    intro hb h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h
    simp only [Exp.costT, Exp.cost]
    exact FM.map_spec _ (FM.callee_key_spec name ⟨name, .copy⟩ rfl (ih _ hc)
      (Flat.coh_val (F := fun b => Exp.cost κ .copy b) hf))
  | callRef name req body args k ihb ihk =>
    intro hb h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h.1
    simp only [Exp.costT, Exp.cost]
    exact FM.bind2_spec _ (FM.callee_key_spec name ⟨name, _⟩ rfl (ihb _ hc)
      (Flat.coh_val (F := fun b => Exp.cost κ _ b) hf)) (ihk _ h.2)
  | loop N cs init c body k ihc ihb ihk =>
    intro hb h
    simp only [Exp.costT, Exp.cost]
    exact FM.bind3_spec _ (ihc _ h.1) (ihb _ h.2.1) (ihk _ h.2.2)
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ | case _ _ _ _ ih₁ ih₂
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ =>
    intro hb h
    simp only [Exp.costT, Exp.cost]
    exact FM.bind2_spec _ (ih₁ _ h.1) (ih₂ _ h.2)
  | extMut _ _ _ ih | assign _ _ _ ih | put _ _ _ _ ih | take _ _ _ ih =>
    intro hb h
    simp only [Exp.costT, Exp.cost]
    exact FM.map_spec _ (ih _ h)
  | atom | prim | ok | err | ext | mk | read | guard =>
    intro _ _; simp only [Exp.costT]; exact FM.pure_spec _

/-- `Exp.stackBytes` with each callee of the table visited once. -/
def Exp.stackBytesT (φ : FrameModel) (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp Γ t → FM String Nat
  | _, _, .let_ e₁ e₂ => FM.bind2 max (Exp.stackBytesT φ T e₁) (Exp.stackBytesT φ T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 max (Exp.stackBytesT φ T e₁) (Exp.stackBytesT φ T e₂)
  | _, _, .call (ps := ps) name body _ =>
    FM.map (φ.frame (frameWords (ctxWords ps + body.slotWords)) + ·)
      (FM.callee T name name (Exp.stackBytesT φ T body))
  | _, _, .match_ _ eE eO => FM.bind2 max (Exp.stackBytesT φ T eE) (Exp.stackBytesT φ T eO)
  | _, _, .extMut _ _ k => FM.map id (Exp.stackBytesT φ T k)
  | _, _, .assign _ _ k => FM.map id (Exp.stackBytesT φ T k)
  | _, _, .case _ _ eP eQ => FM.bind2 max (Exp.stackBytesT φ T eP) (Exp.stackBytesT φ T eQ)
  | _, _, .put _ _ _ k => FM.map id (Exp.stackBytesT φ T k)
  | _, _, .take (dflt := _) _ _ k => FM.map id (Exp.stackBytesT φ T k)
  | _, _, .borrowShr _ body k => FM.bind2 max (Exp.stackBytesT φ T body) (Exp.stackBytesT φ T k)
  | _, _, .borrowMut _ body k => FM.bind2 max (Exp.stackBytesT φ T body) (Exp.stackBytesT φ T k)
  | _, _, .callRef (ps := ps) name _ body _ k =>
    FM.bind2 (fun x y => max (φ.frame (frameWords (ctxWords ps + body.slotWords)) + x) y)
      (FM.callee T name name (Exp.stackBytesT φ T body)) (Exp.stackBytesT φ T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => max (max x y) z) (Exp.stackBytesT φ T c) (Exp.stackBytesT φ T body)
      (Exp.stackBytesT φ T k)
  | _, _, e => FM.pure (e.stackBytes φ)

theorem Exp.stackBytesT_spec (φ : FrameModel) (T : FnTable) (hT : T.Coh) :
    ∀ {Γ : List Ty} {t : Ty} (e : Exp Γ t), e.Coh T →
      FM.Spec (FM.NameR T fun f => f.body.stackBytes φ) (e.stackBytesT φ T) (e.stackBytes φ) := by
  open Flat in fold_spec Exp.stackBytesT Exp.stackBytes hT

/-- `Program.stackBytes` with each callee of the table visited once. -/
def Program.stackBytesT (T : FnTable) (p : Program) (φ : FrameModel) : Nat :=
  φ.frame (frameWords (2 * ctxWords [p.State] + max p.init.slotWords p.step.slotWords)) +
    FM.run (FM.bind2 max (p.init.stackBytesT φ T) (p.step.stackBytesT φ T))

theorem Program.stackBytesT_eq {T : FnTable} {p : Program} (h : p.Coh T) (φ : FrameModel) :
    p.stackBytesT T φ = p.stackBytes φ := by
  simp only [Program.stackBytesT, Program.stackBytes,
    FM.run_eq (FM.bind2_spec max (Exp.stackBytesT_spec φ T h.1 _ h.2.1)
      (Exp.stackBytesT_spec φ T h.1 _ h.2.2))]

/-- `Program.stepCost` with each callee of the table visited once. -/
def Program.stepCostT (T : FnTable) (p : Program) (k : Nat) (κ : CostModel) : Nat :=
  match k with
  | 0 => FM.run (p.init.costT κ T .copy)
  | _ + 1 => FM.run (p.step.costT κ T p.stepHb)

theorem Program.stepCostT_eq {T : FnTable} {p : Program} (h : p.Coh T) (k : Nat) (ω : Oracle)
    (κ : CostModel) : p.stepCostT T k κ = p.stepCost k ω κ := by
  cases k
  · exact FM.run_eq (Exp.costT_spec κ T h.1 _ _ h.2.1)
  · exact FM.run_eq (Exp.costT_spec κ T h.1 _ _ h.2.2)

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
def Exp.externsT (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp Γ t → FM String (List String)
  | _, _, .let_ e₁ e₂ => FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T e₁) (Exp.externsT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 (fun x y => dedup (x ++ y)) (Exp.externsT T e₁) (Exp.externsT T e₂)
  | _, _, .call name body _ => FM.callee T name name (Exp.externsT T body)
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
  | _, _, .callRef name _ body _ k =>
    FM.bind2 (fun x y => dedup (x ++ y)) (FM.callee T name name (Exp.externsT T body))
      (Exp.externsT T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => dedup (dedup (x ++ y) ++ z)) (Exp.externsT T c) (Exp.externsT T body)
      (Exp.externsT T k)
  | _, _, e => FM.pure (dedup e.externs)

theorem Exp.externsT_spec (T : FnTable) (hT : T.Coh) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    e.Coh T → FM.Spec (FM.NameR T fun f => dedup f.body.externs) (e.externsT T) (dedup e.externs) := by
  induction e with
  | call name body args ih =>
    intro h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h
    simp only [Exp.externsT, Exp.externs]
    exact FM.callee_name_spec _ (ih hc) (Flat.coh_val (F := fun b => dedup (Exp.externs b)) hf)
  | callRef name req body args k ihb ihk =>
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
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ =>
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

/-- `Ledger.Facts.of` with each callee of the table visited once. -/
def Ledger.Facts.ofT (T : FnTable) (p : Program) (t : Target) : Ledger.Facts :=
  let L := LedgerTarget.of t
  { externs := p.externsT T, memBytes := Flat.memBytesT T p,
    stack := p.stackBytesT T L.phi, cost0 := p.stepCostT T 0 L.kappa,
    cost1 := p.stepCostT T 1 L.kappa }

theorem Ledger.Facts.ofT_eq {T : FnTable} {p : Program} (h : p.Coh T) (t : Target) :
    Ledger.Facts.ofT T p t = Ledger.Facts.of p t := by
  simp only [Ledger.Facts.ofT, Ledger.Facts.of, Flat.memBytesT_eq h, Program.externsT_eq h, Program.stackBytesT_eq h,
    Program.stepCostT_eq h _ ⟨fun _ _ => ⟨0, []⟩⟩]

end Millipede
