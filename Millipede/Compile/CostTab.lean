module

public import Millipede.Compile.LowerTabFold

@[expose] public section

/-!
# Step and stack bounds with each callee of the table visited once

The static step bound `Exp.cost` and the stack bound `Exp.stackBytes` enter a callee's body at
every call site. `Exp.costT` and `Exp.stackBytesT` compute them with a memo, keyed for the step
bound by the callee's name and the mode in which it hands back its result. For a term whose call
sites agree with the table, `Exp.costT_spec` and `Exp.stackBytesT_spec` prove that they are the
plain bounds.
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
def Exp.costT (κ : CostModel) (T : FnTable) : {Γ : List Ty} → {t : Ty} → Hb → Exp [] Γ t → FM CostKey Nat
  | _, _, hb, .let_ e₁ e₂ =>
    FM.bind2 (fun x y => κ.let_ + x + y) (Exp.costT κ T .copy e₁) (Exp.costT κ T hb.up e₂)
  | _, _, hb, .ite _ e₁ e₂ =>
    FM.bind2 (fun x y => κ.ite + max x y) (Exp.costT κ T hb e₁) (Exp.costT κ T hb e₂)
  | _, _, _, .callB (ps := ps) (r := r) name body _ =>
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
  | _, _, hb, .callRefB (os := os) name _ body args k =>
    FM.bind2 (fun x y => κ.call + args.cost κ + x + y)
      (FM.callee T name ⟨name, Hb.of !os.isEmpty⟩ (Exp.costT κ T (Hb.of !os.isEmpty) body))
      (Exp.costT κ T hb.up k)
  | _, _, hb, .loop (ts := ts) (s := s) n _ _ c body k =>
    FM.bind3 (fun x y z => κ.loop + s.words * κ.word + n * (κ.iter + s.words * κ.word + x + y) + z)
      (Exp.costT κ T .copy c) (Exp.costT κ T (Hb.of !ts.isEmpty) body) (Exp.costT κ T hb.up k)
  | _, _, hb, e => FM.pure (e.cost κ .nil hb)

/-- The memo of `Exp.costT` holds the step bound of the table's function in the key's mode. -/
abbrev CostKey.R (κ : CostModel) (T : FnTable) : CostKey → Nat → Prop :=
  FM.KeyR T CostKey.name fun k f => f.body.cost κ .nil k.hb

theorem Exp.costT_spec (κ : CostModel) (T : FnTable) (hT : T.Coh) {Γ : List Ty} {t : Ty}
    (e : Exp [] Γ t) : ∀ hb, e.Coh T → FM.Spec (CostKey.R κ T) (e.costT κ T hb) (e.cost κ .nil hb) := by
  induction e with
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m
  | callB name body args ih =>
    intro hb h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h
    simp only [Exp.costT, Exp.cost]
    exact FM.map_spec _ (FM.callee_key_spec name ⟨name, .copy⟩ rfl (ih _ hc)
      (Flat.coh_val (F := fun b => Exp.cost κ .nil .copy b) hf))
  | callRefB name req body args k ihb ihk =>
    intro hb h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h.1
    simp only [Exp.costT, Exp.cost]
    exact FM.bind2_spec _ (FM.callee_key_spec name ⟨name, _⟩ rfl (ihb _ hc)
      (Flat.coh_val (F := fun b => Exp.cost κ .nil _ b) hf)) (ihk _ h.2)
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
def Exp.stackBytesT (φ : FrameModel) (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp [] Γ t → FM String Nat
  | _, _, .let_ e₁ e₂ => FM.bind2 max (Exp.stackBytesT φ T e₁) (Exp.stackBytesT φ T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 max (Exp.stackBytesT φ T e₁) (Exp.stackBytesT φ T e₂)
  | _, _, .callB name body _ =>
    FM.map (φ.frame (frameWords (calleeWords body)) + ·)
      (FM.callee T name name (Exp.stackBytesT φ T body))
  | _, _, .match_ _ eE eO => FM.bind2 max (Exp.stackBytesT φ T eE) (Exp.stackBytesT φ T eO)
  | _, _, .extMut sig _ k => FM.map (max sig.cStack ·) (Exp.stackBytesT φ T k)
  | _, _, .assign _ _ k => FM.map id (Exp.stackBytesT φ T k)
  | _, _, .case _ _ eP eQ => FM.bind2 max (Exp.stackBytesT φ T eP) (Exp.stackBytesT φ T eQ)
  | _, _, .put _ _ _ k => FM.map id (Exp.stackBytesT φ T k)
  | _, _, .take (dflt := _) _ _ k => FM.map id (Exp.stackBytesT φ T k)
  | _, _, .borrowShr _ body k => FM.bind2 max (Exp.stackBytesT φ T body) (Exp.stackBytesT φ T k)
  | _, _, .borrowMut _ body k => FM.bind2 max (Exp.stackBytesT φ T body) (Exp.stackBytesT φ T k)
  | _, _, .callRefB name _ body _ k =>
    FM.bind2 (fun x y => max (φ.frame (frameWords (calleeWords body)) + x) y)
      (FM.callee T name name (Exp.stackBytesT φ T body)) (Exp.stackBytesT φ T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => max (max x y) z) (Exp.stackBytesT φ T c) (Exp.stackBytesT φ T body)
      (Exp.stackBytesT φ T k)
  | _, _, e => FM.pure (e.stackBytes φ)

theorem Exp.stackBytesT_spec (φ : FrameModel) (T : FnTable) (hT : T.Coh) :
    ∀ {Γ : List Ty} {t : Ty} (e : Exp [] Γ t), e.Coh T →
      FM.Spec (FM.NameR T fun f => f.body.stackBytes φ) (e.stackBytesT φ T) (e.stackBytes φ) := by
  open Flat in fold_spec Exp.stackBytesT Exp.stackBytes hT

/-- `Program.stackBytes` with each callee of the table visited once. -/
def Program.stackBytesT (T : FnTable) (p : Program) (φ : FrameModel) : Nat :=
  φ.frame (frameWords (max p.init.slotWords p.step.slotWords)) +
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

end Millipede
