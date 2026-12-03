module

public import Millipede.Compile.FoldMemo

@[expose] public section

/-!
# Step and stack bounds with each callee of the table visited once

The static step bound `Exp.cost` and the stack bound `Exp.stackBytes` enter a callee's body at
every call site. `Exp.costT` and `Exp.stackBytesT` compute them with a memo, keyed for the step
bound by the callee's name and the mode in which it hands back its result. For a term whose call
sites agree with the table, `Exp.costT_spec` and `Exp.stackBytesT_spec` prove that they are the
plain bounds. `Exp.ownStackBytesT` does the same for the stack measure with own data, by
`Exp.ownStackBytesT_spec`, and `Program.stackOwnT_eq` lifts it to `Program.stackOwn`.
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
def Exp.costT (costModel : CostModel) (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Hb → Exp [] varTypes t → FM CostKey Nat
  | _, _, hb, .let_ e₁ e₂ =>
    FM.bind2 (fun x y => costModel.let_ + x + y) (Exp.costT costModel T .copy e₁) (Exp.costT costModel T hb.up e₂)
  | _, _, hb, .ite _ e₁ e₂ =>
    FM.bind2 (fun x y => costModel.ite + max x y) (Exp.costT costModel T hb e₁) (Exp.costT costModel T hb e₂)
  | _, _, _, .callB (ps := ps) (r := r) name body _ =>
    FM.map (costModel.call + (ctxWords ps + r.words) * costModel.word + ·)
      (FM.callee T name ⟨name, .copy⟩ (Exp.costT costModel T .copy body))
  | _, _, hb, .match_ (ε := ε) (α := α) _ eE eO =>
    FM.bind2 (fun x y => costModel.match_ + (Ty.result ε α).words * costModel.word + max x y)
      (Exp.costT costModel T hb.up eE) (Exp.costT costModel T hb.up eO)
  | _, _, hb, .extMut _ args k => FM.map (costModel.ext + args.cost costModel + ·) (Exp.costT costModel T hb.up k)
  | _, _, hb, .assign (t := t) p _ k =>
    FM.map (costModel.mem + p.depth * costModel.place + t.words * costModel.word + ·) (Exp.costT costModel T hb k)
  | _, _, hb, .case (t := t) _ _ eP eQ =>
    FM.bind2 (fun x y => costModel.match_ + t.words * costModel.word + max x y) (Exp.costT costModel T hb.up eP)
      (Exp.costT costModel T hb.up eQ)
  | _, _, hb, .put (t := t) p _ _ k =>
    FM.map (costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + ·) (Exp.costT costModel T hb k)
  | _, _, hb, .take (t := t) (dflt := _) p _ k =>
    FM.map (costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + ·) (Exp.costT costModel T hb.up k)
  | _, _, hb, .borrowShr p body k =>
    FM.bind2 (fun x y => costModel.ref + p.depth * costModel.place + x + y) (Exp.costT costModel T .copy body)
      (Exp.costT costModel T hb.up k)
  | _, _, hb, .borrowMut p body k =>
    FM.bind2 (fun x y => costModel.ref + p.depth * costModel.place + x + y) (Exp.costT costModel T .split body)
      (Exp.costT costModel T hb.up k)
  | _, _, hb, .borrowMut2 p body k =>
    FM.bind2 (fun x y => costModel.ref + p.depth * costModel.place + x + y) (Exp.costT costModel T .split body)
      (Exp.costT costModel T hb.up k)
  | _, _, hb, .callRefB (os := os) name _ body args k =>
    FM.bind2 (fun x y => costModel.call + args.cost costModel + x + y)
      (FM.callee T name ⟨name, Hb.of !os.isEmpty⟩ (Exp.costT costModel T (Hb.of !os.isEmpty) body))
      (Exp.costT costModel T hb.up k)
  | _, _, hb, .loop (ts := ts) (s := s) n _ _ c body k =>
    FM.bind3 (fun x y z => costModel.loop + s.words * costModel.word + n * (costModel.iter + s.words * costModel.word + x + y) + z)
      (Exp.costT costModel T .copy c) (Exp.costT costModel T (Hb.of !ts.isEmpty) body) (Exp.costT costModel T hb.up k)
  | _, _, hb, e => FM.pure (e.cost costModel .nil hb)

/-- The memo of `Exp.costT` holds the step bound of the table's function in the key's mode. -/
abbrev CostKey.R (costModel : CostModel) (T : FnTable) : CostKey → Nat → Prop :=
  FM.KeyR T CostKey.name fun k f => f.body.cost costModel .nil k.hb

theorem Exp.costT_spec (costModel : CostModel) (T : FnTable) (hT : T.Coh) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : ∀ hb, e.Coh T → FM.Spec (CostKey.R costModel T) (e.costT costModel T hb) (e.cost costModel .nil hb) := by
  induction e with
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m
  | callB name body args ih =>
    intro hb h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h
    simp only [Exp.costT, Exp.cost]
    exact FM.map_spec _ (FM.callee_key_spec name ⟨name, .copy⟩ rfl (ih _ hc)
      (Flat.coh_val (F := fun b => Exp.cost costModel .nil .copy b) hf))
  | callRefB name req body args k ihb ihk =>
    intro hb h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h.1
    simp only [Exp.costT, Exp.cost]
    exact FM.bind2_spec _ (FM.callee_key_spec name ⟨name, _⟩ rfl (ihb _ hc)
      (Flat.coh_val (F := fun b => Exp.cost costModel .nil _ b) hf)) (ihk _ h.2)
  | loop N cs init c body k ihc ihb ihk =>
    intro hb h
    simp only [Exp.costT, Exp.cost]
    exact FM.bind3_spec _ (ihc _ h.1) (ihb _ h.2.1) (ihk _ h.2.2)
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ | case _ _ _ _ ih₁ ih₂
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ | borrowMut2 _ _ _ ih₁ ih₂ =>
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
def Exp.stackBytesT (frameModel : FrameModel) (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FM String Nat
  | _, _, .let_ e₁ e₂ => FM.bind2 max (Exp.stackBytesT frameModel T e₁) (Exp.stackBytesT frameModel T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 max (Exp.stackBytesT frameModel T e₁) (Exp.stackBytesT frameModel T e₂)
  | _, _, .callB name body _ =>
    FM.map (frameModel.frame (frameWords (calleeWords body)) + ·)
      (FM.callee T name name (Exp.stackBytesT frameModel T body))
  | _, _, .match_ _ eE eO => FM.bind2 max (Exp.stackBytesT frameModel T eE) (Exp.stackBytesT frameModel T eO)
  | _, _, .extMut sig _ k => FM.map (max sig.cStack ·) (Exp.stackBytesT frameModel T k)
  | _, _, .assign _ _ k => FM.map id (Exp.stackBytesT frameModel T k)
  | _, _, .case _ _ eP eQ => FM.bind2 max (Exp.stackBytesT frameModel T eP) (Exp.stackBytesT frameModel T eQ)
  | _, _, .put _ _ _ k => FM.map id (Exp.stackBytesT frameModel T k)
  | _, _, .take (dflt := _) _ _ k => FM.map id (Exp.stackBytesT frameModel T k)
  | _, _, .borrowShr _ body k => FM.bind2 max (Exp.stackBytesT frameModel T body) (Exp.stackBytesT frameModel T k)
  | _, _, .borrowMut _ body k => FM.bind2 max (Exp.stackBytesT frameModel T body) (Exp.stackBytesT frameModel T k)
  | _, _, .borrowMut2 _ body k => FM.bind2 max (Exp.stackBytesT frameModel T body) (Exp.stackBytesT frameModel T k)
  | _, _, .callRefB name _ body _ k =>
    FM.bind2 (fun x y => max (frameModel.frame (frameWords (calleeWords body)) + x) y)
      (FM.callee T name name (Exp.stackBytesT frameModel T body)) (Exp.stackBytesT frameModel T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => max (max x y) z) (Exp.stackBytesT frameModel T c) (Exp.stackBytesT frameModel T body)
      (Exp.stackBytesT frameModel T k)
  | _, _, e => FM.pure (e.stackBytes frameModel)

theorem Exp.stackBytesT_spec (frameModel : FrameModel) (T : FnTable) (hT : T.Coh) :
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.Coh T →
      FM.Spec (FM.NameR T fun f => f.body.stackBytes frameModel) (e.stackBytesT frameModel T) (e.stackBytes frameModel) := by
  open Flat in fold_spec Exp.stackBytesT Exp.stackBytes hT

/-- `Program.stackBytes` with each callee of the table visited once. -/
def Program.stackBytesT (T : FnTable) (p : Program) (frameModel : FrameModel) : Nat :=
  frameModel.frame (frameWords (max p.init.slotWords p.step.slotWords)) +
    FM.run (FM.bind2 max (p.init.stackBytesT frameModel T) (p.step.stackBytesT frameModel T))

theorem Program.stackBytesT_eq {T : FnTable} {p : Program} (h : p.Coh T) (frameModel : FrameModel) :
    p.stackBytesT T frameModel = p.stackBytes frameModel := by
  simp only [Program.stackBytesT, Program.stackBytes,
    FM.run_eq (FM.bind2_spec max (Exp.stackBytesT_spec frameModel T h.1 _ h.2.1)
      (Exp.stackBytesT_spec frameModel T h.1 _ h.2.2))]

/-- `Exp.ownStackBytes` with each callee of the table visited once. A callee's own data is a
syntactic quantity of its body that enters no callee, so it is computed directly. -/
def Exp.ownStackBytesT (frameModel : FrameModel) (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FM String Nat
  | _, _, .let_ e₁ e₂ => FM.bind2 max (Exp.ownStackBytesT frameModel T e₁) (Exp.ownStackBytesT frameModel T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 max (Exp.ownStackBytesT frameModel T e₁) (Exp.ownStackBytesT frameModel T e₂)
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    FM.map (frameModel.frame (frameWords (calleeWords body)) +
        8 * ((8 * ps.length + 8 + r.size + body.ownData + 7) / 8) + ·)
      (FM.callee T name name (Exp.ownStackBytesT frameModel T body))
  | _, _, .match_ _ eE eO => FM.bind2 max (Exp.ownStackBytesT frameModel T eE) (Exp.ownStackBytesT frameModel T eO)
  | _, _, .extMut sig _ k => FM.map (max sig.cStack ·) (Exp.ownStackBytesT frameModel T k)
  | _, _, .assign _ _ k => FM.map id (Exp.ownStackBytesT frameModel T k)
  | _, _, .case _ _ eP eQ => FM.bind2 max (Exp.ownStackBytesT frameModel T eP) (Exp.ownStackBytesT frameModel T eQ)
  | _, _, .put _ _ _ k => FM.map id (Exp.ownStackBytesT frameModel T k)
  | _, _, .take (dflt := _) _ _ k => FM.map id (Exp.ownStackBytesT frameModel T k)
  | _, _, .borrowShr _ body k => FM.bind2 max (Exp.ownStackBytesT frameModel T body) (Exp.ownStackBytesT frameModel T k)
  | _, _, .borrowMut _ body k => FM.bind2 max (Exp.ownStackBytesT frameModel T body) (Exp.ownStackBytesT frameModel T k)
  | _, _, .borrowMut2 _ body k => FM.bind2 max (Exp.ownStackBytesT frameModel T body) (Exp.ownStackBytesT frameModel T k)
  | _, _, .callRefB (r := r) name _ body args k =>
    FM.bind2 (fun x y => max (frameModel.frame (frameWords (calleeWords body)) +
        8 * ((args.ptrBytes + 8 + r.size + body.ownData + 7) / 8) + x) y)
      (FM.callee T name name (Exp.ownStackBytesT frameModel T body)) (Exp.ownStackBytesT frameModel T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => max (max x y) z) (Exp.ownStackBytesT frameModel T c) (Exp.ownStackBytesT frameModel T body)
      (Exp.ownStackBytesT frameModel T k)
  | _, _, e => FM.pure (e.ownStackBytes frameModel)

theorem Exp.ownStackBytesT_spec (frameModel : FrameModel) (T : FnTable) (hT : T.Coh) :
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.Coh T →
      FM.Spec (FM.NameR T fun f => f.body.ownStackBytes frameModel) (e.ownStackBytesT frameModel T) (e.ownStackBytes frameModel) := by
  open Flat in fold_spec Exp.ownStackBytesT Exp.ownStackBytes hT

/-- `Program.stackOwn` with each callee of the table visited once. -/
def Program.stackOwnT (T : FnTable) (p : Program) (frameModel : FrameModel) : Nat :=
  frameModel.frame (frameWords (max p.init.slotWords p.step.slotWords)) + 8 * ((p.mainData + 7) / 8) +
    FM.run (FM.bind2 max (p.init.ownStackBytesT frameModel T) (p.step.ownStackBytesT frameModel T))

theorem Program.stackOwnT_eq {T : FnTable} {p : Program} (h : p.Coh T) (frameModel : FrameModel) :
    p.stackOwnT T frameModel = p.stackOwn frameModel := by
  simp only [Program.stackOwnT, Program.stackOwn,
    FM.run_eq (FM.bind2_spec max (Exp.ownStackBytesT_spec frameModel T h.1 _ h.2.1)
      (Exp.ownStackBytesT_spec frameModel T h.1 _ h.2.2))]

/-- `Program.stepCost` with each callee of the table visited once. -/
def Program.stepCostT (T : FnTable) (p : Program) (k : Nat) (costModel : CostModel) : Nat :=
  match k with
  | 0 => FM.run (p.init.costT costModel T .copy)
  | _ + 1 => FM.run (p.step.costT costModel T p.stepHb)

theorem Program.stepCostT_eq {T : FnTable} {p : Program} (h : p.Coh T) (k : Nat) (oracle : Oracle)
    (costModel : CostModel) : p.stepCostT T k costModel = p.stepCost k oracle costModel := by
  cases k
  · exact FM.run_eq (Exp.costT_spec costModel T h.1 _ _ h.2.1)
  · exact FM.run_eq (Exp.costT_spec costModel T h.1 _ _ h.2.2)

end Millipede
