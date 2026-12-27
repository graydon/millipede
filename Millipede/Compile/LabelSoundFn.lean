module

public import Millipede.Compile.LabelSoundLock
public import Millipede.Core.LayoutProofs

/-!
# Functions the label check accepts noninterfere

`statement` proves `Millipede.LabelSound.Statement`: every function Core's label, type and borrow
checks accept noninterferes at every instantiation of its label variables. `externs_noninterfere` proves that
each extern call noninterferes for the labels the check gives it. The call shows its words and
bytes only when every parameter is public, and its answer only when its result is public. The
answer's bytes are split over the exclusive parameters at offsets that their sizes and lengths
set, which are public, so each public final value is read at the same offset in both answers.
`noninterferes_of_externs` proves the guarantee for a function from that fact.

The proof for a function reads, from the check of the function at an instantiation that agrees
with the given one on its label variables, the check of the body on the store at entry. The two
runs' stores at entry are related, since their public arguments are equal and their slice
parameters hold slices of equal lengths, and `lock` relates the stores and signals at the end. A
public result means that the body never leaves early under a secret program counter, so both runs
give the same result, and the final values of the public exclusive parameters are read from
public cells, which are equal.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree bind_eq_ok)
open Millipede.TypeSound (Each PassedFits MeaningFits)

/-! ## Instantiations -/

private theorem forM_ok {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hx => by simp at hx
  | _ :: _, h, x, hx => by
    obtain ⟨_, hu, h⟩ := bind_eq_ok h
    exact (List.mem_cons.mp hx).elim (· ▸ hu) (forM_ok h x)

private theorem mem_instantiations : ∀ (l : List Bool), l ∈ instantiations l.length
  | [] => by simp [instantiations]
  | b :: l => by
    simp only [instantiations, List.length_cons, List.mem_flatMap]
    exact ⟨l, mem_instantiations l, by cases b <;> simp⟩

private theorem any_congr {xs : List Nat} {i j : Nat → Bool} (h : ∀ v ∈ xs, i v = j v) :
    xs.any i = xs.any j := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp only [List.any_cons, h x (by simp), ih fun v hv => h v (by simp [hv])]

private theorem SigLabel.at_congr {vars : Nat} {i j : Nat → Bool} (h : ∀ v < vars, i v = j v) :
    ∀ (l : SigLabel), l.vars.all (· < vars) = true → l.at i = l.at j := fun l cl => by
  simp only [SigLabel.at]
  rw [any_congr fun v hv => h v (by simpa using List.all_eq_true.mp cl v hv)]

mutual
private theorem SigLabelTree.at_congr {vars : Nat} {i j : Nat → Bool} (h : ∀ v < vars, i v = j v) :
    ∀ (t : SigLabelTree), t.closed vars = true → t.at i = t.at j
  | .leaf l, cl => congrArg LabelTree.leaf (SigLabel.at_congr h l cl)
  | .node l fs, cl => by
    simp only [SigLabelTree.closed, Bool.and_eq_true] at cl
    simp only [SigLabelTree.at]
    rw [SigLabel.at_congr h l cl.1, SigLabelTree.atList_congr h fs cl.2]

private theorem SigLabelTree.atList_congr {vars : Nat} {i j : Nat → Bool}
    (h : ∀ v < vars, i v = j v) :
    ∀ (fs : List SigLabelTree), SigLabelTree.closedList vars fs = true →
      SigLabelTree.atList i fs = SigLabelTree.atList j fs
  | [], _ => rfl
  | f :: fs, cl => by
    simp only [SigLabelTree.closedList, Bool.and_eq_true] at cl
    simp only [SigLabelTree.atList]
    rw [SigLabelTree.at_congr h f cl.1, SigLabelTree.atList_congr h fs cl.2]
end

/-- A function's labels name only its own label variables, so they are the same at two
instantiations that agree on those. -/
public theorem FnLabels.at_congr {own : FnLabels} {i j : Nat → Bool} (closed : own.closed = true)
    (h : ∀ v < own.vars, i v = j v) : own.at i = own.at j := by
  have each : ∀ l ∈ own.resTree :: own.paramTreesList ++ own.finalTreesList, l.at i = l.at j :=
    fun l hl => SigLabelTree.at_congr h l (List.all_eq_true.mp closed l hl)
  simp only [FnLabels.at, CallLabels.mk.injEq]
  exact
    ⟨List.map_congr_left fun l hl => each l (by simp [hl]),
      List.map_congr_left fun l hl => each l (by simp [hl]), each _ (by simp), trivial⟩

private theorem fnAt_ok {labels : Callee → Option FnLabels} {f : Fn} {own : FnLabels} {inst : Nat → Bool}
    (h : fnAt labels f own inst = .ok ()) :
    own.paramTreesList.length = f.sig.params.length ∧
      own.finalTreesList = exclusiveLabels f.sig.params own.paramTreesList ∧
      slicesFit own.slices f.sig.params = true ∧
      ∃ out,
        checkLens ⟨labels, own.resTree.at inst⟩
              (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst)))
              (LabelCheck.entryLens f.sig.params) false f.body =
            .ok out ∧
          LabelTree.le out.tree (own.resTree.at inst) = true := by
  dsimp only [fnAt] at h; repeat' split at h <;> try (cases h; done)
  obtain ⟨out, ho, h⟩ := bind_eq_ok h
  split at h <;>
    first
    | (cases h; done)
    | exact ⟨by simp_all, by simp_all, by simp_all, out, ho, by simp_all⟩

/-! ## The store at entry -/

/-- The labels of a function's target cells, oldest first. -/
private def targetCells (tys : List Ty) (trees : List LabelTree) : List Cell :=
  ((tys.zip trees).filter (·.1.isByRef)).map fun pair => ⟨pair.2, false⟩

/-- The labels of a function's parameter cells, oldest first. -/
private def paramCells (tys : List Ty) (trees : List LabelTree) : List Cell :=
  (tys.zip trees).map fun pair => ⟨pair.2, pair.1.isByRef⟩

private theorem entryCells_eq (tys : List Ty) (trees : List LabelTree) :
    LabelCheck.entryCells tys trees =
      (targetCells tys trees ++ paramCells tys trees).reverse := by
  simp [LabelCheck.entryCells, targetCells, paramCells]

private theorem targetCells_byRef {ty : Ty} {tys : List Ty} {t : LabelTree} {ts : List LabelTree}
    (h : ty.isByRef = true) :
    targetCells (ty :: tys) (t :: ts) = ⟨t, false⟩ :: targetCells tys ts := by simp [targetCells, h]

private theorem targetCells_byVal {ty : Ty} {tys : List Ty} {t : LabelTree} {ts : List LabelTree}
    (h : ty.isByRef = false) : targetCells (ty :: tys) (t :: ts) = targetCells tys ts := by
  simp [targetCells, h]

/-- What the entry cells of one run hold, the target cells numbered from level `next`: a parameter
that holds no reference holds an argument, and a reference or slice parameter points at its own
target cell, which has its label. This is a `Prop`. -/
private structure EntryOk (next : Nat) (tys : List Ty) (trees : List LabelTree) (vals : List Val)
    (e : EntryCells) : Prop where
  /-- one target cell for each reference or slice parameter -/
  targets : e.targets.length = (targetCells tys trees).length
  /-- each target cell holds an argument -/
  target : ∀ v ∈ e.targets, v ∈ vals
  /-- one cell for each parameter -/
  params : e.params.length = (paramCells tys trees).length
  /-- what each parameter cell holds -/
  param :
    ∀ (k : Nat) (c : Cell) (v : Val),
      (paramCells tys trees)[k]? = some c →
        e.params[k]? = some v →
        (c.ref = false → v ∈ vals) ∧
          (c.ref = true →
            ∃ j,
              v.target = some ⟨next + j, []⟩ ∧
                (targetCells tys trees)[j]? = some ⟨c.label, false⟩)

private theorem EntryOk.byRef {next : Nat} {tys : List Ty} {ts : List LabelTree} {vals : List Val}
    {e : EntryCells} {ty : Ty} {t : LabelTree} {v p : Val} (ok : EntryOk (next + 1) tys ts vals e)
    (byRef : ty.isByRef = true) (points : p.target = some ⟨next, []⟩) :
    EntryOk next (ty :: tys) (t :: ts) (v :: vals) ⟨p :: e.params, v :: e.targets⟩ := by
  refine
    ⟨by
      rw [targetCells_byRef byRef]; simp [ok.targets], fun _ hw =>
      (List.mem_cons.mp hw).elim (· ▸ .head _) fun hw => .tail _ (ok.target _ hw), by
      have := ok.params; simp [paramCells] at this ⊢; omega, fun k c w hc hw => ?_⟩
  rw [targetCells_byRef byRef]
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw;
    subst hc hw; exact ⟨by simp [byRef], fun _ => ⟨0, points, rfl⟩⟩
  | succ k =>
    obtain ⟨byVal, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw)
    exact
      ⟨fun r => .tail _ (byVal r), fun r =>
        let ⟨j, pt, hj⟩ := ref r
        ⟨j + 1, by rw [pt, show next + 1 + j = next + (j + 1) by omega], by simpa using hj⟩⟩

private theorem EntryOk.byVal {next : Nat} {tys : List Ty} {ts : List LabelTree} {vals : List Val}
    {e : EntryCells} {ty : Ty} {t : LabelTree} {v : Val} (ok : EntryOk next tys ts vals e)
    (byVal : ty.isByRef = false) :
    EntryOk next (ty :: tys) (t :: ts) (v :: vals) ⟨v :: e.params, e.targets⟩ := by
  refine
    ⟨by
      rw [targetCells_byVal byVal]; exact ok.targets, fun _ hw => .tail _ (ok.target _ hw), by
      have := ok.params; simp [paramCells] at this ⊢; omega, fun k c w hc hw => ?_⟩
  rw [targetCells_byVal byVal]
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw;
    subst hc hw; exact ⟨fun _ => .head _, by simp [byVal]⟩
  | succ k =>
    obtain ⟨bv, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw);
    exact ⟨fun r => .tail _ (bv r), ref⟩

private theorem agree_cons {cs : List Cell} {xs ys : List Val} {c₀ : Cell} {a b : Val}
    (h₀ : ValAgree c₀.label a b)
    (h : ∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
      cs[j]? = some c → xs[j]? = some v₁ → ys[j]? = some v₂ → ValAgree c.label v₁ v₂) :
    ∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
      (c₀ :: cs)[j]? = some c → (a :: xs)[j]? = some v₁ → (b :: ys)[j]? = some v₂ →
        ValAgree c.label v₁ v₂
  | 0, c, v₁, v₂, hc, h₁, h₂ => by
    simp at hc h₁ h₂; subst hc h₁ h₂; exact h₀
  | j + 1, c, v₁, v₂, hc, h₁, h₂ => by
    simpa using h j c v₁ v₂ (by simpa using hc) (by simpa using h₁) (by simpa using h₂)

private theorem PublicAgree.cons {t : LabelTree} {ts : List LabelTree} {v₁ v₂ : Val}
    {vs₁ vs₂ : List Val} (head : ValAgree t v₁ v₂) (tail : PublicAgree ts vs₁ vs₂) :
    PublicAgree (t :: ts) (v₁ :: vs₁) (v₂ :: vs₂) :=
  ⟨by simp [tail.1], fun k t' hk v₁' v₂' h₁ h₂ => by
    cases k with
    | zero => simp at hk h₁ h₂; subst hk h₁ h₂; exact head
    | succ k => exact tail.2 k t' (by simpa using hk) v₁' v₂' (by simpa using h₁) (by simpa using h₂)⟩

private theorem ShapeAgree.tail {b : Bool} {bs : List Bool} {v₁ v₂ : Val} {vs₁ vs₂ : List Val}
    (h : ShapeAgree (b :: bs) (v₁ :: vs₁) (v₂ :: vs₂)) : ShapeAgree bs vs₁ vs₂ :=
  fun k e₁ e₂ hk h₁ h₂ =>
  h (k + 1) e₁ e₂ (by simpa using hk) (by simpa using h₁) (by simpa using h₂)

/-- What `Core.entryCells` puts in the cell of a reference or slice parameter whose target cell is
at level `next`. -/
private def entryParam (ty : Ty) (next : Nat) (v : Val) : Val :=
  match ty, v with
  | .slice _ _, .agg elems => .slice ⟨next, []⟩ 0 elems.length
  | _, _ => .ref ⟨next, []⟩

private theorem entryParam_target (ty : Ty) (next : Nat) (v : Val) :
    (entryParam ty next v).target = some ⟨next, []⟩ := by
  unfold entryParam; split <;> rfl

private theorem entryCells_cons {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {next : Nat}
    {e : EntryCells} (h : Core.entryCells (ty :: tys) (v :: vs) next = some e) :
    (ty.isByRef = true ∧
        (Inline.isSlice ty = true → ∃ elems, v = .agg elems) ∧
        ∃ l,
          Core.entryCells tys vs (next + 1) = some l ∧
            e = ⟨entryParam ty next v :: l.params, v :: l.targets⟩) ∨
      (ty.isByRef = false ∧
        ∃ l, Core.entryCells tys vs next = some l ∧ e = ⟨v :: l.params, l.targets⟩) := by
  simp only [Core.entryCells] at h
  split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h <;> obtain ⟨l, hl, rfl⟩ := h
  · exact .inl ⟨rfl, nofun, l, hl, rfl⟩
  · exact .inl ⟨rfl, fun _ => ⟨_, rfl⟩, l, hl, rfl⟩
  · exact .inr ⟨by cases ty <;> simp_all [Ty.isByRef], l, hl, rfl⟩

/-- **Two runs' entry cells**: the entry cells of two runs whose arguments agree on the public
parameters and on the lengths of the slices hold what `EntryOk` says, agree on the public cells,
and give every slice parameter a slice of the same length in both runs. -/
private theorem entry_rel {tys : List Ty} :
    ∀ {trees : List LabelTree} {vals₁ vals₂ : List Val} {next : Nat} {e₁ e₂ : EntryCells},
      trees.length = tys.length →
        PublicAgree trees vals₁ vals₂ →
        ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ →
        (∀ v ∈ vals₁, refFree v = true) →
        (∀ v ∈ vals₂, refFree v = true) →
        Core.entryCells tys vals₁ next = some e₁ →
        Core.entryCells tys vals₂ next = some e₂ →
        EntryOk next tys trees vals₁ e₁ ∧
          EntryOk next tys trees vals₂ e₂ ∧
          (∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
            (targetCells tys trees)[j]? = some c →
              e₁.targets[j]? = some v₁ → e₂.targets[j]? = some v₂ → ValAgree c.label v₁ v₂) ∧
          (∀ (k : Nat) (c : Cell),
            (paramCells tys trees)[k]? = some c →
              (c.ref = true → e₁.params[k]? = e₂.params[k]?) ∧
                (c.ref = false → ∀ v₁ v₂, e₁.params[k]? = some v₁ → e₂.params[k]? = some v₂ → ValAgree c.label v₁ v₂)) ∧
          (∀ (k : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
            e₁.params[k]? = some (.slice a₁ s₁ n₁) →
              e₂.params[k]? = some (.slice a₂ s₂ n₂) → n₁ = n₂) := by
  induction tys with
  | nil =>
    intro trees vals₁ vals₂ next e₁ e₂ len _ _ _ _ h₁ h₂
    cases vals₁ <;> cases vals₂ <;> simp [Core.entryCells] at h₁ h₂; subst h₁ h₂
    obtain rfl : trees = [] := List.eq_nil_of_length_eq_zero len
    exact
      ⟨⟨rfl, by simp, rfl, by simp [paramCells]⟩, ⟨rfl, by simp, rfl, by simp [paramCells]⟩, by
        simp [targetCells], by simp [paramCells], by simp⟩
  | cons ty tys ih =>
    intro trees vals₁ vals₂ next e₁ e₂ len agree shape free₁ free₂ h₁ h₂
    rcases trees with _ | ⟨t, ts⟩; · simp at len
    rcases vals₁ with _ | ⟨v₁, vs₁⟩; · cases h₁
    rcases vals₂ with _ | ⟨v₂, vs₂⟩; · cases h₂
    have same := PublicAgree.head agree
    have ih' {next l₁ l₂} (hl₁ : Core.entryCells tys vs₁ next = some l₁)
      (hl₂ : Core.entryCells tys vs₂ next = some l₂) :=
      ih (by simpa using len) (PublicAgree.tail agree) (ShapeAgree.tail shape)
        (fun v hv => free₁ v (.tail _ hv)) (fun v hv => free₂ v (.tail _ hv)) hl₁ hl₂
    rcases entryCells_cons h₁ with ⟨br, _, l₁, hl₁, rfl⟩ | ⟨br, l₁, hl₁, rfl⟩
    · obtain ⟨-, agg₂, l₂, hl₂, rfl⟩ :=
        (entryCells_cons h₂).resolve_right fun ⟨b, _⟩ => by simp [br] at b
      obtain ⟨ok₁, ok₂, st, sp, sl⟩ := ih' hl₁ hl₂
      have paramSame : entryParam ty next v₁ = entryParam ty next v₂ := by
        cases ty <;> simp only [entryParam]
        case slice =>
          have ⟨elems₁, hv₁⟩ : ∃ elems₁, v₁ = .agg elems₁ := by
            have := entryCells_cons h₁
            rcases this with ⟨_, agg₁, _⟩ | ⟨b, _⟩
            · exact agg₁ rfl
            · simp [br] at b
          obtain ⟨elems₂, hv₂⟩ := agg₂ rfl
          subst hv₁ hv₂
          have hlen := shape 0 elems₁ elems₂ (by simp [Inline.isSlice]) rfl rfl
          simp [hlen]
        all_goals rfl
      refine
        ⟨ok₁.byRef br (entryParam_target ..), ok₂.byRef br (entryParam_target ..), by
          rw [targetCells_byRef br]; exact agree_cons same st,
          fun k c hc => by
            cases k with
            | zero =>
              simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
                Option.some.injEq] at hc
              subst hc
              exact ⟨fun _ => by simp [paramSame], fun h => by simp [br] at h⟩
            | succ k => exact sp k c (by simpa [paramCells] using hc),
          fun k a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at g₁ g₂
        unfold entryParam at g₁; split at g₁ <;> simp only [Val.slice.injEq, reduceCtorEq] at g₁
        obtain ⟨elems₂, rfl⟩ := agg₂ rfl; simp only [entryParam, Val.slice.injEq] at g₂
        rw [← g₁.2.2, ← g₂.2.2]; exact shape 0 _ elems₂ (by simp [Inline.isSlice]) rfl rfl
      | succ k => exact sl k a₁ a₂ s₁ s₂ n₁ n₂ (by simpa using g₁) (by simpa using g₂)
    · obtain ⟨-, l₂, hl₂, rfl⟩ := (entryCells_cons h₂).resolve_left fun ⟨b, _⟩ => by simp [br] at b
      obtain ⟨ok₁, ok₂, st, sp, sl⟩ := ih' hl₁ hl₂
      refine
        ⟨ok₁.byVal br, ok₂.byVal br, by
          rw [targetCells_byVal br]; exact st,
          fun k c hc => by
            cases k with
            | zero =>
              simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
                Option.some.injEq] at hc
              subst hc
              exact ⟨fun h => by simp [br] at h, fun _ v₁' v₂' h₁' h₂' => by
                simp at h₁' h₂'; subst h₁' h₂'; exact same⟩
            | succ k => exact sp k c (by simpa [paramCells] using hc),
          fun k a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ =>
          ?_⟩
      cases k with
      | zero =>
        have hv₁ := free₁ v₁ (.head _); simp at g₁; rw [g₁] at hv₁;
        simp [Borrow.NoAlias.pointsBelow] at hv₁
      | succ k => exact sl k a₁ a₂ s₁ s₂ n₁ n₂ (by simpa using g₁) (by simpa using g₂)

/-- What cells hold, level by level from the oldest: a cell without references holds a value
without one, and a reference or slice points into an older cell that holds no reference and has
its label, as `CellOk` says. This is a `Prop`. -/
private def LevelsOk (cs : List Cell) (vs : List Val) : Prop :=
  ∀ (lvl : Nat) (c : Cell) (v : Val),
    cs[lvl]? = some c →
      vs[lvl]? = some v →
      (c.ref = false → refFree v = true) ∧
        (c.ref = true →
          ∃ path, v.target = some path ∧ path.sel = [] ∧ path.root < lvl ∧ cs[path.root]? = some ⟨c.label, false⟩)

private theorem holds_levels {cs : List Cell} {vs : List Val} {w : World} {n : Nat}
    (len : vs.length = cs.length) (ok : LevelsOk cs vs) : Holds cs.reverse ⟨vs.reverse, w, n⟩ := by
  refine ⟨by simp [len], fun idx c v hc hv => ?_⟩
  have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
  rw [List.getElem?_reverse (by simpa using lt)] at hc
  rw [List.getElem?_reverse (by simpa [len] using lt), len] at hv
  obtain ⟨free, ref⟩ := ok _ c v hc hv
  refine
    ⟨free, fun r =>
      let ⟨path, points, psel, below, label⟩ := ref r;
      ⟨path, ⟨c.label, false⟩, points, by
        simp; omega, by
        rw [List.getElem?_reverse
            (by
              simp; omega),
          List.length_reverse,
          show cs.length - 1 - (cs.length - 1 - path.root) = path.root by omega];
        exact label, rfl, by simp [psel, LabelTree.atPath]⟩⟩

private theorem rel_levels {labels : Callee → Option FnLabels} {cs : List Cell} {vs₁ vs₂ : List Val}
    {w₁ w₂ : World} (len₁ : vs₁.length = cs.length) (len₂ : vs₂.length = cs.length)
    (ok₁ : LevelsOk cs vs₁) (ok₂ : LevelsOk cs vs₂)
    (same :
      ∀ (lvl : Nat) (c : Cell),
        cs[lvl]? = some c →
          (c.ref = true → c.label.allSecret = false → vs₁[lvl]? = vs₂[lvl]?) ∧
            (c.ref = false → ∀ v₁ v₂, vs₁[lvl]? = some v₁ → vs₂[lvl]? = some v₂ → ValAgree c.label v₁ v₂))
    (slice :
      ∀ (lvl : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
        vs₁[lvl]? = some (.slice a₁ s₁ n₁) → vs₂[lvl]? = some (.slice a₂ s₂ n₂) → n₁ = n₂)
    (world : publicTrace labels w₁ = publicTrace labels w₂) :
    Rel labels cs.reverse ⟨vs₁.reverse, w₁, 0⟩ ⟨vs₂.reverse, w₂, 0⟩ := by
  refine
    ⟨holds_levels len₁ ok₁, holds_levels len₂ ok₂, fun idx c hc => ?_,
      fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, world⟩
  · have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
    rw [List.getElem?_reverse (by simpa using lt)] at hc
    simp only
    rw [List.getElem?_reverse (by simpa [len₁] using lt),
      List.getElem?_reverse (by simpa [len₂] using lt), len₁, len₂]
    exact same _ c hc
  · have lt : idx < cs.length := by
      have := (List.getElem?_eq_some_iff.mp g₁).1; simp [len₁] at this; exact this
    simp only at g₁ g₂
    rw [List.getElem?_reverse (by simpa [len₁] using lt), len₁] at g₁
    rw [List.getElem?_reverse (by simpa [len₂] using lt), len₂] at g₂
    exact slice _ a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

private theorem EntryOk.levels {tys : List Ty} {trees : List LabelTree} {vals : List Val}
    {e : EntryCells} (ok : EntryOk 0 tys trees vals e) (free : ∀ v ∈ vals, refFree v = true) :
    LevelsOk (targetCells tys trees ++ paramCells tys trees) (e.targets ++ e.params) := by
  intro lvl c v hc hv
  by_cases lt : lvl < (targetCells tys trees).length
  · rw [List.getElem?_append_left lt] at hc; rw [List.getElem?_append_left (ok.targets ▸ lt)] at hv
    have : c.ref = false := by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc); rfl
    exact ⟨fun _ => free v (ok.target v (List.mem_of_getElem? hv)), fun r => by simp_all⟩
  · rw [List.getElem?_append_right (by omega)] at hc
    rw [List.getElem?_append_right
        (by
          rw [ok.targets]; omega),
      ok.targets] at hv
    obtain ⟨byVal, ref⟩ := ok.param _ c v hc hv
    cases r : c.ref
    · exact ⟨fun _ => free v (byVal r), nofun⟩
    obtain ⟨j, points, hj⟩ := ref r
    have jlt : j < (targetCells tys trees).length := (List.getElem?_eq_some_iff.mp hj).1
    exact
      ⟨nofun, fun _ =>
        ⟨_, points, rfl, by
          simp; omega, by simpa [List.getElem?_append_left jlt] using hj⟩⟩

/-- **Two runs' stores at entry are related**: the stores a function's body starts from, for two
calls whose arguments agree on the public parameters and on the lengths of the slices and hold no
reference, are related at the labels the check gives the entry cells. -/
public theorem start_rel {labels : Callee → Option FnLabels} {tys : List Ty} {trees : List LabelTree}
    {args₁ args₂ : List Val} {e₁ e₂ : EntryCells} {w₁ w₂ : World} (len : trees.length = tys.length)
    (agree : PublicAgree trees args₁ args₂)
    (shape : ShapeAgree (tys.map Inline.isSlice) args₁ args₂)
    (free₁ : ∀ v ∈ args₁, refFree v = true) (free₂ : ∀ v ∈ args₂, refFree v = true)
    (h₁ : Core.entryCells tys args₁ 0 = some e₁) (h₂ : Core.entryCells tys args₂ 0 = some e₂)
    (world : publicTrace labels w₁ = publicTrace labels w₂) :
    Rel labels (LabelCheck.entryCells tys trees) ⟨e₁.params.reverse ++ e₁.targets.reverse, w₁, 0⟩
      ⟨e₂.params.reverse ++ e₂.targets.reverse, w₂, 0⟩ := by
  obtain ⟨ok₁, ok₂, st, sp, sl⟩ := entry_rel len agree shape free₁ free₂ h₁ h₂
  rw [entryCells_eq, ← List.reverse_append, ← List.reverse_append]
  refine
    rel_levels (by simp [ok₁.targets, ok₁.params]) (by simp [ok₂.targets, ok₂.params])
      (ok₁.levels free₁) (ok₂.levels free₂) (fun lvl c hc => ?_)
      (fun lvl a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_) world
  · by_cases lt : lvl < (targetCells tys trees).length
    · rw [List.getElem?_append_left lt] at hc
      have cref : c.ref = false := by
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc); rfl
      rw [List.getElem?_append_left (ok₁.targets ▸ lt),
        List.getElem?_append_left (ok₂.targets ▸ lt)]
      exact ⟨fun h => by simp [cref] at h, fun _ v₁ v₂ h₁ h₂ => st _ c v₁ v₂ hc h₁ h₂⟩
    · rw [List.getElem?_append_right (by omega)] at hc
      rw [List.getElem?_append_right (by rw [ok₁.targets]; omega),
        List.getElem?_append_right (by rw [ok₂.targets]; omega),
        ok₁.targets, ok₂.targets]
      exact ⟨fun hr _ => (sp _ c hc).1 hr, (sp _ c hc).2⟩
  · by_cases lt : lvl < (targetCells tys trees).length
    · rw [List.getElem?_append_left (ok₁.targets ▸ lt)] at g₁
      have := free₁ _ (ok₁.target _ (List.mem_of_getElem? g₁));
      simp [Borrow.NoAlias.pointsBelow] at this
    · rw [List.getElem?_append_right
          (by
            rw [ok₁.targets]; omega),
        ok₁.targets] at g₁
      rw [List.getElem?_append_right
          (by
            rw [ok₂.targets]; omega),
        ok₂.targets] at g₂
      exact sl _ a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

/-- Fixed-length flags of a function's target cells, oldest first. -/
private def targetLens (tys : List Ty) : List Bool :=
  (tys.filter Ty.isByRef).map Ty.targetHasFixedLen

/-- Fixed-length flags of a function's parameter cells, oldest first. -/
private def paramLens (tys : List Ty) : List Bool :=
  tys.map Ty.hasFixedLen

private theorem entryLens_eq (tys : List Ty) :
    LabelCheck.entryLens tys = (targetLens tys ++ paramLens tys).reverse := by
  simp [LabelCheck.entryLens, targetLens, paramLens]

private theorem targetLens_byRef {ty : Ty} {tys : List Ty} (h : ty.isByRef = true) :
    targetLens (ty :: tys) = ty.targetHasFixedLen :: targetLens tys := by simp [targetLens, h]

private theorem targetLens_byVal {ty : Ty} {tys : List Ty} (h : ty.isByRef = false) :
    targetLens (ty :: tys) = targetLens tys := by simp [targetLens, h]

private theorem entryLens_rel {width : Width} :
    ∀ {next : Nat} {tys : List Ty} {args₁ args₂ : List Val} {e₁ e₂ : EntryCells},
      TypeSound.Each (TypeSound.PassedFits · · width) tys args₁ →
        TypeSound.Each (TypeSound.PassedFits · · width) tys args₂ →
        Core.entryCells tys args₁ next = some e₁ →
        Core.entryCells tys args₂ next = some e₂ →
        (∀ (k : Nat) (es₁ es₂ : List Val),
          (targetLens tys)[k]? = some true →
            e₁.targets[k]? = some (.agg es₁) → e₂.targets[k]? = some (.agg es₂) →
              es₁.length = es₂.length) ∧
          (∀ (k : Nat) (es₁ es₂ : List Val),
            (paramLens tys)[k]? = some true →
              (tys[k]?.map (·.isByRef) = some false) →
              e₁.params[k]? = some (.agg es₁) → e₂.params[k]? = some (.agg es₂) →
                es₁.length = es₂.length) ∧
          (∀ (k : Nat) (p₁ p₂ : Path),
            (paramLens tys)[k]? = some true →
              (tys[k]?.map (·.isByRef) = some true) →
              e₁.params[k]? = some (.ref p₁) → e₂.params[k]? = some (.ref p₂) → p₁ = p₂) ∧
          (∀ (k : Nat) (p : Path),
            (paramLens tys)[k]? = some true →
              (tys[k]?.map (·.isByRef) = some true) →
              (e₁.params[k]? = some (.ref p) ∨ e₂.params[k]? = some (.ref p)) →
                ∃ j, p = ⟨next + j, []⟩ ∧ (targetLens tys)[j]? = some true)
  | _, [], [], [], e₁, e₂, _, _, h₁, h₂ => by
    simp only [Core.entryCells, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    refine ⟨fun _ _ _ h => by simp [targetLens] at h,
      fun _ _ _ h => by simp [paramLens] at h,
      fun _ _ _ h => by simp [paramLens] at h,
      fun _ _ h => by simp [paramLens] at h⟩
  | next, ty :: tys, v₁ :: vs₁, v₂ :: vs₂, e₁, e₂, fit₁, fit₂, h₁, h₂ => by
    by_cases br : ty.isByRef = true
    · obtain ⟨_, ag₁, e₁', hl₁, rfl⟩ := (entryCells_cons h₁).resolve_right fun b => by simp [br] at b
      obtain ⟨_, ag₂, e₂', hl₂, rfl⟩ := (entryCells_cons h₂).resolve_right fun b => by simp [br] at b
      have ih := entryLens_rel fit₁.2 fit₂.2 hl₁ hl₂
      refine ⟨fun k es₁ es₂ hk g₁ g₂ => ?_, fun k es₁ es₂ hk nb g₁ g₂ => ?_,
        fun k p₁ p₂ hk hbr' g₁ g₂ => ?_, fun k p hk hbr' gor => ?_⟩
      · rw [targetLens_byRef br] at hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk g₁ g₂
          cases g₁; cases g₂
          cases ty with
          | ref _ target =>
            cases target with
            | arr _ n =>
              obtain ⟨_, he₁, hl₁', -⟩ := TypeSound.fits_arr.mp fit₁.1
              obtain ⟨_, he₂, hl₂', -⟩ := TypeSound.fits_arr.mp fit₂.1
              cases he₁; cases he₂; omega
            | _ => simp [Ty.targetHasFixedLen] at hk
          | _ => simp [Ty.targetHasFixedLen] at hk
        | succ k => exact ih.1 k es₁ es₂ hk (by simpa using g₁) (by simpa using g₂)
      · rw [paramLens] at hk
        cases k with
        | zero => simp [br] at nb
        | succ k =>
          exact ih.2.1 k es₁ es₂ (by simpa [paramLens] using hk) (by simpa using nb)
            (by simpa using g₁) (by simpa using g₂)
      · cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk g₁ g₂
          cases ty with
          | ref _ _ => simp only [entryParam, Val.ref.injEq] at g₁ g₂; rw [← g₁, ← g₂]
          | slice _ _ =>
            obtain ⟨_, hv₁⟩ := ag₁ rfl
            subst hv₁
            simp [entryParam] at g₁
          | _ => simp [Ty.isByRef] at br
        | succ k =>
          exact ih.2.2.1 k p₁ p₂ (by simpa [paramLens] using hk) (by simpa using hbr')
            (by simpa using g₁) (by simpa using g₂)
      · rw [targetLens_byRef br]
        cases k with
        | zero =>
          simp only [paramLens, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hk
          cases ty with
          | ref _ target =>
            cases target with
            | arr _ _ =>
              simp only [List.getElem?_cons_zero, entryParam, Option.some.injEq] at gor
              cases gor with
              | inl h => cases h; exact ⟨0, rfl, rfl⟩
              | inr h => cases h; exact ⟨0, rfl, rfl⟩
            | _ => simp [Ty.hasFixedLen] at hk
          | slice _ _ =>
            obtain ⟨_, hv₁⟩ := ag₁ rfl
            obtain ⟨_, hv₂⟩ := ag₂ rfl
            subst hv₁ hv₂
            simp only [List.getElem?_cons_zero, entryParam, Option.some.injEq] at gor
            cases gor with
            | inl h => cases h
            | inr h => cases h
          | _ => simp [Ty.isByRef] at br
        | succ k =>
          obtain ⟨j, hp, hj⟩ := ih.2.2.2 k p (by simpa [paramLens] using hk)
            (by simpa using hbr') (by simpa using gor)
          exact ⟨j + 1, by rw [hp, show next + 1 + j = next + (j + 1) by omega], by simpa using hj⟩
    · have nb : ty.isByRef = false := Bool.eq_false_iff.mpr br
      obtain ⟨-, l₁, hl₁, rfl⟩ := (entryCells_cons h₁).resolve_left fun ⟨b, _⟩ => by simp [nb] at b
      obtain ⟨-, l₂, hl₂, rfl⟩ := (entryCells_cons h₂).resolve_left fun ⟨b, _⟩ => by simp [nb] at b
      have ih := entryLens_rel fit₁.2 fit₂.2 hl₁ hl₂
      refine ⟨fun k es₁ es₂ hk g₁ g₂ => ?_, fun k es₁ es₂ hk nb' g₁ g₂ => ?_,
        fun k p₁ p₂ hk br' g₁ g₂ => ?_, fun k p hk br' gor => ?_⟩
      · rw [targetLens_byVal nb] at hk
        exact ih.1 k es₁ es₂ hk g₁ g₂
      · cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk g₁ g₂
          cases ty with
          | arr _ n =>
            obtain ⟨_, he₁, hl₁', -⟩ := TypeSound.fits_arr.mp fit₁.1
            obtain ⟨_, he₂, hl₂', -⟩ := TypeSound.fits_arr.mp fit₂.1
            cases g₁; cases g₂; cases he₁; cases he₂; omega
          | _ => simp [paramLens, Ty.hasFixedLen, Ty.isByRef] at hk nb
        | succ k =>
          exact ih.2.1 k es₁ es₂ (by simpa [paramLens] using hk) (by simpa using nb')
            (by simpa using g₁) (by simpa using g₂)
      · cases k with
        | zero => simp [nb] at br'
        | succ k =>
          exact ih.2.2.1 k p₁ p₂ (by simpa [paramLens] using hk) (by simpa using br')
            (by simpa using g₁) (by simpa using g₂)
      · rw [targetLens_byVal nb]
        cases k with
        | zero => simp [nb] at br'
        | succ k =>
          exact ih.2.2.2 k p (by simpa [paramLens] using hk) (by simpa using br')
            (by simpa using gor)
  | _, _ :: _, [], _, _, _, _, _, h₁, _ => by simp [Core.entryCells] at h₁
  | _, _ :: _, _, [], _, _, _, _, _, h₂ => by simp [Core.entryCells] at h₂
  | _, [], _ :: _, _, _, _, _, _, h₁, _ => by simp [Core.entryCells] at h₁
  | _, [], _, _ :: _, _, _, _, _, _, h₂ => by simp [Core.entryCells] at h₂

private theorem paramCells_getElem? {tys : List Ty} {trees : List LabelTree} {k : Nat} {c : Cell}
    (hc : (paramCells tys trees)[k]? = some c) :
    ∃ ty t, tys[k]? = some ty ∧ trees[k]? = some t ∧ c = ⟨t, ty.isByRef⟩ := by
  induction tys generalizing trees k with
  | nil => simp [paramCells] at hc
  | cons ty tys ih =>
    cases trees with
    | nil => simp [paramCells] at hc
    | cons t ts =>
      cases k with
      | zero =>
        simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at hc
        exact ⟨ty, t, rfl, rfl, hc.symm⟩
      | succ k => exact ih (by simpa [paramCells] using hc)

/-- **Two runs' stores at entry are related with fixed-length tracking**. -/
private theorem start_rel_lens {labels : Callee → Option FnLabels} {tys : List Ty}
    {trees : List LabelTree} {args₁ args₂ : List Val} {e₁ e₂ : EntryCells} {w₁ w₂ : World}
    {width : Width} (len : trees.length = tys.length) (agree : PublicAgree trees args₁ args₂)
    (shape : ShapeAgree (tys.map Inline.isSlice) args₁ args₂)
    (fit₁ : TypeSound.Each (TypeSound.PassedFits · · width) tys args₁)
    (fit₂ : TypeSound.Each (TypeSound.PassedFits · · width) tys args₂)
    (free₁ : ∀ v ∈ args₁, refFree v = true) (free₂ : ∀ v ∈ args₂, refFree v = true)
    (h₁ : Core.entryCells tys args₁ 0 = some e₁) (h₂ : Core.entryCells tys args₂ 0 = some e₂)
    (world : publicTrace labels w₁ = publicTrace labels w₂) :
    RelLens labels (LabelCheck.entryCells tys trees) (LabelCheck.entryLens tys)
      ⟨e₁.params.reverse ++ e₁.targets.reverse, w₁, 0⟩
      ⟨e₂.params.reverse ++ e₂.targets.reverse, w₂, 0⟩ := by
  have rel := start_rel len agree shape free₁ free₂ h₁ h₂ world
  obtain ⟨ok₁, ok₂, -, -, -⟩ := entry_rel len agree shape free₁ free₂ h₁ h₂
  obtain ⟨tArr, pArr, pRef, pTgt⟩ := entryLens_rel fit₁ fit₂ h₁ h₂
  have len_t : (targetLens tys).length = (targetCells tys trees).length := by
    clear pTgt pRef pArr tArr h₁ h₂ fit₁ fit₂ shape agree rel ok₁ ok₂
    induction tys generalizing trees with
    | nil => simp [targetLens, targetCells]
    | cons ty tys ih =>
      cases trees with
      | nil => simp at len
      | cons t ts =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        by_cases hbr : ty.isByRef
        · simpa [targetLens, targetCells, hbr] using ih len
        · simpa [targetLens, targetCells, hbr] using ih len
  have len_p : (paramLens tys).length = (paramCells tys trees).length := by
    simp [paramLens, paramCells, len]
  refine ⟨rel, ?_, ?_, ?_⟩
  · intro idx c es₁ es₂ hc hl nr g₁ g₂
    rw [entryCells_eq] at hc; rw [entryLens_eq] at hl
    rw [← List.reverse_append] at g₁ g₂
    have lt : idx < (targetCells tys trees ++ paramCells tys trees).length := by
      have h := (List.getElem?_eq_some_iff.mp hc).1
      simp only [List.length_reverse, List.length_append] at h ⊢; omega
    rw [List.getElem?_reverse (by simpa using lt)] at hc
    rw [List.getElem?_reverse (by simpa [len_t, len_p] using lt)] at hl
    simp only [List.length_append, len_t, len_p] at hc hl
    simp only at g₁ g₂
    rw [List.getElem?_reverse (by simpa [ok₁.targets, ok₁.params] using lt)] at g₁
    simp only [List.length_append, ok₁.targets, ok₁.params] at g₁
    rw [List.getElem?_reverse (by simpa [ok₂.targets, ok₂.params] using lt)] at g₂
    simp only [List.length_append, ok₂.targets, ok₂.params] at g₂
    let lvl := (targetCells tys trees).length + (paramCells tys trees).length - 1 - idx
    by_cases hlt : lvl < (targetCells tys trees).length
    · rw [List.getElem?_append_left (by rw [len_t]; exact hlt)] at hl
      rw [List.getElem?_append_left (by rw [ok₁.targets]; exact hlt)] at g₁
      rw [List.getElem?_append_left (by rw [ok₂.targets]; exact hlt)] at g₂
      exact tArr lvl es₁ es₂ hl g₁ g₂
    · rw [List.getElem?_append_right (by omega)] at hc
      rw [List.getElem?_append_right (by rw [len_t]; omega), len_t] at hl
      rw [List.getElem?_append_right (by rw [ok₁.targets]; omega), ok₁.targets] at g₁
      rw [List.getElem?_append_right (by rw [ok₂.targets]; omega), ok₂.targets] at g₂
      have hbr : tys[lvl - (targetCells tys trees).length]?.map (·.isByRef) = some false := by
        obtain ⟨ty, _, hty, _, rfl⟩ := paramCells_getElem? hc
        exact Option.map_eq_some_iff.mpr ⟨ty, hty, nr⟩
      exact pArr _ es₁ es₂ hl hbr g₁ g₂
  · intro idx c p₁ p₂ hc hl hr g₁ g₂
    rw [entryCells_eq] at hc; rw [entryLens_eq] at hl
    rw [← List.reverse_append] at g₁ g₂
    have lt : idx < (targetCells tys trees ++ paramCells tys trees).length := by
      have h := (List.getElem?_eq_some_iff.mp hc).1
      simp only [List.length_reverse, List.length_append] at h ⊢; omega
    rw [List.getElem?_reverse (by simpa using lt)] at hc
    rw [List.getElem?_reverse (by simpa [len_t, len_p] using lt)] at hl
    simp only [List.length_append, len_t, len_p] at hc hl
    simp only at g₁ g₂
    rw [List.getElem?_reverse (by simpa [ok₁.targets, ok₁.params] using lt)] at g₁
    simp only [List.length_append, ok₁.targets, ok₁.params] at g₁
    rw [List.getElem?_reverse (by simpa [ok₂.targets, ok₂.params] using lt)] at g₂
    simp only [List.length_append, ok₂.targets, ok₂.params] at g₂
    let lvl := (targetCells tys trees).length + (paramCells tys trees).length - 1 - idx
    by_cases hlt : lvl < (targetCells tys trees).length
    · rw [List.getElem?_append_left hlt] at hc
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc); cases hr
    · rw [List.getElem?_append_right (by omega)] at hc
      rw [List.getElem?_append_right (by rw [len_t]; omega), len_t] at hl
      rw [List.getElem?_append_right (by rw [ok₁.targets]; omega), ok₁.targets] at g₁
      rw [List.getElem?_append_right (by rw [ok₂.targets]; omega), ok₂.targets] at g₂
      have hbr : tys[lvl - (targetCells tys trees).length]?.map (·.isByRef) = some true := by
        obtain ⟨ty, _, hty, _, rfl⟩ := paramCells_getElem? hc
        exact Option.map_eq_some_iff.mpr ⟨ty, hty, hr⟩
      exact pRef _ p₁ p₂ hl hbr g₁ g₂
  · intro idx c p hc hl hr gor
    rw [entryCells_eq] at hc; rw [entryLens_eq] at hl
    dsimp only at gor
    rw [← List.reverse_append, ← List.reverse_append] at gor
    have lt : idx < (targetCells tys trees ++ paramCells tys trees).length := by
      have h := (List.getElem?_eq_some_iff.mp hc).1
      simp only [List.length_reverse, List.length_append] at h ⊢; omega
    rw [List.getElem?_reverse (by simpa using lt)] at hc
    rw [List.getElem?_reverse (by simpa [len_t, len_p] using lt)] at hl
    simp only [List.length_append, len_t, len_p] at hc hl
    rw [List.getElem?_reverse (by simpa [ok₁.targets, ok₁.params] using lt)] at gor
    simp only [List.length_append, ok₁.targets, ok₁.params] at gor
    rw [List.getElem?_reverse (by simpa [ok₂.targets, ok₂.params] using lt)] at gor
    simp only [List.length_append, ok₂.targets, ok₂.params] at gor
    let lvl := (targetCells tys trees).length + (paramCells tys trees).length - 1 - idx
    by_cases hlt : lvl < (targetCells tys trees).length
    · rw [List.getElem?_append_left hlt] at hc
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc); cases hr
    · rw [List.getElem?_append_right (by omega)] at hc
      rw [List.getElem?_append_right (by rw [len_t]; omega), len_t] at hl
      rw [List.getElem?_append_right (by rw [ok₁.targets]; omega), ok₁.targets] at gor
      rw [List.getElem?_append_right (by rw [ok₂.targets]; omega), ok₂.targets] at gor
      have hbr : tys[lvl - (targetCells tys trees).length]?.map (·.isByRef) = some true := by
        obtain ⟨ty, _, hty, _, rfl⟩ := paramCells_getElem? hc
        exact Option.map_eq_some_iff.mpr ⟨ty, hty, hr⟩
      obtain ⟨j, rfl, hj⟩ := pTgt _ p hl hbr gor
      have jlt : j < (targetCells tys trees).length := by
        rw [← len_t]; exact (List.getElem?_eq_some_iff.mp hj).1
      refine ⟨by rw [entryCells_eq, List.length_reverse, List.length_append]; simp only; omega, rfl, ?_⟩
      rw [entryCells_eq, List.length_reverse, entryLens_eq]
      rw [List.getElem?_reverse (by simp [len_t, len_p]; omega)]
      simp only [len_t, len_p, List.length_append]
      rw [show (targetCells tys trees).length + (paramCells tys trees).length - 1 -
          ((targetCells tys trees).length + (paramCells tys trees).length - 1 - (0 + j)) = j by omega]
      rw [List.getElem?_append_left (by rw [len_t]; exact jlt)]
      exact hj

/-! ## Final values -/

private theorem exclusiveLabels_map {α β : Type} (f : α → β) :
    ∀ (tys : List Ty) (ls : List α), (exclusiveLabels tys ls).map f = exclusiveLabels tys (ls.map f)
  | ty :: tys, l :: ls => by
    by_cases h : ty.isExclusive <;> simp [exclusiveLabels, h, exclusiveLabels_map f tys ls]
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- Two stores that agree on the target cells give agreeing final values. -/
private theorem finalValues_agree {st₁ st₂ : State} :
    ∀ {tys : List Ty} {trees : List LabelTree} {next : Nat} {f₁ f₂ : List Val},
      trees.length = tys.length →
        (∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
          (targetCells tys trees)[j]? = some c →
            st₁.cellAt (next + j) = some v₁ → st₂.cellAt (next + j) = some v₂ →
              ValAgree c.label v₁ v₂) →
        finalValues st₁ tys next = some f₁ →
        finalValues st₂ tys next = some f₂ → PublicAgree (exclusiveLabels tys trees) f₁ f₂
  | [], _, _, _, _, _, _, h₁, h₂ => by
    simp only [finalValues, Option.some.injEq] at h₁ h₂; subst h₁ h₂;
    exact ⟨rfl, by simp [exclusiveLabels]⟩
  | ty :: tys, t :: ts, next, _, _, len, same, h₁, h₂ => by
    have len' : ts.length = tys.length := by simpa using len
    dsimp only [finalValues] at h₁ h₂
    cases br : ty.isByRef
    · have ex : ty.isExclusive = false := by cases ty <;> simp_all [Ty.isByRef, Ty.isExclusive]
      simp only [br, Bool.false_eq_true, ite_false] at h₁ h₂;
      simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
      exact
        finalValues_agree len'
          (fun j c v₁ v₂ hc =>
            same j c v₁ v₂
              (by
                rw [targetCells_byVal br]; exact hc))
          h₁ h₂
    · have shift :
        ∀ j c v₁ v₂,
          (targetCells tys ts)[j]? = some c →
            st₁.cellAt (next + 1 + j) = some v₁ → st₂.cellAt (next + 1 + j) = some v₂ →
              ValAgree c.label v₁ v₂ :=
        fun j c v₁ v₂ hc h₁' h₂' => by
        have :=
          same (j + 1) c v₁ v₂
            (by
              rw [targetCells_byRef br]; simpa using hc)
            (by rwa [show next + (j + 1) = next + 1 + j by omega])
            (by rwa [show next + (j + 1) = next + 1 + j by omega])
        exact this
      simp only [br, ite_true] at h₁ h₂
      cases ex : ty.isExclusive
      · simp only [ex, Bool.false_eq_true, ite_false] at h₁ h₂;
        simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
        exact finalValues_agree len' shift h₁ h₂
      · simp only [ex, ite_true] at h₁ h₂; simp only [exclusiveLabels, ex, ite_true]
        rcases hc₁ : st₁.cellAt next with _ | v₁ <;> simp only [hc₁] at h₁
        · cases h₁
        rcases hc₂ : st₂.cellAt next with _ | v₂ <;> simp only [hc₂] at h₂
        · cases h₂
        rcases hr₁ : finalValues st₁ tys (next + 1) with _ | fs₁ <;> simp only [hr₁] at h₁
        · cases h₁
        rcases hr₂ : finalValues st₂ tys (next + 1) with _ | fs₂ <;> simp only [hr₂] at h₂
        · cases h₂
        cases h₁; cases h₂
        refine PublicAgree.cons ?_ (finalValues_agree len' shift hr₁ hr₂)
        exact same 0 ⟨t, false⟩ v₁ v₂ (by rw [targetCells_byRef br]; rfl) (by simpa using hc₁)
          (by simpa using hc₂)
  | _ :: _, [], _, _, _, len, _, _, _ => by simp at len

/-- Two related stores at entry agree on each target cell. -/
private theorem Rel.cellAt_same {labels : Callee → Option FnLabels} {tys : List Ty}
    {trees : List LabelTree} {st₁ st₂ : State}
    (rel : Rel labels (LabelCheck.entryCells tys trees) st₁ st₂) {j : Nat} {c : Cell}
    (hc : (targetCells tys trees)[j]? = some c) :
    ∀ v₁ v₂, st₁.cellAt j = some v₁ → st₂.cellAt j = some v₂ → ValAgree c.label v₁ v₂ := by
  intro v₁ v₂ hv₁ hv₂
  have jlt := (List.getElem?_eq_some_iff.mp hc).1
  have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
  rw [entryCells_eq, List.length_reverse, List.length_append] at l₁ l₂
  have jlt' : j < (targetCells tys trees).length + (paramCells tys trees).length := by omega
  simp only [State.cellAt, l₁, l₂, jlt', ↓reduceIte] at hv₁ hv₂
  have cref : c.ref = false := by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc); rfl
  exact
    (rel.same ((targetCells tys trees).length + (paramCells tys trees).length - 1 - j) c
      (by
        rw [entryCells_eq,
          List.getElem?_reverse
            (by
              simp; omega),
          List.length_append,
          show
            (targetCells tys trees).length + (paramCells tys trees).length - 1 -
                ((targetCells tys trees).length + (paramCells tys trees).length - 1 - j) =
              j
            by omega,
          List.getElem?_append_left jlt];
        exact hc)).2 cref v₁ v₂ hv₁ hv₂

/-! ## Externs -/

/-- Two lists of how parameters of types `tys` and labels `secret` cross an extern call agree:
each exclusive parameter passes memory of the same type and size in both, and a public parameter
crosses alike. This is a `Prop`. -/
private def ExclAgree : List Ty → List Bool → List ExternParam → List ExternParam → Prop
  | [], [], [], [] => True
  | ty :: tys, s :: ss, p :: ps, q :: qs =>
    p.exclusive = ty.isExclusive ∧
      q.exclusive = ty.isExclusive ∧
      (ty.isExclusive = true → p.passes.isSome = true) ∧
      p.passes = q.passes ∧
      p.bytes.length = q.bytes.length ∧ (s = false → p = q) ∧ ExclAgree tys ss ps qs
  | _, _, _, _ => False

/-- The same answer's bytes, laid over exclusive parameters that agree, leave the same bytes after
them and give the same final value of each public parameter, since each parameter takes as many
bytes in both. -/
private theorem externFinals_agree {width : Width} :
    ∀ {tys : List Ty} {secret : List Bool} {ps qs : List ExternParam} {out : List UInt8}
      {r₁ r₂ : ExternFinals},
      ExclAgree tys secret ps qs →
        externFinals width ps out = some r₁ →
        externFinals width qs out = some r₂ →
        r₁.rest = r₂.rest ∧
          PublicAgree ((exclusiveLabels tys secret).map .leaf) r₁.finals r₂.finals
  | [], [], [], [], _, _, _, _, h₁, h₂ => by
    simp only [externFinals, Option.some.injEq] at h₁ h₂; subst h₁ h₂
    exact ⟨rfl, rfl, by simp [exclusiveLabels]⟩
  | ty :: _, s :: _, ⟨_, pp, _, _⟩ :: _, ⟨_, _, _, _⟩ :: _, _, _, _,
    ⟨e₁, e₂, isSome, passes, len, pub, rest⟩, h₁, h₂ => by
    simp only at e₁ e₂ isSome passes len pub; subst passes e₁ e₂
    cases ex : ty.isExclusive
    · simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false];
      simp only [externFinals, ex] at h₁ h₂
      cases pp <;> exact externFinals_agree rest h₁ h₂
    · obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp (isSome ex)
      simp only [externFinals, ex] at h₁ h₂
      split at h₁ <;> try cases h₁
      rename_i f₁ l₁ hf₁ hl₁
      split at h₂ <;> try cases h₂
      rename_i f₂ l₂ hf₂ hl₂
      rw [len] at hl₁; obtain ⟨r, agree⟩ := externFinals_agree rest hl₁ hl₂
      simp only [exclusiveLabels, ex, ite_true, List.map_cons]
      refine ⟨r, PublicAgree.cons ?_ agree⟩
      cases s
      · simp only [ValAgree]
        intro _
        simp only [ExternParam.mk.injEq] at pub; obtain ⟨-, -, rfl, -⟩ := pub trivial
        rw [hf₂, Option.some.injEq] at hf₁; exact hf₁.symm
      · exact ValAgree.of_allSecret rfl
  | [], [], [], _ :: _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, _, h, _, _ | [], _ :: _, _, _,
    _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, _, h, _,
    _ | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _ => by cases h

private theorem externFinals_length {width : Width} :
    ∀ {ps : List ExternParam} {out : List UInt8} {r : ExternFinals},
      (∀ p ∈ ps, p.exclusive = true → p.passes.isSome = true) →
        externFinals width ps out = some r → r.finals.length = (ps.map (·.exclusive)).count true
  | [], _, _, _, h => by
    simp only [externFinals, Option.some.injEq] at h; subst h; rfl
  | ⟨pw, pp, pb, pe⟩ :: ps, out, r, passes, h => by
    have rest := fun q hq => passes q (.tail _ hq)
    cases pe
    · cases pp <;> simpa using externFinals_length rest h
    · obtain ⟨ty, rfl⟩ := Option.isSome_iff_exists.mp (passes _ (.head _) rfl)
      dsimp only [externFinals] at h
      split at h <;> try cases h
      simp [externFinals_length rest ‹_›]

private theorem externParam_shape {width : Width} {ty : Ty} {v : Val} {p : ExternParam}
    (h : externParam width ty v = some p) :
    p.exclusive = ty.isExclusive ∧ (p.exclusive = true → p.passes.isSome = true) := by
  unfold externParam at h
  split at h
  · split at h <;> cases h; simp [Ty.isExclusive]
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [Ty.isExclusive]
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [Ty.isExclusive]
  · split at h <;> try cases h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [Ty.isExclusive]
  · split at h <;> try cases h
    split at h <;> cases h
    cases ty <;> simp_all [Ty.isExclusive]

private theorem externParams_shape {width : Width} :
    ∀ {tys : List Ty} {vs : List Val} {ps : List ExternParam},
      externParams width tys vs = some ps →
        vs.length = tys.length ∧
          ps.map (·.exclusive) = tys.map (·.isExclusive) ∧
          ∀ p ∈ ps, p.exclusive = true → p.passes.isSome = true
  | [], [], _, h => by
    simp only [externParams, Option.some.injEq] at h; subst h; simp
  | ty :: tys, v :: vs, ps, h => by
    dsimp only [externParams] at h
    split at h <;> try cases h
    obtain ⟨ex, passes⟩ := externParam_shape ‹_›
    obtain ⟨len, exs, rest⟩ := externParams_shape ‹_›
    exact
      ⟨by simp [len], by simp [ex, exs], fun q hq =>
        (List.mem_cons.mp hq).elim (· ▸ passes) (rest q)⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-- A parameter crosses an extern call passing memory of the same type and size for two values
of the same shape: a reference's target type sets its size, and a slice's length and element type
set its array's. -/
private theorem externParam_agree {width : Width} {ty : Ty} {v₁ v₂ : Val} {p q : ExternParam}
    (shape :
      Inline.isSlice ty = true → ∀ e₁ e₂, v₁ = .agg e₁ → v₂ = .agg e₂ → e₁.length = e₂.length)
    (h₁ : externParam width ty v₁ = some p) (h₂ : externParam width ty v₂ = some q) :
    p.passes = q.passes ∧ p.bytes.length = q.bytes.length := by
  cases ty <;> dsimp only [externParam] at h₁ h₂
  case scalar =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h₂; exact ⟨rfl, rfl⟩
  case ref =>
    obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact ⟨rfl, by rw [(Ty.encode_roundTrip _ _ _ _ hb₁).1, (Ty.encode_roundTrip _ _ _ _ hb₂).1]⟩
  case slice =>
    split at h₁ <;> try cases h₁
    split at h₂ <;> try cases h₂
    obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    have same := shape rfl _ _ rfl rfl
    exact
      ⟨by simp [same], by
        rw [(Ty.encode_roundTrip _ _ _ _ hb₁).1, (Ty.encode_roundTrip _ _ _ _ hb₂).1, same]⟩
  all_goals repeat' split at h₁ <;> try (cases h₁; done)
  all_goals repeat' split at h₂ <;> try (cases h₂; done)
  all_goals cases h₁; cases h₂; exact ⟨rfl, rfl⟩

/-- Two runs that agree on the public arguments and on the lengths of the slices cross an extern
call alike: in shape at each exclusive parameter, and wholly at each public one. -/
private theorem externParams_agree {width : Width} :
    ∀ {tys : List Ty} {secret : List Bool} {vs₁ vs₂ : List Val} {ps₁ ps₂ : List ExternParam},
      secret.length = tys.length →
        PublicAgree (secret.map .leaf) vs₁ vs₂ →
        ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ →
        externParams width tys vs₁ = some ps₁ →
        externParams width tys vs₂ = some ps₂ → ExclAgree tys secret ps₁ ps₂
  | [], [], [], [], _, _, _, _, _, h₁, h₂ => by
    simp only [externParams, Option.some.injEq] at h₁ h₂; subst h₁ h₂; trivial
  | _ :: _, s :: _, _ :: _, _ :: _, _, _, len, agree, shape, h₁, h₂ => by
    simp only [externParams] at h₁ h₂
    split at h₁ <;> try cases h₁
    rename_i _ _ hh₁ hl₁
    split at h₂ <;> try cases h₂
    rename_i _ _ hh₂ hl₂
    obtain ⟨ex₁, some₁⟩ := externParam_shape hh₁
    obtain ⟨passes, bytes⟩ :=
      externParam_agree
        (fun sl e₁ e₂ g₁ g₂ => shape 0 e₁ e₂ (by simp [sl]) (by simp [g₁]) (by simp [g₂])) hh₁ hh₂
    refine
      ⟨ex₁, (externParam_shape hh₂).1, fun e => some₁ (ex₁.trans e), passes, bytes, fun pub => ?_,
        externParams_agree (by simpa using len) (PublicAgree.tail agree) (ShapeAgree.tail shape) hl₁
          hl₂⟩
    have hhead : ValAgree (.leaf s) _ _ := PublicAgree.head agree
    simp only [pub, ValAgree] at hhead
    rw [hhead trivial, hh₂, Option.some.injEq] at hh₁; exact hh₁.symm
  | [], _, _ :: _, _, _, _, _, _, _, h₁, _ | _ :: _, _, [], _, _, _, _, _, _, h₁, _ | [], _, [],
    _ :: _, _, _, _, _, _, _, h₂ | _ :: _, _, _ :: _, [], _, _, _, _, _, _, h₂ => by
    simp [externParams] at *
  | _ :: _, [], _ :: _, _ :: _, _, _, len, _, _, _, _ | [], _ :: _, [], [], _, _, len, _, _, _, _ =>
    by simp at len

/-- Lists that agree where the labels are public, with only public labels, are equal. -/
private theorem eq_of_public {secret : List Bool} {vs₁ vs₂ : List Val}
    (agree : PublicAgree (secret.map .leaf) vs₁ vs₂) (len : vs₁.length = secret.length)
    (pub : secret.any id = false) : vs₁ = vs₂ :=
  List.ext_getElem? fun k => by
    by_cases lt : k < secret.length
    · have lt₁ : k < vs₁.length := by omega
      have lt₂ : k < vs₂.length := by have := agree.1; omega
      have hget : vs₁[k]? = some vs₁[k] := List.getElem?_eq_getElem lt₁
      have hget₂ : vs₂[k]? = some vs₂[k] := List.getElem?_eq_getElem lt₂
      have hk : (secret.map LabelTree.leaf)[k]? = some (LabelTree.leaf false) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem lt]
        simp [show secret[k] = false by simpa using List.any_eq_false.mp pub _ (List.getElem_mem lt)]
      have vag := agree.2 k (LabelTree.leaf false) hk _ _ hget hget₂
      simp only [ValAgree] at vag
      rw [hget, hget₂, vag trivial]
    · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none
          (by
            have := agree.1; omega)]

private theorem mem_exclusiveLabels {α : Type} {x : α} :
    ∀ {tys : List Ty} {ls : List α}, x ∈ exclusiveLabels tys ls → x ∈ ls
  | ty :: tys, l :: ls, h => by
    by_cases e : ty.isExclusive <;>
      simp only [exclusiveLabels, e, ite_true, ite_false, Bool.false_eq_true] at h
    · exact (List.mem_cons.mp h).elim (· ▸ .head _) fun h => .tail _ (mem_exclusiveLabels h)
    · exact .tail _ (mem_exclusiveLabels h)
  | [], _, h | _ :: _, [], h => by simp [exclusiveLabels] at h

/-- The call an extern call records, given how its parameters cross it. -/
private def externCall (name : ExternName) (ps : List ExternParam) : ExternCall :=
  let readsExclusive : Bool :=
    match name with
    | .cfn _ => true
    | .syscall _ => false
  { name, args := ps.flatMap (·.words),
    bytesIn := ps.flatMap fun p => if p.exclusive && !readsExclusive then [] else p.bytes }

private theorem callExtern_some {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    ∃ ps written,
      externParams ctx.width sig.params passed = some ps ∧
        externFinals ctx.width ps (ctx.oracle world (externCall name ps)).bytesOut = some written ∧
        externResult ctx.width sig.result (ctx.oracle world (externCall name ps)) written.rest =
          some r.result ∧
        r.finals = written.finals ∧
        r.world = world ++ [⟨externCall name ps, ctx.oracle world (externCall name ps)⟩] := by
  cases name <;> simp only [Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals repeat' split at h
  all_goals
    first
    | (cases h; done)
    | (cases h; exact ⟨_, _, ‹_›, ‹_›, ‹_›, rfl, rfl⟩)

private theorem externCall_name {name : ExternName} {ps : List ExternParam} :
    (externCall name ps).name = name :=
  rfl

private theorem SigLabel.at_fixed {l : SigLabel} (inst : Nat → Bool) (h : l.fixed = true) :
    l.at inst = l.secret := by
  simp only [SigLabel.fixed, List.isEmpty_iff] at h
  simp [SigLabel.at, h]

/-- **Externs noninterfere**: an extern call noninterferes for the labels the check gives it. Its
public events are equal, because the call shows its words and bytes only when every parameter is
public, and its answer, which the oracles agree on, only when its result is public. When the
result is public both runs get the same answer, and lay it over exclusive parameters of the same
sizes, since a slice's length is public, so they read the same result and the same final value of
each public exclusive parameter. -/
private theorem SigLabelTree.leaf_at (inst : Nat → Bool) (l : SigLabel) :
    (SigLabelTree.leaf l).at inst = .leaf (l.at inst) := rfl

public theorem externs_noninterfere (width : Width) (labels : Callee → Option FnLabels) :
    ExternsNoninterfere width labels := by
  intro name sig own inst hown fixed len slices o₁ o₂ _ _ w₁ w₂ r₁ r₂ agree trace pub shape _ _ m₁
    m₂
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at fixed
  obtain ⟨⟨⟨hfp, hfr⟩, hpt⟩, hrt⟩ := fixed
  have hp : own.paramTreesList.map (·.at inst) = (own.params.map (·.secret)).map .leaf := by
    rw [hpt, List.map_map, List.map_map]
    refine List.map_congr_left fun l hl => ?_
    have hfl : (SigLabelTree.leaf l).fixed = true := hfp (.leaf l) (hpt ▸ List.mem_map_of_mem hl)
    simp only [Function.comp_def, SigLabelTree.leaf_at, SigLabelTree.fixed, List.isEmpty_iff] at hfl ⊢
    simp [SigLabel.at, hfl]
  have hr : own.resTree.at inst = .leaf own.result.secret := by
    have hfr' := hfr
    rw [hrt] at hfr'
    simp only [SigLabelTree.fixed, List.isEmpty_iff] at hfr'
    rw [hrt, SigLabelTree.leaf_at, SigLabel.at, hfr']
    simp
  obtain ⟨ps₁, wr₁, hps₁, hw₁, hres₁, hfin₁, hworld₁⟩ := callExtern_some m₁
  obtain ⟨ps₂, wr₂, hps₂, hw₂, hres₂, hfin₂, hworld₂⟩ := callExtern_some m₂
  simp only at hps₁ hw₁ hres₁ hworld₁ hps₂ hw₂ hres₂ hworld₂
  obtain ⟨len₁, ex₁, passes₁⟩ := externParams_shape hps₁;
  obtain ⟨-, ex₂, passes₂⟩ := externParams_shape hps₂
  simp only [callLabels] at pub shape ⊢; rw [hp] at pub
  replace shape := ShapeAgree.congr (slicesFit_iff slices) shape
  have plen : (own.params.map (·.secret)).length = sig.params.length := by
    have := len; rw [hpt, List.length_map] at this; simpa using this
  have pcall :
    publicCall labels (externCall name ps₁) = publicCall labels (externCall name ps₂) := by
    simp only [publicCall, externCall, hown]; split
    · rfl
    · rename_i none;
      obtain rfl := eq_of_public pub (by rw [len₁, plen]) (by simpa [List.any_map] using none)
      rw [hps₁, Option.some.injEq] at hps₂; subst hps₂; rfl
  have answer :
    answerPublic labels name = true → o₁ w₁ (externCall name ps₁) = o₂ w₂ (externCall name ps₂) :=
    agree w₁ w₂ _ _ trace pcall
  have same :
    own.result.secret = false →
      wr₁.rest = wr₂.rest ∧
        PublicAgree ((exclusiveLabels sig.params (own.params.map (·.secret))).map .leaf)
          wr₁.finals wr₂.finals ∧
        o₁ w₁ (externCall name ps₁) = o₂ w₂ (externCall name ps₂) :=
    fun quiet => by
    have same := answer (by simp [answerPublic, hown, quiet]); rw [same] at hw₁
    have a := externFinals_agree (externParams_agree plen pub shape hps₁ hps₂) hw₁ hw₂
    exact ⟨a.1, a.2, same⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [publicTrace, hworld₁, hworld₂, List.map_append] at trace ⊢; rw [trace]
    by_cases hc : answerPublic labels name = true <;>
      simp [publicEvent, pcall, externCall_name, hc, answer]
  · rw [hr]
    cases r : own.result.secret
    · obtain ⟨rest, -, same⟩ := same r
      rw [same, rest, hres₂, Option.some.injEq] at hres₁
      simp [ValAgree, hres₁]
    · exact ValAgree.of_allSecret rfl
  · rw [hfin₁, hfin₂]
    have finals :
      finalLabels (calleeOf name) own sig.params inst =
        (exclusiveLabels sig.params (own.params.map fun p => p.secret || own.result.secret)).map .leaf := by
      have hjoin :
          (own.paramTreesList.map (·.at inst)).map (·.join (own.resTree.at inst)) =
            (own.params.map fun p => p.secret || own.result.secret).map .leaf := by
        rw [hp, hr, List.map_map, List.map_map, List.map_map]
        refine List.map_congr_left fun p _ => by
          cases hp_sec : p.secret <;> cases hr_sec : own.result.secret <;>
            simp [hp_sec, LabelTree.join]
      cases name <;> simp only [finalLabels, calleeOf] <;> rw [hjoin, ← exclusiveLabels_map]
    rw [finals]; cases r : own.result.secret
    · simpa using (same r).2.1
    · exact
        ⟨by rw [externFinals_length passes₁ hw₁, externFinals_length passes₂ hw₂, ex₁, ex₂],
          fun k t hk v₁ v₂ _ _ => by
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hk)
          have := mem_exclusiveLabels ht'
          simp only [List.mem_map, Bool.or_true] at this
          obtain ⟨_, _, rfl⟩ := this
          exact ValAgree.of_allSecret rfl⟩

/-! ## Functions -/

private theorem fn_meaning_some {ctx : Ctx} {f : Fn} {args : List Val} {world : World}
    {res : CallResult} (h : f.meaning ctx args world = some res) :
    ∃ entry out fin,
      entryCells f.sig.params args 0 = some entry ∧
        f.body.eval ctx ⟨entry.params.reverse ++ entry.targets.reverse, world, 0⟩ = some out ∧
        finalValues out.state f.sig.params 0 = some fin ∧
        out.signal.result = some res.result ∧ fin = res.finals ∧ out.state.world = res.world := by
  simp only [Fn.meaning] at h; repeat' split at h <;> try (cases h; done)
  cases h; exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›, rfl, rfl⟩

/-- **A checked function noninterferes, given that externs do**: a function that Core's label
check, type check and borrow check accept at labels `own` noninterferes at every instantiation of
its label variables, when every extern call noninterferes for the labels the check gives it. This
is `Millipede.LabelSound.Statement` under the hypothesis `ExternsNoninterfere`. -/
private theorem noninterferes_of_externs (labels : Callee → Option FnLabels) (env : Oracle → Env) (f : Fn)
    (own : FnLabels) (prem : Premises labels env f own) (ext : ExternsNoninterfere .w64 labels)
    (inst : Nat → Bool) :
    Noninterferes labels f.sig.params (own.at inst) (fun o => f.meaning ⟨.w64, env o, o⟩) := by
  have ok := prem.labelled; dsimp only [fnOk] at ok
  split at ok
  · cases ok
  rename_i closed
  have hat :=
    forM_ok ok ((List.range own.vars).map inst)
      (by simpa using mem_instantiations ((List.range own.vars).map inst))
  rw [FnLabels.at_congr (j := fun v => ((List.range own.vars).map inst).getD v false)
      (by simpa using closed) (fun v hv => by simp [hv])]
  obtain ⟨plen, hfinals, hslices, out, hbody, hval⟩ := fnAt_ok hat
  generalize (fun v => ((List.range own.vars).map inst).getD v false) = inst' at hbody hval ⊢
  intro o₁ o₂ args₁ args₂ _ _ r₁ r₂ agree trace pub shape fit₁ fit₂ m₁ m₂
  have free₁ : ∀ v ∈ args₁, refFree v = true := fit₁.mem fun _ _ fits => fits.refFree
  have free₂ : ∀ v ∈ args₂, refFree v = true := fit₂.mem fun _ _ fits => fits.refFree
  obtain ⟨e₁, x₁, fin₁, he₁, hx₁, hfin₁, hres₁, hfe₁, hw₁⟩ := fn_meaning_some m₁
  obtain ⟨e₂, x₂, fin₂, he₂, hx₂, hfin₂, hres₂, hfe₂, hw₂⟩ := fn_meaning_some m₂
  have fnTyped (o : Oracle) {args w e} (fit : Each PassedFits f.sig.params args)
    (he : Core.entryCells f.sig.params args 0 = some e) :
    ∀
      x ∈
        Borrow.NoAlias.visits ⟨.w64, env o, o⟩ f.body ⟨e.params.reverse ++ e.targets.reverse, w, 0⟩,
      TypeSound.Typed ⟨.w64, env o, o⟩ x := by
    simpa only [Borrow.NoAlias.fnVisits, he] using
      TypeSound.fn_typed (ctx := ⟨.w64, env o, o⟩)
        ⟨prem.checked, prem.borrowed, fun sym sig m => prem.fits sym sig m o, fun sym _ =>
          prem.envOk.refFree sym o⟩
        (world := w) fit
  have fnRun (o : Oracle) {args w e} (fit : Each PassedFits f.sig.params args)
      (he : Core.entryCells f.sig.params args 0 = some e) :
      ∀
        x ∈
          Borrow.NoAlias.visits ⟨.w64, env o, o⟩ f.body
            ⟨e.params.reverse ++ e.targets.reverse, w, 0⟩,
        VisitRun ⟨.w64, env o, o⟩ x := by
    obtain ⟨_, tyB, typed, -, -, run⟩ :=
      TypeSound.fn_entry_run (ctx := ⟨.w64, env o, o⟩)
        ⟨prem.checked, prem.borrowed, fun sym sig m => prem.fits sym sig m o, fun sym _ =>
          prem.envOk.refFree sym o⟩
        (world := w) fit he
    exact visits_run ⟨.w64, env o, o⟩ f.body _ _ tyB run typed
  have len : (own.paramTreesList.map (·.at inst')).length = f.sig.params.length := by simpa using plen
  have lk :=
    lockLens (scope := ⟨labels, own.resTree.at inst'⟩) prem.envOk ext agree hbody
      (start_rel_lens len pub (ShapeAgree.congr (slicesFit_iff hslices) shape) fit₁ fit₂
        free₁ free₂ he₁ he₂ trace)
      (fnTyped o₁ fit₁ he₁) (fnTyped o₂ fit₂ he₂)
      (fnRun o₁ fit₁ he₁) (fnRun o₂ fit₂ he₂)
      (fun sym sig member own' inst' hown => prem.callees sym sig member own' hown inst') hx₁ hx₂
  refine
    ⟨by
      rw [← hw₁, ← hw₂]; exact lk.1.rel.world, ?_, ?_⟩
  · cases hsec : (own.resTree.at inst').allSecret
    · have quiet : out.exit = false := by
        cases e : out.exit
        · rfl
        · exfalso
          have := exit_result_lens hbody e
          simp only [this] at hsec
          cases hsec
      have ag := lk.2 quiet
      cases hs₁ : x₁.signal <;> cases hs₂ : x₂.signal <;>
        simp only [Signal.result, Agree, hs₁, hs₂, Option.some.injEq] at hres₁ hres₂ ag <;>
        first
        | contradiction
        | (subst hres₁ hres₂; exact ValAgree.mono hval ag)
        | (subst hres₁ hres₂; exact ag)
    · exact ValAgree.of_allSecret hsec
  · show PublicAgree (own.finalTreesList.map (·.at inst')) r₁.finals r₂.finals
    rw [hfinals, exclusiveLabels_map, ← hfe₁, ← hfe₂]
    exact
      finalValues_agree len
        (fun j c v₁ v₂ hc => by
          rw [Nat.zero_add]; exact lk.1.rel.cellAt_same hc v₁ v₂)
        hfin₁ hfin₂

/-- **Core's label check is sound**: a function the label, type and borrow checks accept
noninterferes at every instantiation of its label variables, under `Premises`. -/
private theorem statement : Statement := fun labels env f own prem inst =>
  noninterferes_of_externs labels env f own prem (externs_noninterfere .w64 labels) inst

end Millipede.LabelSound
