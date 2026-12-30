module

public import Millipede.Compile.LabelSoundLock
public import Millipede.Core.LayoutProofs
import Millipede.Core.SemProofs

/-!
# Functions the label check accepts noninterfere

`statement` proves `Millipede.LabelSound.Statement`: every function Core's label, type and borrow
checks accept noninterferes at every instantiation of its label variables. `externs_noninterfere`
proves that each extern call noninterferes for the labels the check gives it.

The entry-store proofs (`start_rel` and `start_rel_lens`) share a single `EntryStep` inversion of
`Core.entryCells` and `Pair`-based two-run entry lemmas.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree bind_eq_ok)
open Millipede.TypeSound (Each PassedFits MeaningFits)

/-! ## Instantiations -/

/-- A succeeding `List.forM` implies every list member passes the check. -/
public theorem forM_ok {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hx => by simp at hx
  | _ :: _, h, x, hx => by
    obtain ⟨_, hu, h⟩ := bind_eq_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact forM_ok h x hx

/-- Every boolean list of length `l.length` appears in `instantiations l.length`. -/
public theorem mem_instantiations : ∀ (l : List Bool), l ∈ instantiations l.length
  | [] => by simp [instantiations]
  | b :: l => by
    simp only [instantiations, List.length_cons, List.mem_flatMap]
    exact ⟨l, mem_instantiations l, by cases b <;> simp⟩

/-- `List.any` agrees on two predicates that agree on every member of the list. -/
private theorem any_congr {xs : List Nat} {i j : Nat → Bool} (h : ∀ v ∈ xs, i v = j v) :
    xs.any i = xs.any j := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp only [List.any_cons, h x (by simp), ih fun v hv => h v (by simp [hv])]

/-- A closed signature label evaluates identically under instantiations agreeing below `vars`. -/
private theorem SigLabel.at_congr {vars : Nat} {i j : Nat → Bool} (h : ∀ v < vars, i v = j v) :
    ∀ (l : SigLabel), l.vars.all (· < vars) = true → l.at i = l.at j := fun l cl => by
  simp only [SigLabel.at]
  rw [any_congr fun v hv => h v (by simpa using List.all_eq_true.mp cl v hv)]

mutual
/-- A closed signature label tree evaluates identically under instantiations agreeing below
`vars`. -/
private theorem SigLabelTree.at_congr {vars : Nat} {i j : Nat → Bool} (h : ∀ v < vars, i v = j v) :
    ∀ (t : SigLabelTree), t.closed vars = true → t.at i = t.at j
  | .leaf l, cl => congrArg LabelTree.leaf (SigLabel.at_congr h l cl)
  | .node l fs, cl => by
    simp only [SigLabelTree.closed, Bool.and_eq_true] at cl
    simp only [SigLabelTree.at]
    rw [SigLabel.at_congr h l cl.1, SigLabelTree.atList_congr h fs cl.2]
/-- A closed list of signature label trees evaluates identically under instantiations agreeing
below `vars`. -/
private theorem SigLabelTree.atList_congr {vars : Nat} {i j : Nat → Bool}
    (h : ∀ v < vars, i v = j v) :
    ∀ (fs : List SigLabelTree),
      SigLabelTree.closedList vars fs = true → SigLabelTree.atList i fs = SigLabelTree.atList j fs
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

/-! ## The store at entry -/

/-- The labels of a function's target cells, oldest first. -/
private def targetCells (tys : List Ty) (trees : List LabelTree) : List Cell :=
  ((tys.zip trees).filter (·.1.isByRef)).map fun pair => ⟨pair.2, false⟩

/-- The labels of a function's parameter cells, oldest first. -/
private def paramCells (tys : List Ty) (trees : List LabelTree) : List Cell :=
  (tys.zip trees).map fun pair => ⟨pair.2, pair.1.isByRef⟩

/-- `LabelCheck.entryCells` is the reverse of target cells followed by parameter cells. -/
private theorem entryCells_eq (tys : List Ty) (trees : List LabelTree) :
    LabelCheck.entryCells tys trees = (targetCells tys trees ++ paramCells tys trees).reverse := by
  simp [LabelCheck.entryCells, targetCells, paramCells]

/-- Target cells prepend a non-reference cell for a by-reference parameter. -/
private theorem targetCells_byRef {ty : Ty} {tys : List Ty} {t : LabelTree} {ts : List LabelTree}
    (h : ty.isByRef = true) :
    targetCells (ty :: tys) (t :: ts) = ⟨t, false⟩ :: targetCells tys ts := by simp [targetCells, h]

/-- Target cells are unchanged by a by-value parameter. -/
private theorem targetCells_byVal {ty : Ty} {tys : List Ty} {t : LabelTree} {ts : List LabelTree}
    (h : ty.isByRef = false) : targetCells (ty :: tys) (t :: ts) = targetCells tys ts := by
  simp [targetCells, h]

/-- Evidence describing the target cell at offset `j` pointed to by a by-reference parameter cell
at index `k`. This is proof-only evidence. -/
private structure ParamRefTarget (next : Nat) (tys : List Ty) (trees : List LabelTree) (k : Nat)
    (c : Cell) (v : Val) (j : Nat) : Prop where
  /-- `v` targets level `next + j` with empty selector -/
  points : v.target = some ⟨next + j, []⟩
  /-- target cell `j` holds `c.label` as a non-reference cell -/
  targetCell : (targetCells tys trees)[j]? = some ⟨c.label, false⟩
  /-- filtered by-reference parameter `j` matches parameter `k` -/
  paramTy : (tys.filter Ty.isByRef)[j]? = tys[k]?

/-- What the entry cells of one run hold with target cells numbered from level `next`. This is
proof-only evidence. -/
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
        (c.ref = false → v ∈ vals) ∧ (c.ref = true → ∃ j, ParamRefTarget next tys trees k c v j)

/-- Extending `EntryOk` with a by-reference parameter preserves `EntryOk`. -/
private theorem EntryOk.byRef {next : Nat} {tys : List Ty} {trees : List LabelTree}
    {vals : List Val} {e : EntryCells} (ok : EntryOk (next + 1) tys trees vals e) :
    ∀ {ty : Ty} {t : LabelTree} {v p : Val},
      ty.isByRef = true →
        p.target = some ⟨next, []⟩ →
        EntryOk next (ty :: tys) (t :: trees) (v :: vals) ⟨p :: e.params, v :: e.targets⟩ := by
  intro ty t v p byRef points
  refine
    ⟨by simp [targetCells_byRef byRef, ok.targets], fun w hw => by
      rcases List.mem_cons.mp hw with rfl | h
      · exact .head _
      · exact .tail _ (ok.target w h), by simpa [paramCells] using ok.params, fun k c w hc hw => ?_⟩
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw
    subst hc hw
    exact
      ⟨by simp [byRef], fun _ => ⟨0, ⟨points, by simp [targetCells_byRef byRef], by simp [byRef]⟩⟩⟩
  | succ
    k =>
    obtain ⟨byVal, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw)
    exact
      ⟨fun r => .tail _ (byVal r), fun r =>
        let ⟨j, rt⟩ := ref r
        ⟨j + 1,
          ⟨by rw [rt.points, show next + 1 + j = next + (j + 1) by omega], by
            simpa [targetCells_byRef byRef] using rt.targetCell, by
            simpa [byRef] using rt.paramTy⟩⟩⟩

/-- Extending `EntryOk` with a by-value parameter preserves `EntryOk`. -/
private theorem EntryOk.byVal {next : Nat} {tys : List Ty} {trees : List LabelTree}
    {vals : List Val} {e : EntryCells} (ok : EntryOk next tys trees vals e) :
    ∀ {ty : Ty} {t : LabelTree} {v : Val},
      ty.isByRef = false →
        EntryOk next (ty :: tys) (t :: trees) (v :: vals) ⟨v :: e.params, e.targets⟩ := by
  intro ty t v byVal
  refine
    ⟨by
      rw [targetCells_byVal byVal]
      exact ok.targets, fun _ hw => .tail _ (ok.target _ hw), by simpa [paramCells] using ok.params,
      fun k c w hc hw => ?_⟩
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw
    subst hc hw
    exact ⟨fun _ => .head _, by simp [byVal]⟩
  | succ
    k =>
    obtain ⟨bv, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw)
    exact
      ⟨fun r => .tail _ (bv r), fun r =>
        let ⟨j, rt⟩ := ref r
        ⟨j,
          ⟨rt.points, by simpa [targetCells_byVal byVal] using rt.targetCell, by
            simpa [byVal] using rt.paramTy⟩⟩⟩

/-- Pointwise agreement on target cells is preserved by consing an agreeing cell pair. -/
private theorem agree_cons {cs : List Cell} {xs ys : List Val} {c₀ : Cell} {vp : Pair Val}
    (h₀ : ValAgree c₀.label vp.left vp.right)
    (h :
      ∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
        cs[j]? = some c → xs[j]? = some v₁ → ys[j]? = some v₂ → ValAgree c.label v₁ v₂) :
    ∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
      (c₀ :: cs)[j]? = some c →
        (vp.left :: xs)[j]? = some v₁ → (vp.right :: ys)[j]? = some v₂ → ValAgree c.label v₁ v₂
  | 0, c, v₁, v₂, hc, h₁, h₂ => by
    simp at hc h₁ h₂
    subst hc h₁ h₂
    exact h₀
  | j + 1, c, v₁, v₂, hc, h₁, h₂ => by
    simpa using h j c v₁ v₂ (by simpa using hc) (by simpa using h₁) (by simpa using h₂)

/-- Agreement on a head pair and tail lists extends to `PublicAgree` on the cons lists. -/
private theorem PublicAgree.cons {t : LabelTree} {ts : List LabelTree} {vp : Pair Val}
    {vsp : Pair (List Val)} (head : ValAgree t vp.left vp.right)
    (tail : PublicAgree ts vsp.left vsp.right) :
    PublicAgree (t :: ts) (vp.left :: vsp.left) (vp.right :: vsp.right) :=
  ⟨by simp [tail.1], fun k t' hk v₁' v₂' h₁ h₂ => by
    cases k with
    | zero =>
      simp at hk h₁ h₂
      subst hk h₁ h₂
      exact head
    | succ k =>
      exact tail.2 k t' (by simpa using hk) v₁' v₂' (by simpa using h₁) (by simpa using h₂)⟩

/-- Agreement on lists implies `ShapeAgree` on their tails. -/
private theorem ShapeAgree.tail {b : Bool} {bs : List Bool} {vp : Pair Val} {vsp : Pair (List Val)}
    (h : ShapeAgree (b :: bs) (vp.left :: vsp.left) (vp.right :: vsp.right)) :
    ShapeAgree bs vsp.left vsp.right := fun k e₁ e₂ hk h₁ h₂ =>
  h (k + 1) e₁ e₂ (by simpa using hk) (by simpa using h₁) (by simpa using h₂)

/-- What `Core.entryCells` puts in the cell of a reference or slice parameter whose target cell is
at level `next`. -/
private def entryParam (ty : Ty) (next : Nat) (v : Val) : Val :=
  match ty, v with
  | .slice _ _, .agg elems => .slice ⟨next, []⟩ 0 elems.length
  | _, _ => .ref ⟨next, []⟩

/-- `entryParam` always produces a reference or slice targeting level `next` with empty
selector. -/
private theorem entryParam_target (ty : Ty) (next : Nat) (v : Val) :
    (entryParam ty next v).target = some ⟨next, []⟩ := by
  unfold entryParam
  split <;> rfl

/-- Classification of a single step of `Core.entryCells (ty :: tys) (v :: vs) next = some e`. This
is proof-only evidence. -/
private inductive EntryStep (ty : Ty) (tys : List Ty) (v : Val) (vs : List Val) (next : Nat)
    (e : EntryCells) : Prop where
  /-- by-reference parameter: allocates a target cell at `next` and points `entryParam` at it -/
  |
  byRef (rest : EntryCells) (isByRef : ty.isByRef = true)
    (isAgg : Inline.isSlice ty = true → ∃ elems, v = .agg elems)
    (tailOk : Core.entryCells tys vs (next + 1) = some rest)
    (entryEq : e = ⟨entryParam ty next v :: rest.params, v :: rest.targets⟩)
  /-- by-value parameter: places `v` directly into the parameter cell -/
  |
  byVal (rest : EntryCells) (notByRef : ty.isByRef = false)
    (tailOk : Core.entryCells tys vs next = some rest)
    (entryEq : e = ⟨v :: rest.params, rest.targets⟩)

/-- A succeeding `Core.entryCells` on a cons pair splits via `EntryStep`. -/
private theorem entryCells_cons {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} :
    ∀ {next : Nat} {e : EntryCells},
      Core.entryCells (ty :: tys) (v :: vs) next = some e → EntryStep ty tys v vs next e := by
  intro next e h
  cases ty with
  | ref _
    _ =>
    obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp (by simpa [Core.entryCells] using h)
    exact .byRef l rfl nofun hl (by simpa [entryParam] using he.symm)
  | slice _ _ =>
    cases v with
    | agg
      elems =>
      obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp (by simpa [Core.entryCells] using h)
      exact .byRef l rfl (fun _ => ⟨elems, rfl⟩) hl (by simpa [entryParam] using he.symm)
    | _ => simp [Core.entryCells] at h
  | _ =>
    obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp (by simpa [Core.entryCells] using h)
    exact .byVal l rfl hl he.symm

/-- Combined relation between two runs' entry cells produced by `entry_rel`. This is proof-only
evidence. -/
private structure EntryRelOk (next : Nat) (tys : List Ty) (trees : List LabelTree)
    (vsp : Pair (List Val)) (ep : Pair EntryCells) : Prop where
  /-- the first entry cells satisfy `EntryOk` -/
  ok₁ : EntryOk next tys trees vsp.left ep.left
  /-- the second entry cells satisfy `EntryOk` -/
  ok₂ : EntryOk next tys trees vsp.right ep.right
  /-- corresponding target cells agree at their label trees -/
  targetsAgree :
    ∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
      (targetCells tys trees)[j]? = some c →
        ep.left.targets[j]? = some v₁ → ep.right.targets[j]? = some v₂ → ValAgree c.label v₁ v₂
  /-- corresponding parameter cells are identical when references and agree when values -/
  paramsAgree :
    ∀ (k : Nat) (c : Cell),
      (paramCells tys trees)[k]? = some c →
        (c.ref = true → ep.left.params[k]? = ep.right.params[k]?) ∧
          (c.ref = false →
            ∀ v₁ v₂,
              ep.left.params[k]? = some v₁ → ep.right.params[k]? = some v₂ → ValAgree c.label v₁ v₂)
  /-- corresponding slice parameters have equal slice length -/
  sliceLen :
    ∀ (k : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
      ep.left.params[k]? = some (.slice a₁ s₁ n₁) →
        ep.right.params[k]? = some (.slice a₂ s₂ n₂) → n₁ = n₂

/-- Premises for `entry_rel_byRef`. This is proof-only evidence. -/
private structure EntryByRefOk (ty : Ty) (t : LabelTree) (vp : Pair Val) : Prop where
  /-- parameter `ty` is passed by reference -/
  isByRef : ty.isByRef = true
  /-- the two argument values agree at `t` -/
  same : ValAgree t vp.left vp.right
  /-- slice arguments in the first run are aggregates -/
  agg₁ : Inline.isSlice ty = true → ∃ elems, vp.left = .agg elems
  /-- slice arguments in the second run are aggregates -/
  agg₂ : Inline.isSlice ty = true → ∃ elems, vp.right = .agg elems
  /-- slice arguments have equal length across the two runs -/
  shapeHead :
    Inline.isSlice ty = true →
      ∀ e₁ e₂, vp.left = .agg e₁ → vp.right = .agg e₂ → e₁.length = e₂.length

/-- By-reference step of `entry_rel`. -/
private theorem entry_rel_byRef {next : Nat} {tys : List Ty} {trees : List LabelTree}
    {vsp : Pair (List Val)} {ep : Pair EntryCells} (ih : EntryRelOk (next + 1) tys trees vsp ep) :
    ∀ {ty : Ty} {t : LabelTree} {vp : Pair Val},
      EntryByRefOk ty t vp →
        EntryRelOk next (ty :: tys) (t :: trees) ⟨vp.left :: vsp.left, vp.right :: vsp.right⟩
          ⟨⟨entryParam ty next vp.left :: ep.left.params, vp.left :: ep.left.targets⟩,
            ⟨entryParam ty next vp.right :: ep.right.params, vp.right :: ep.right.targets⟩⟩ := by
  intro ty t vp ok
  have br := ok.isByRef
  have paramSame : entryParam ty next vp.left = entryParam ty next vp.right := by
    cases ty <;> simp only [entryParam]
    case slice =>
      obtain ⟨e₁, he₁⟩ := ok.agg₁ rfl
      obtain ⟨e₂, he₂⟩ := ok.agg₂ rfl
      rw [he₁, he₂]
      simp [ok.shapeHead rfl e₁ e₂ he₁ he₂]
    all_goals rfl
  refine
    ⟨ih.ok₁.byRef br (entryParam_target ..), ih.ok₂.byRef br (entryParam_target ..), by
      rw [targetCells_byRef br]
      exact agree_cons (vp := vp) ok.same ih.targetsAgree, fun k c hc => by
      cases k with
      | zero =>
        simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at hc
        subst hc
        exact ⟨fun _ => by simp [paramSame], fun h => by simp [br] at h⟩
      | succ k => exact ih.paramsAgree k c (by simpa [paramCells] using hc),
      fun k a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_⟩
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at g₁ g₂
    rw [paramSame, g₂, Val.slice.injEq] at g₁
    exact g₁.2.2.symm
  | succ k => exact ih.sliceLen k a₁ a₂ s₁ s₂ n₁ n₂ (by simpa using g₁) (by simpa using g₂)

/-- By-value step of `entry_rel`. -/
private theorem entry_rel_byVal {next : Nat} {tys : List Ty} {trees : List LabelTree}
    {vsp : Pair (List Val)} {ep : Pair EntryCells} (tail : EntryRelOk next tys trees vsp ep) :
    ∀ {ty : Ty} {t : LabelTree} {vp : Pair Val},
      ty.isByRef = false →
        ValAgree t vp.left vp.right →
        refFree vp.left = true →
        EntryRelOk next (ty :: tys) (t :: trees) ⟨vp.left :: vsp.left, vp.right :: vsp.right⟩
          ⟨⟨vp.left :: ep.left.params, ep.left.targets⟩,
            ⟨vp.right :: ep.right.params, ep.right.targets⟩⟩ := by
  intro ty t vp notByRef same free₁
  refine
    ⟨tail.ok₁.byVal notByRef, tail.ok₂.byVal notByRef, by
      rw [targetCells_byVal notByRef]
      exact tail.targetsAgree, fun k c hc => by
      cases k with
      | zero =>
        simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at hc
        subst hc
        exact
          ⟨fun h => by simp [notByRef] at h, fun _ v₁' v₂' h₁' h₂' => by
            simp at h₁' h₂'
            subst h₁' h₂'
            exact same⟩
      | succ k => exact tail.paramsAgree k c (by simpa [paramCells] using hc),
      fun k a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_⟩
  cases k with
  | zero =>
    simp at g₁
    rw [g₁] at free₁
    simp [Borrow.NoAlias.pointsBelow] at free₁
  | succ k => exact tail.sliceLen k a₁ a₂ s₁ s₂ n₁ n₂ (by simpa using g₁) (by simpa using g₂)

/-- Premises for `entry_rel`. This is proof-only evidence. -/
private structure EntryArgsOk (tys : List Ty) (trees : List LabelTree) (vsp : Pair (List Val))
    (next : Nat) (ep : Pair EntryCells) : Prop where
  /-- parameter label tree count matches `tys.length` -/
  len : trees.length = tys.length
  /-- arguments agree at `trees` -/
  agree : PublicAgree trees vsp.left vsp.right
  /-- slice arguments have equal lengths -/
  shape : ShapeAgree (tys.map Inline.isSlice) vsp.left vsp.right
  /-- first run's arguments hold no reference -/
  free₁ : ∀ v ∈ vsp.left, refFree v = true
  /-- second run's arguments hold no reference -/
  free₂ : ∀ v ∈ vsp.right, refFree v = true
  /-- `Core.entryCells` builds `ep.left` from `vsp.left` -/
  entry₁ : Core.entryCells tys vsp.left next = some ep.left
  /-- `Core.entryCells` builds `ep.right` from `vsp.right` -/
  entry₂ : Core.entryCells tys vsp.right next = some ep.right

/-- Two runs' entry cells from agreeing arguments satisfy `EntryRelOk`. -/
private theorem entry_rel {tys : List Ty} :
    ∀ {trees : List LabelTree} {vsp : Pair (List Val)} {next : Nat} {ep : Pair EntryCells},
      EntryArgsOk tys trees vsp next ep → EntryRelOk next tys trees vsp ep := by
  induction tys with
  | nil =>
    intro trees ⟨vals₁, vals₂⟩ next ⟨e₁, e₂⟩ p
    have h₁ := p.entry₁
    have h₂ := p.entry₂
    cases vals₁ <;> cases vals₂ <;> simp [Core.entryCells] at h₁ h₂
    subst h₁ h₂
    obtain rfl : trees = [] := List.eq_nil_of_length_eq_zero p.len
    exact
      ⟨⟨rfl, by simp, rfl, by simp [paramCells]⟩, ⟨rfl, by simp, rfl, by simp [paramCells]⟩, by
        simp [targetCells], by simp [paramCells], by simp⟩
  | cons ty tys ih =>
    intro trees ⟨vals₁, vals₂⟩ next ⟨e₁, e₂⟩ p
    have len := p.len
    have agree := p.agree
    have shape := p.shape
    have free₁ := p.free₁
    have free₂ := p.free₂
    have h₁ := p.entry₁
    have h₂ := p.entry₂
    dsimp only at h₁ h₂
    rcases trees with _ | ⟨t, ts⟩
    · cases len
    rcases vals₁ with _ | ⟨v₁, vs₁⟩ <;> rcases vals₂ with _ | ⟨v₂, vs₂⟩ <;>
      first
      | cases h₁
      | cases h₂
      | skip
    have same := PublicAgree.head agree
    have ih' {nxt l₁ l₂} (hl₁ : Core.entryCells tys vs₁ nxt = some l₁)
      (hl₂ : Core.entryCells tys vs₂ nxt = some l₂) :=
      ih (vsp := ⟨vs₁, vs₂⟩) (ep := ⟨l₁, l₂⟩)
        ⟨by simpa using len, PublicAgree.tail agree,
          ShapeAgree.tail (vp := ⟨v₁, v₂⟩) (vsp := ⟨vs₁, vs₂⟩) shape, fun v hv =>
          free₁ v (.tail _ hv), fun v hv => free₂ v (.tail _ hv), hl₁, hl₂⟩
    cases entryCells_cons h₁ <;> cases entryCells_cons h₂
    · rw [‹e₁ = _›, ‹e₂ = _›]
      exact
        entry_rel_byRef (vp := ⟨v₁, v₂⟩) (ih' ‹_› ‹_›)
          ⟨‹_›, same, ‹_›, ‹_›, fun sl a b ha hb =>
            shape 0 a b (by simp [sl]) (by simpa using ha) (by simpa using hb)⟩
    · simp_all
    · simp_all
    · rw [‹e₁ = _›, ‹e₂ = _›]
      exact entry_rel_byVal (vp := ⟨v₁, v₂⟩) (ih' ‹_› ‹_›) ‹_› same (free₁ v₁ (.head _))

/-- Evidence that a reference or slice value `v` at level `lvl` points along `path` to an older
non-reference cell in `cs` with label `c.label`. This is proof-only evidence. -/
private structure LevelRefTarget (cs : List Cell) (lvl : Nat) (c : Cell) (v : Val) (path : Path) :
    Prop where
  /-- `v` targets `path` -/
  points : v.target = some path
  /-- `path` selects the whole target cell -/
  selNil : path.sel = []
  /-- `path.root` is strictly older than `lvl` -/
  below : path.root < lvl
  /-- target cell at `path.root` is a non-reference cell with label `c.label` -/
  cellEq : cs[path.root]? = some ⟨c.label, false⟩

/-- Level-wise cell invariant from oldest to newest ensuring value cells are reference-free and
reference or slice cells point to older non-reference cells with matching labels. This is a
`Prop`. -/
private def LevelsOk (cs : List Cell) (vs : List Val) : Prop :=
  ∀ (lvl : Nat) (c : Cell) (v : Val),
    cs[lvl]? = some c →
      vs[lvl]? = some v →
      (c.ref = false → refFree v = true) ∧ (c.ref = true → ∃ path, LevelRefTarget cs lvl c v path)

/-- Reversing level-wise `LevelsOk` cells produces a store satisfying `Holds`. -/
private theorem holds_levels {cs : List Cell} {vs : List Val} {w : World} {n : Nat}
    (len : vs.length = cs.length) (ok : LevelsOk cs vs) : Holds cs.reverse ⟨vs.reverse, w, n⟩ := by
  refine ⟨by simp [len], fun idx c v hc hv => ?_⟩
  have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
  rw [List.getElem?_reverse (by simpa using lt)] at hc
  rw [List.getElem?_reverse (by simpa [len] using lt), len] at hv
  obtain ⟨free, ref⟩ := ok _ c v hc hv
  refine ⟨free, fun r => ?_⟩
  obtain ⟨path, rt⟩ := ref r
  have hbelow := rt.below
  refine
    ⟨⟨path, ⟨c.label, false⟩⟩,
      ⟨rt.points, by
        simp
        omega, ?_, rfl, by simp [rt.selNil, LabelTree.atPath]⟩⟩
  rw [List.getElem?_reverse
      (by
        simp
        omega),
    List.length_reverse, show cs.length - 1 - (cs.length - 1 - path.root) = path.root by omega]
  exact rt.cellEq

/-- Premises for `rel_levels`. This is proof-only evidence. -/
private structure RelLevelsOk (labels : Callee → Option FnLabels) (cs : List Cell)
    (vsp : Pair (List Val)) (wp : Pair World) : Prop where
  /-- first value list length matches `cs.length` -/
  len₁ : vsp.left.length = cs.length
  /-- second value list length matches `cs.length` -/
  len₂ : vsp.right.length = cs.length
  /-- first value list satisfies `LevelsOk` -/
  ok₁ : LevelsOk cs vsp.left
  /-- second value list satisfies `LevelsOk` -/
  ok₂ : LevelsOk cs vsp.right
  /-- corresponding cells agree level by level -/
  same :
    ∀ (lvl : Nat) (c : Cell),
      cs[lvl]? = some c →
        (c.ref = true → c.label.allSecret = false → vsp.left[lvl]? = vsp.right[lvl]?) ∧
          (c.ref = false →
            ∀ v₁ v₂, vsp.left[lvl]? = some v₁ → vsp.right[lvl]? = some v₂ → ValAgree c.label v₁ v₂)
  /-- corresponding slice cells have equal slice length -/
  slice :
    ∀ (lvl : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
      vsp.left[lvl]? = some (.slice a₁ s₁ n₁) → vsp.right[lvl]? = some (.slice a₂ s₂ n₂) → n₁ = n₂
  /-- starting worlds agree on public extern events -/
  world : publicTrace labels wp.left = publicTrace labels wp.right

/-- Level-wise cell agreement establishes `Rel` on reversed stores. -/
private theorem rel_levels {labels : Callee → Option FnLabels} {cs : List Cell}
    {vsp : Pair (List Val)} {wp : Pair World} (p : RelLevelsOk labels cs vsp wp) :
    Rel ⟨labels, cs.reverse⟩ ⟨vsp.left.reverse, wp.left, 0⟩ ⟨vsp.right.reverse, wp.right, 0⟩ := by
  refine
    ⟨holds_levels p.len₁ p.ok₁, holds_levels p.len₂ p.ok₂, fun idx c hc => ?_,
      fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, p.world⟩
  · have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
    rw [List.getElem?_reverse (by simpa using lt)] at hc
    simp only
    rw [List.getElem?_reverse (by simpa [p.len₁] using lt),
      List.getElem?_reverse (by simpa [p.len₂] using lt), p.len₁, p.len₂]
    exact p.same _ c hc
  · have lt : idx < cs.length := by
      have hlt := (List.getElem?_eq_some_iff.mp g₁).1
      simp [p.len₁] at hlt
      exact hlt
    simp only at g₁ g₂
    rw [List.getElem?_reverse (by simpa [p.len₁] using lt), p.len₁] at g₁
    rw [List.getElem?_reverse (by simpa [p.len₂] using lt), p.len₂] at g₂
    exact p.slice _ a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

/-- `EntryOk` at level 0 with reference-free arguments implies `LevelsOk`. -/
private theorem EntryOk.levels {tys : List Ty} {trees : List LabelTree} {vals : List Val}
    {e : EntryCells} (ok : EntryOk 0 tys trees vals e) (free : ∀ v ∈ vals, refFree v = true) :
    LevelsOk (targetCells tys trees ++ paramCells tys trees) (e.targets ++ e.params) := by
  intro lvl c v hc hv
  by_cases lt : lvl < (targetCells tys trees).length
  · rw [List.getElem?_append_left lt] at hc
    rw [List.getElem?_append_left (Nat.lt_of_lt_of_eq lt ok.targets.symm)] at hv
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
    exact ⟨fun _ => free v (ok.target v (List.mem_of_getElem? hv)), nofun⟩
  · have := ok.targets
    rw [List.getElem?_append_right (by omega)] at hc
    rw [List.getElem?_append_right (by omega), ok.targets] at hv
    obtain ⟨byVal, ref⟩ := ok.param _ c v hc hv
    cases r : c.ref
    · exact ⟨fun _ => free v (byVal r), nofun⟩
    obtain ⟨j, rt⟩ := ref r
    have jlt := (List.getElem?_eq_some_iff.mp rt.targetCell).1
    exact
      ⟨nofun, fun _ =>
        ⟨⟨0 + j, []⟩,
          ⟨rt.points, rfl, by
            simp
            omega, by simpa [List.getElem?_append_left jlt] using rt.targetCell⟩⟩⟩

/-- Two-run entry data for `start_rel` and `start_rel_lens`. This is data. -/
public structure StartRelSite where
  /-- the function-label map -/
  labels : Callee → Option FnLabels
  /-- the function parameter types -/
  tys : List Ty
  /-- the instantiated parameter label trees -/
  trees : List LabelTree
  /-- the first run's passed arguments -/
  args₁ : List Val
  /-- the second run's passed arguments -/
  args₂ : List Val
  /-- the first run's entry cells -/
  entry₁ : EntryCells
  /-- the second run's entry cells -/
  entry₂ : EntryCells
  /-- the first run's starting world -/
  world₁ : World
  /-- the second run's starting world -/
  world₂ : World

/-- Shared premises for `start_rel` and `start_rel_lens`. This is proof-only evidence. -/
public structure StartRelOk (s : StartRelSite) : Prop where
  /-- parameter label tree count matches `s.tys.length` -/
  len : s.trees.length = s.tys.length
  /-- arguments agree at `s.trees` -/
  agree : PublicAgree s.trees s.args₁ s.args₂
  /-- slice arguments have equal lengths -/
  shape : ShapeAgree (s.tys.map Inline.isSlice) s.args₁ s.args₂
  /-- the first run's arguments hold no reference -/
  free₁ : ∀ v ∈ s.args₁, refFree v = true
  /-- the second run's arguments hold no reference -/
  free₂ : ∀ v ∈ s.args₂, refFree v = true
  /-- `Core.entryCells` builds `s.entry₁` from `s.args₁` -/
  entry₁Eq : Core.entryCells s.tys s.args₁ 0 = some s.entry₁
  /-- `Core.entryCells` builds `s.entry₂` from `s.args₂` -/
  entry₂Eq : Core.entryCells s.tys s.args₂ 0 = some s.entry₂
  /-- starting worlds agree on public extern events -/
  world : publicTrace s.labels s.world₁ = publicTrace s.labels s.world₂

/-- The stores a function's body starts from, for two calls whose arguments agree on the public
parameters and on the lengths of the slices and hold no reference, are related at the labels the
check gives the entry cells. -/
public theorem start_rel {s : StartRelSite} (ok : StartRelOk s) :
    Rel ⟨s.labels, LabelCheck.entryCells s.tys s.trees⟩
      ⟨s.entry₁.params.reverse ++ s.entry₁.targets.reverse, s.world₁, 0⟩
      ⟨s.entry₂.params.reverse ++ s.entry₂.targets.reverse, s.world₂, 0⟩ := by
  have er :=
    entry_rel (vsp := ⟨s.args₁, s.args₂⟩) (ep := ⟨s.entry₁, s.entry₂⟩)
      ⟨ok.len, ok.agree, ok.shape, ok.free₁, ok.free₂, ok.entry₁Eq, ok.entry₂Eq⟩
  have ht₁ : s.entry₁.targets.length = (targetCells s.tys s.trees).length := er.ok₁.targets
  have ht₂ : s.entry₂.targets.length = (targetCells s.tys s.trees).length := er.ok₂.targets
  rw [entryCells_eq, ← List.reverse_append, ← List.reverse_append]
  refine
    rel_levels (vsp := ⟨s.entry₁.targets ++ s.entry₁.params, s.entry₂.targets ++ s.entry₂.params⟩)
      (wp := ⟨s.world₁, s.world₂⟩)
      ⟨by simp [ht₁, er.ok₁.params], by simp [ht₂, er.ok₂.params], er.ok₁.levels ok.free₁,
        er.ok₂.levels ok.free₂, fun lvl c hc => ?_, fun lvl a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, ok.world⟩
  · by_cases lt : lvl < (targetCells s.tys s.trees).length
    · rw [List.getElem?_append_left lt] at hc
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
      rw [List.getElem?_append_left (Nat.lt_of_lt_of_eq lt ht₁.symm),
        List.getElem?_append_left (Nat.lt_of_lt_of_eq lt ht₂.symm)]
      exact ⟨nofun, fun _ v₁ v₂ h₁ h₂ => er.targetsAgree _ _ v₁ v₂ hc h₁ h₂⟩
    · rw [List.getElem?_append_right (by omega)] at hc
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ht₁, ht₂]
      exact ⟨fun hr _ => (er.paramsAgree _ c hc).1 hr, (er.paramsAgree _ c hc).2⟩
  · by_cases lt : lvl < (targetCells s.tys s.trees).length
    · rw [List.getElem?_append_left (Nat.lt_of_lt_of_eq lt ht₁.symm)] at g₁
      have hfree := ok.free₁ _ (er.ok₁.target _ (List.mem_of_getElem? g₁))
      simp [Borrow.NoAlias.pointsBelow] at hfree
    · rw [List.getElem?_append_right (by omega), ht₁] at g₁
      rw [List.getElem?_append_right (by omega), ht₂] at g₂
      exact er.sliceLen _ a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

/-- Fixed-length flags of a function's target cells, oldest first. -/
private def targetLens (tys : List Ty) : List Bool :=
  (tys.filter Ty.isByRef).map Ty.targetHasFixedLen

/-- Fixed-length flags of a function's parameter cells, oldest first. -/
private def paramLens (tys : List Ty) : List Bool :=
  tys.map Ty.hasFixedLen

/-- `LabelCheck.entryLens` is the reverse of target flags followed by parameter flags. -/
private theorem entryLens_eq (tys : List Ty) :
    LabelCheck.entryLens tys = (targetLens tys ++ paramLens tys).reverse := by
  simp [LabelCheck.entryLens, targetLens, paramLens]

/-- Two aggregates fitting the same static array type have equal length. -/
private theorem arr_len_eq_of_fits {elem : Ty} {n : Nat} {width : Width} {es₁ es₂ : List Val}
    (f₁ : TypeSound.Fits (.arr elem n) (.agg es₁) width)
    (f₂ : TypeSound.Fits (.arr elem n) (.agg es₂) width) : es₁.length = es₂.length := by
  obtain ⟨_, a₁⟩ := TypeSound.fits_arr.mp f₁
  obtain ⟨_, a₂⟩ := TypeSound.fits_arr.mp f₂
  cases a₁.valEq
  cases a₂.valEq
  exact a₁.lengthEq.trans a₂.lengthEq.symm

/-- Each target cell allocated by `Core.entryCells` fits the corresponding by-reference parameter
type. -/
private theorem entry_targets_fit {width : Width} :
    ∀ {tys : List Ty} {vals : List Val} {next : Nat} {e : EntryCells},
      Each (PassedFits · · width) tys vals →
        Core.entryCells tys vals next = some e →
        ∀ {j : Nat} {ty : Ty} {v : Val},
          (tys.filter Ty.isByRef)[j]? = some ty → e.targets[j]? = some v → PassedFits ty v width
  | [], [], _, _, _, h, _, _, _, hty, _ => by simp at hty
  | ty0 :: tys, v0 :: vals, next, e, fit, h, j, ty, v, hty, hv => by
    cases entryCells_cons h with
    | byRef rest br _ tl he =>
      rw [he] at hv
      simp only [List.filter_cons, br, ↓reduceIte] at hty
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hty hv
        subst hty hv
        exact fit.1
      | succ j => exact entry_targets_fit fit.2 tl hty hv
    | byVal rest nb tl he =>
      rw [he] at hv
      simp only [List.filter_cons, nb, Bool.false_eq_true, ↓reduceIte] at hty
      exact entry_targets_fit fit.2 tl hty hv
  | [], _ :: _, _, _, _, h, _, _, _, _, _ | _ :: _, [], _, _, _, h, _, _, _, _, _ => by cases h

/-- Looking up an element in an `Each P` list gives `P` on the corresponding pair. -/
private theorem each_getElem? {P : Ty → Val → Prop} :
    ∀ {xs : List Ty} {ys : List Val},
      Each P xs ys → ∀ {k : Nat} {a : Ty} {b : Val}, xs[k]? = some a → ys[k]? = some b → P a b
  | [], [], _, _, _, _, hx, _ => by cases hx
  | _ :: _, _ :: _, ⟨h1, _⟩, 0, _, _, hx, hy => by
    cases hx
    cases hy
    exact h1
  | _ :: _, _ :: _, ⟨_, hr⟩, k + 1, _, _, hx, hy => each_getElem? hr hx hy

/-- Looking up in `paramCells` recovers the corresponding parameter type and cell structure. -/
private theorem paramCells_getElem? {tys : List Ty} {trees : List LabelTree} {k : Nat} {c : Cell}
    (hc : (paramCells tys trees)[k]? = some c) : ∃ ty, tys[k]? = some ty ∧ ty.isByRef = c.ref := by
  obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hc
  simp only [paramCells, List.length_map, List.length_zip, Nat.lt_min] at hlt
  simp only [paramCells, List.getElem_map, List.getElem_zip] at hval
  exact ⟨tys[k], List.getElem?_eq_getElem hlt.1, congrArg Cell.ref hval⟩

/-- `targetLens` and `targetCells` have the same length when `trees.length = tys.length`. -/
private theorem targetLens_length {tys : List Ty} {trees : List LabelTree}
    (len : trees.length = tys.length) :
    (targetLens tys).length = (targetCells tys trees).length := by
  induction tys generalizing trees with
  | nil => simp [targetLens, targetCells]
  | cons ty tys ih =>
    cases trees with
    | nil => simp at len
    | cons t ts =>
      by_cases hbr : ty.isByRef <;>
        simpa [targetLens, targetCells, hbr] using ih (by simpa using len)

/-- Indexing into `ys.reverse ++ xs.reverse` splits according to whether the flipped level falls in
`xs` or `ys`. -/
private theorem getElem?_reverse_append {α : Type} (xs ys : List α) {idx : Nat}
    (lt : idx < xs.length + ys.length) :
    (ys.reverse ++ xs.reverse)[idx]? =
      if xs.length + ys.length - 1 - idx < xs.length then xs[xs.length + ys.length - 1 - idx]?
      else ys[xs.length + ys.length - 1 - idx - xs.length]? := by
  rw [← List.reverse_append, List.getElem?_reverse (by simpa using lt)]
  simp only [List.length_append]
  split
  · exact List.getElem?_append_left ‹_›
  · exact List.getElem?_append_right (by omega)

/-- Classification of a tracked entry cell at index `idx` as either a target cell or a parameter
cell. This is proof-only evidence. -/
private inductive EntryCellLoc (s : StartRelSite) (idx : Nat) (c : Cell) : Prop where
  /-- cell `idx` is a target cell at level `j` -/
  |
  target (j : Nat) (noRef : c.ref = false) (fixedLen : (targetLens s.tys)[j]? = some true)
    (val₁Eq : (s.entry₁.params.reverse ++ s.entry₁.targets.reverse)[idx]? = s.entry₁.targets[j]?)
    (val₂Eq : (s.entry₂.params.reverse ++ s.entry₂.targets.reverse)[idx]? = s.entry₂.targets[j]?)
  /-- cell `idx` is parameter cell `k` -/
  |
  param (k : Nat) (fixedLen : (paramLens s.tys)[k]? = some true)
    (cellEq : (paramCells s.tys s.trees)[k]? = some c)
    (val₁Eq : (s.entry₁.params.reverse ++ s.entry₁.targets.reverse)[idx]? = s.entry₁.params[k]?)
    (val₂Eq : (s.entry₂.params.reverse ++ s.entry₂.targets.reverse)[idx]? = s.entry₂.params[k]?)

/-- A tracked entry cell at index `idx` is either a target cell or a parameter cell. -/
private theorem entryLens_split {s : StartRelSite} {idx : Nat} {c : Cell}
    (len : s.trees.length = s.tys.length) (ok₁ : EntryOk 0 s.tys s.trees s.args₁ s.entry₁)
    (ok₂ : EntryOk 0 s.tys s.trees s.args₂ s.entry₂) :
    (LabelCheck.entryCells s.tys s.trees)[idx]? = some c →
      (LabelCheck.entryLens s.tys)[idx]? = some true → EntryCellLoc s idx c := by
  intro hc hl
  have len_t := targetLens_length len
  have len_p : (paramLens s.tys).length = (paramCells s.tys s.trees).length := by
    simp [paramLens, paramCells, len]
  rw [entryCells_eq, List.reverse_append] at hc
  rw [entryLens_eq, List.reverse_append] at hl
  have lt : idx < (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length := by
    have hlt := (List.getElem?_eq_some_iff.mp hc).1
    simp only [List.length_append, List.length_reverse] at hlt
    omega
  rw [getElem?_reverse_append _ _ lt] at hc
  rw [getElem?_reverse_append _ _ (by omega)] at hl
  have rev₁ :=
    getElem?_reverse_append s.entry₁.targets s.entry₁.params (idx := idx)
      (by simp [ok₁.targets, ok₁.params, lt])
  have rev₂ :=
    getElem?_reverse_append s.entry₂.targets s.entry₂.params (idx := idx)
      (by simp [ok₂.targets, ok₂.params, lt])
  simp only [len_t, len_p, ok₁.targets, ok₁.params, ok₂.targets, ok₂.params] at hl rev₁ rev₂
  by_cases hlt :
    (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 - idx <
      (targetCells s.tys s.trees).length
  · simp only [hlt, ite_true] at hc hl rev₁ rev₂
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
    exact .target _ rfl hl rev₁ rev₂
  · simp only [hlt, ite_false] at hc hl rev₁ rev₂
    exact .param _ hl hc rev₁ rev₂

/-- Premises for a tracked non-reference entry cell holding aggregates on both runs. This is
proof-only evidence. -/
private structure EntryArrCellOk (s : StartRelSite) (idx : Nat) (c : Cell) (es₁ es₂ : List Val) :
    Prop where
  /-- classification of cell `idx` as target or parameter -/
  loc : EntryCellLoc s idx c
  /-- cell `idx` is not a reference -/
  noRef : c.ref = false
  /-- cell `idx` holds `.agg es₁` in the first entry store -/
  get₁ : (s.entry₁.params.reverse ++ s.entry₁.targets.reverse)[idx]? = some (.agg es₁)
  /-- cell `idx` holds `.agg es₂` in the second entry store -/
  get₂ : (s.entry₂.params.reverse ++ s.entry₂.targets.reverse)[idx]? = some (.agg es₂)

/-- Tracked non-reference entry cells hold aggregates of matching lengths across both runs. -/
private theorem start_rel_lens_arr {s : StartRelSite} {width : Width}
    (fits :
      TypeSound.Each (TypeSound.PassedFits · · width) s.tys s.args₁ ∧
        TypeSound.Each (TypeSound.PassedFits · · width) s.tys s.args₂)
    (ok : StartRelOk s) :
    ∀ {idx : Nat} {c : Cell} {es₁ es₂ : List Val},
      EntryArrCellOk s idx c es₁ es₂ → es₁.length = es₂.length := by
  intro idx c es₁ es₂ cell
  have sp₁ := entryCells_spec ok.entry₁Eq
  have sp₂ := entryCells_spec ok.entry₂Eq
  cases cell.loc with
  | target j _ hfl v₁
    v₂ =>
    simp only [targetLens, List.getElem?_map, Option.map_eq_some_iff] at hfl
    obtain ⟨ty, hty, hfx⟩ := hfl
    match ty with
    | .ref _ (.arr _ _) =>
      exact
        arr_len_eq_of_fits (entry_targets_fit fits.1 ok.entry₁Eq hty (v₁.symm.trans cell.get₁))
          (entry_targets_fit fits.2 ok.entry₂Eq hty (v₂.symm.trans cell.get₂))
    | .ref _ .unit | .ref _ (.scalar _) | .ref _ (.struct ..) | .ref _ (.enum ..) |
      .ref _ (.ref ..) | .ref _ (.slice ..) | .ref _ (.slots ..) | .unit | .scalar _ | .arr .. |
      .struct .. | .enum .. | .slice .. | .slots .. => simp [Ty.targetHasFixedLen] at hfx
  | param k hfl hpc v₁ v₂ =>
    obtain ⟨ty, hty, hbr⟩ := paramCells_getElem? hpc
    have hnb : ty.isByRef = false := hbr.trans cell.noRef
    have hfx : ty.hasFixedLen = true := by simpa [paramLens, hty] using hfl
    have klt := (List.getElem?_eq_some_iff.mp hty).1
    have h1 := List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq klt sp₁.valsLen.symm)
    have h2 := List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq klt sp₂.valsLen.symm)
    have f₁ := each_getElem? fits.1 hty h1
    have f₂ := each_getElem? fits.2 hty h2
    rw [← sp₁.atVal hty hnb h1 (v₁.symm.trans cell.get₁)] at f₁
    rw [← sp₂.atVal hty hnb h2 (v₂.symm.trans cell.get₂)] at f₂
    cases ty with
    | arr _ _ => exact arr_len_eq_of_fits f₁ f₂
    | _ => simp [Ty.hasFixedLen, Ty.isByRef] at hfx hnb

/-- Tracked reference entry cells point to whole tracked target cells. -/
private theorem start_rel_lens_refTarget {s : StartRelSite} (ok : StartRelOk s)
    (er : EntryRelOk 0 s.tys s.trees ⟨s.args₁, s.args₂⟩ ⟨s.entry₁, s.entry₂⟩) :
    ∀ {idx : Nat} {c : Cell} {p : Path},
      EntryCellLoc s idx c →
        c.ref = true →
        ((s.entry₁.params.reverse ++ s.entry₁.targets.reverse)[idx]? = some (.ref p) ∨
          (s.entry₂.params.reverse ++ s.entry₂.targets.reverse)[idx]? = some (.ref p)) →
        p.root < (LabelCheck.entryCells s.tys s.trees).length ∧
          p.sel = [] ∧
          (LabelCheck.entryLens s.tys)[(LabelCheck.entryCells s.tys s.trees).length - 1 - p.root]? =
            some true := by
  intro idx c p loc hr gor
  cases loc with
  | target _ nr _ _ _ => simp [hr] at nr
  | param k hfl hpc v₁ v₂ =>
    obtain ⟨ty, hty, hbr⟩ := paramCells_getElem? hpc
    have hfx : ty.hasFixedLen = true := by simpa [paramLens, hty] using hfl
    rw [v₁, v₂] at gor
    have htfx : ty.targetHasFixedLen = true := by
      cases ty with
      | ref _ tgt => cases tgt <;> simp [Ty.hasFixedLen, Ty.targetHasFixedLen] at hfx ⊢
      | slice _ _ =>
        exfalso
        have noSlice {args e} (he : Core.entryCells s.tys args 0 = some e)
          (hg : e.params[k]? = some (.ref p)) : False := by
          have sp := entryCells_spec he
          obtain ⟨_, hs⟩ :=
            sp.atSlice hty
              (List.getElem?_eq_getElem
                (Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hty).1 sp.valsLen.symm))
              hg
          obtain ⟨_, _, hEq⟩ := hs.shape
          cases hEq
        exact gor.elim (noSlice ok.entry₁Eq) (noSlice ok.entry₂Eq)
      | _ => simp [Ty.hasFixedLen, Ty.isByRef, hr] at hfx hbr
    obtain ⟨j, rt⟩ : ∃ j, ParamRefTarget 0 s.tys s.trees k c (.ref p) j :=
      gor.elim (fun g => (er.ok₁.param k c _ hpc g).2 hr) fun g => (er.ok₂.param k c _ hpc g).2 hr
    have hpt := rt.points
    have hflt := rt.paramTy
    simp only [Val.target, Option.some.injEq] at hpt
    subst hpt
    have hj : (targetLens s.tys)[j]? = some true := by simp [targetLens, hflt, hty, htfx]
    have len_t := targetLens_length ok.len
    have len_p : (paramLens s.tys).length = (paramCells s.tys s.trees).length := by
      simp [paramLens, paramCells, ok.len]
    have jlt : j < (targetCells s.tys s.trees).length :=
      Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hj).1 len_t
    have hlen :
      (LabelCheck.entryCells s.tys s.trees).length =
        (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length := by
      simp [entryCells_eq, Nat.add_comm]
    refine
      ⟨by
        dsimp only
        omega, rfl, ?_⟩
    dsimp only
    rw [hlen, entryLens_eq, List.reverse_append, getElem?_reverse_append _ _ (by omega)]
    simp only [len_t, len_p, Nat.zero_add,
      show
          (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 -
              ((targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 - j) =
            j
          by omega,
      jlt, ↓reduceIte, hj]

/-- Two runs' stores at entry are related with fixed-length tracking. -/
private theorem start_rel_lens {s : StartRelSite} {width : Width} (ok : StartRelOk s)
    (fit₁ : TypeSound.Each (TypeSound.PassedFits · · width) s.tys s.args₁)
    (fit₂ : TypeSound.Each (TypeSound.PassedFits · · width) s.tys s.args₂) :
    RelLens ⟨s.labels, LabelCheck.entryCells s.tys s.trees, LabelCheck.entryLens s.tys⟩
      ⟨s.entry₁.params.reverse ++ s.entry₁.targets.reverse, s.world₁, 0⟩
      ⟨s.entry₂.params.reverse ++ s.entry₂.targets.reverse, s.world₂, 0⟩ := by
  have er :=
    entry_rel (vsp := ⟨s.args₁, s.args₂⟩) (ep := ⟨s.entry₁, s.entry₂⟩)
      ⟨ok.len, ok.agree, ok.shape, ok.free₁, ok.free₂, ok.entry₁Eq, ok.entry₂Eq⟩
  refine
    ⟨start_rel ok,
      ⟨fun idx c es₁ es₂ hc hl nr g₁ g₂ =>
        start_rel_lens_arr ⟨fit₁, fit₂⟩ ok ⟨entryLens_split ok.len er.ok₁ er.ok₂ hc hl, nr, g₁, g₂⟩,
        fun idx c p₁ p₂ hc hl hr g₁ g₂ => ?_, fun idx c p hc hl hr gor =>
        start_rel_lens_refTarget ok er (entryLens_split ok.len er.ok₁ er.ok₂ hc hl) hr gor⟩⟩
  cases entryLens_split ok.len er.ok₁ er.ok₂ hc hl with
  | target _ nr _ _ _ => simp [hr] at nr
  | param k _ hpc v₁
    v₂ =>
    have h :=
      (v₁.symm.trans g₁).symm.trans (((er.paramsAgree k c hpc).1 hr).trans (v₂.symm.trans g₂))
    cases h
    rfl

/-! ## Final values -/

/-- Mapping over `exclusiveLabels` commutes with mapping over the label list. -/
private theorem exclusiveLabels_map {α β : Type} (f : α → β) :
    ∀ (tys : List Ty) (ls : List α), (exclusiveLabels tys ls).map f = exclusiveLabels tys (ls.map f)
  | ty :: tys, l :: ls => by
    by_cases h : ty.isExclusive <;> simp [exclusiveLabels, h, exclusiveLabels_map f tys ls]
  | [], _ | _ :: _, [] => rfl

/-- Two stores that agree on the target cells give agreeing final values. -/
private theorem finalValues_agree {st₁ st₂ : State} :
    ∀ {tys : List Ty} {trees : List LabelTree} {next : Nat} {f₁ f₂ : List Val},
      trees.length = tys.length →
        (∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
          (targetCells tys trees)[j]? = some c →
            st₁.cellAt (next + j) = some v₁ →
            st₂.cellAt (next + j) = some v₂ → ValAgree c.label v₁ v₂) →
        finalValues st₁ tys next = some f₁ →
        finalValues st₂ tys next = some f₂ → PublicAgree (exclusiveLabels tys trees) f₁ f₂
  | [], _, _, _, _, _, _, h₁, h₂ => by
    simp only [finalValues, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, by simp [exclusiveLabels]⟩
  | ty :: tys, t :: ts, next, _, _, len, same, h₁, h₂ => by
    have len' : ts.length = tys.length := by simpa using len
    dsimp only [finalValues] at h₁ h₂
    cases br : ty.isByRef
    · have ex : ty.isExclusive = false := by cases ty <;> simp_all [Ty.isByRef, Ty.isExclusive]
      simp only [br, ex, Bool.false_eq_true, ite_false, exclusiveLabels] at h₁ h₂ ⊢
      exact
        finalValues_agree len'
          (fun j c v₁ v₂ hc => same j c v₁ v₂ (by simpa [targetCells_byVal br] using hc)) h₁ h₂
    · have shift :
        ∀ j c v₁ v₂,
          (targetCells tys ts)[j]? = some c →
            st₁.cellAt (next + 1 + j) = some v₁ →
            st₂.cellAt (next + 1 + j) = some v₂ → ValAgree c.label v₁ v₂ :=
        fun j c v₁ v₂ hc h₁' h₂' =>
        same (j + 1) c v₁ v₂ (by simpa [targetCells_byRef br] using hc)
          (by rwa [show next + (j + 1) = next + 1 + j by omega])
          (by rwa [show next + (j + 1) = next + 1 + j by omega])
      simp only [br, ite_true] at h₁ h₂
      cases ex : ty.isExclusive <;>
        simp only [ex, Bool.false_eq_true, ite_false, ite_true, exclusiveLabels] at h₁ h₂ ⊢
      · exact finalValues_agree len' shift h₁ h₂
      · rcases hc₁ : st₁.cellAt next with _ | v₁ <;> rcases hc₂ : st₂.cellAt next with _ | v₂ <;>
          rcases hr₁ : finalValues st₁ tys (next + 1) with _ | fs₁ <;>
          rcases hr₂ : finalValues st₂ tys (next + 1) with _ | fs₂ <;>
          simp only [hc₁, hc₂, hr₁, hr₂, Option.some.injEq, reduceCtorEq] at h₁ h₂
        subst h₁ h₂
        exact
          PublicAgree.cons (vp := ⟨v₁, v₂⟩) (vsp := ⟨fs₁, fs₂⟩)
            (same 0 ⟨t, false⟩ v₁ v₂ (by simp [targetCells_byRef br]) (by simpa using hc₁)
              (by simpa using hc₂))
            (finalValues_agree len' shift hr₁ hr₂)
  | _ :: _, [], _, _, _, len, _, _, _ => by simp at len

/-- Two related stores at entry agree on each target cell. -/
private theorem Rel.cellAt_same {labels : Callee → Option FnLabels} {tys : List Ty}
    {trees : List LabelTree} {sp : Pair State}
    (rel : Rel ⟨labels, LabelCheck.entryCells tys trees⟩ sp.left sp.right) :
    ∀ {j : Nat} {c : Cell},
      (targetCells tys trees)[j]? = some c →
        ∀ v₁ v₂,
          sp.left.cellAt j = some v₁ → sp.right.cellAt j = some v₂ → ValAgree c.label v₁ v₂ := by
  intro j c hc v₁ v₂ hv₁ hv₂
  have jlt := (List.getElem?_eq_some_iff.mp hc).1
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  rw [entryCells_eq, List.length_reverse, List.length_append] at l₁ l₂
  have jlt' : j < (targetCells tys trees).length + (paramCells tys trees).length := by omega
  simp only [State.cellAt, l₁, l₂, jlt', ↓reduceIte] at hv₁ hv₂
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
  refine (rel.same _ _ ?_).2 rfl v₁ v₂ hv₁ hv₂
  rw [entryCells_eq, List.reverse_append, getElem?_reverse_append _ _ (by omega)]
  simpa only [show
        (targetCells tys trees).length + (paramCells tys trees).length - 1 -
            ((targetCells tys trees).length + (paramCells tys trees).length - 1 - j) =
          j
        by omega,
    jlt, ↓reduceIte] using hc

/-! ## Externs -/

/-- Agreement of two marshalled extern parameters at one parameter position. This is proof-only
evidence. -/
private structure ExclParamAgree (ty : Ty) (secret : Bool) (p q : ExternParam) : Prop where
  /-- the first parameter's exclusivity matches `ty.isExclusive` -/
  excl₁ : p.exclusive = ty.isExclusive
  /-- the second parameter's exclusivity matches `ty.isExclusive` -/
  excl₂ : q.exclusive = ty.isExclusive
  /-- an exclusive parameter passes a memory layout -/
  exclSome : ty.isExclusive = true → p.passes.isSome = true
  /-- both parameters pass the same memory type -/
  passesEq : p.passes = q.passes
  /-- both parameters pass byte buffers of the same length -/
  bytesLenEq : p.bytes.length = q.bytes.length
  /-- public parameters cross identically -/
  publicEq : secret = false → p = q

/-- Agreement of two marshalled extern parameter lists. This is a `Prop`. -/
private def ExclAgree : List Ty → List Bool → List ExternParam → List ExternParam → Prop
  | [], [], [], [] => True
  | ty :: tys, s :: ss, p :: ps, q :: qs => ExclParamAgree ty s p q ∧ ExclAgree tys ss ps qs
  | _, _, _, _ => False

/-- The same answer's bytes, laid over exclusive parameters that agree, leave the same bytes after
them and give the same final value of each public parameter. -/
private theorem externFinals_agree {width : Width} :
    ∀ {tys : List Ty} {secret : List Bool} {ps qs : List ExternParam} {out : List UInt8}
      {r₁ r₂ : ExternFinals},
      ExclAgree tys secret ps qs →
        externFinals width ps out = some r₁ →
        externFinals width qs out = some r₂ →
        r₁.rest = r₂.rest ∧ PublicAgree ((exclusiveLabels tys secret).map .leaf) r₁.finals r₂.finals
  | [], [], [], [], _, _, _, _, h₁, h₂ => by
    simp only [externFinals, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, rfl, by simp [exclusiveLabels]⟩
  | ty :: _, s :: _, p :: _, q :: _, _, _, _, ⟨head, rest⟩, h₁, h₂ => by
    have passes := head.passesEq
    cases ex : ty.isExclusive
    · simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
      simp only [externFinals, head.excl₁, head.excl₂, ex] at h₁ h₂
      cases hp : p.passes <;>
        · rw [hp] at h₁ passes
          rw [← passes] at h₂
          exact externFinals_agree rest h₁ h₂
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (head.exclSome ex)
      simp only [externFinals, head.excl₁, head.excl₂, ex, ht, passes.symm.trans ht] at h₁ h₂
      split at h₁ <;> try cases h₁
      rename_i _ _ hf₁ hl₁
      split at h₂ <;> try cases h₂
      rename_i _ _ hf₂ hl₂
      rw [head.bytesLenEq] at hl₁
      obtain ⟨r, agree⟩ := externFinals_agree rest hl₁ hl₂
      simp only [exclusiveLabels, ex, ite_true, List.map_cons]
      refine ⟨r, PublicAgree.cons (vp := ⟨_, _⟩) (vsp := ⟨_, _⟩) ?_ agree⟩
      cases s
      · intro _
        rw [congrArg ExternParam.bytes (head.publicEq rfl), hf₂, Option.some.injEq] at hf₁
        exact hf₁.symm
      · exact ValAgree.of_allSecret rfl
  | [], [], [], _ :: _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, _, h, _, _ | [], _ :: _, _, _,
    _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, _, h, _,
    _ | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _ => by cases h

/-- `externFinals` produces one final value for each exclusive `ExternParam`. -/
private theorem externFinals_length {width : Width} :
    ∀ {ps : List ExternParam} {out : List UInt8} {r : ExternFinals},
      (∀ p ∈ ps, p.exclusive = true → p.passes.isSome = true) →
        externFinals width ps out = some r → r.finals.length = (ps.map (·.exclusive)).count true
  | [], _, _, _, h => by
    simp only [externFinals, Option.some.injEq] at h
    subst h
    rfl
  | p :: _, _, _, passes, h => by
    have rest := fun q hq => passes q (.tail _ hq)
    cases hpe : p.exclusive
    · simp only [externFinals, hpe] at h
      cases hp : p.passes <;>
        · rw [hp] at h
          simpa [hpe] using externFinals_length rest h
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (passes p (.head _) hpe)
      simp only [externFinals, hpe, ht] at h
      split at h <;> try cases h
      simp [hpe, externFinals_length rest ‹_›]

/-- `externParam` sets `exclusive` from `ty.isExclusive` and populates `passes` for exclusive
parameters. -/
private theorem externParam_shape {width : Width} {ty : Ty} {v : Val} {p : ExternParam}
    (h : externParam width ty v = some p) :
    p.exclusive = ty.isExclusive ∧ (p.exclusive = true → p.passes.isSome = true) := by
  unfold externParam at h
  split at h
  · split at h <;> cases h
    simp [Ty.isExclusive]
  case' h_2 | h_3 =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Ty.isExclusive]
  · split at h <;> try cases h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Ty.isExclusive]
  · split at h <;> try cases h
    split at h <;> cases h
    cases ty <;> simp_all [Ty.isExclusive]

/-- `externParams` preserves list length and per-parameter exclusivity and `passes` presence. -/
private theorem externParams_shape {width : Width} :
    ∀ {tys : List Ty} {vs : List Val} {ps : List ExternParam},
      externParams width tys vs = some ps →
        vs.length = tys.length ∧
          ps.map (·.exclusive) = tys.map (·.isExclusive) ∧
          ∀ p ∈ ps, p.exclusive = true → p.passes.isSome = true
  | [], [], _, h => by
    simp only [externParams, Option.some.injEq] at h
    subst h
    simp
  | _ :: _, _ :: _, _, h => by
    dsimp only [externParams] at h
    split at h <;> try cases h
    obtain ⟨ex, passes⟩ := externParam_shape ‹_›
    obtain ⟨len, exs, rest⟩ := externParams_shape ‹_›
    refine ⟨by simp [len], by simp [ex, exs], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact passes
    · exact rest q hq
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-- Two values of the same shape cross an extern call passing memory of the same type and size. -/
private theorem externParam_agree {width : Width} {ty : Ty} {vp : Pair Val} {pp : Pair ExternParam}
    (shape :
      Inline.isSlice ty = true →
        ∀ e₁ e₂, vp.left = .agg e₁ → vp.right = .agg e₂ → e₁.length = e₂.length) :
    externParam width ty vp.left = some pp.left →
      externParam width ty vp.right = some pp.right →
      pp.left.passes = pp.right.passes ∧ pp.left.bytes.length = pp.right.bytes.length := by
  intro h₁ h₂
  rcases vp with ⟨v₁, v₂⟩
  rcases pp with ⟨p₁, p₂⟩
  dsimp only [externParam] at h₁ h₂
  cases ty with
  | scalar _ =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact ⟨rfl, rfl⟩
  | ref _ target =>
    obtain ⟨_, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨_, hb₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact
      ⟨rfl,
        (Ty.encode_roundTrip width target v₁ _ hb₁).1.trans
          (Ty.encode_roundTrip width target v₂ _ hb₂).1.symm⟩
  | slice _ elem =>
    cases v₁ <;> cases v₂ <;> try cases h₁
    all_goals try cases h₂
    obtain ⟨_, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨_, hb₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    have same := shape rfl _ _ rfl rfl
    exact
      ⟨by simp [same], by
        rw [(Ty.encode_roundTrip width (.arr elem _) _ _ hb₁).1,
          (Ty.encode_roundTrip width (.arr elem _) _ _ hb₂).1, same]⟩
  | _ =>
    dsimp only at h₁ h₂
    repeat' split at h₁ <;> try simp only [reduceCtorEq] at h₁
    all_goals repeat' split at h₂ <;> try simp only [reduceCtorEq] at h₂
    all_goals
      rw [← Option.some.inj h₁, ← Option.some.inj h₂]
      exact ⟨rfl, rfl⟩

/-- Premises for `externParams_agree`. This is proof-only evidence. -/
private structure ExternParamsAgreeOk (width : Width) (tys : List Ty) (secret : List Bool)
    (vsp : Pair (List Val)) (psp : Pair (List ExternParam)) : Prop where
  /-- secrecy list length matches `tys.length` -/
  len : secret.length = tys.length
  /-- arguments agree at `secret.map .leaf` -/
  agree : PublicAgree (secret.map .leaf) vsp.left vsp.right
  /-- slice arguments have equal lengths -/
  shape : ShapeAgree (tys.map Inline.isSlice) vsp.left vsp.right
  /-- `externParams` encodes `vsp.left` to `psp.left` -/
  params₁ : externParams width tys vsp.left = some psp.left
  /-- `externParams` encodes `vsp.right` to `psp.right` -/
  params₂ : externParams width tys vsp.right = some psp.right

/-- Two runs that agree on public arguments and slice lengths cross an extern call with matching
exclusive shapes and identical public parameters. -/
private theorem externParams_agree {width : Width} :
    ∀ {tys : List Ty} {secret : List Bool} {vsp : Pair (List Val)} {psp : Pair (List ExternParam)},
      ExternParamsAgreeOk width tys secret vsp psp → ExclAgree tys secret psp.left psp.right
  | [], [], ⟨[], []⟩, ⟨_, _⟩, p => by
    have h₁ := p.params₁
    have h₂ := p.params₂
    simp only [externParams, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    trivial
  | ty :: _, s :: _, ⟨v₁ :: _, v₂ :: _⟩, ⟨_, _⟩, p => by
    have h₁ := p.params₁
    have h₂ := p.params₂
    simp only [externParams] at h₁ h₂
    split at h₁ <;> try cases h₁
    rename_i p₁ _ hh₁ hl₁
    split at h₂ <;> try cases h₂
    rename_i p₂ _ hh₂ hl₂
    obtain ⟨ex₁, some₁⟩ := externParam_shape hh₁
    obtain ⟨passes, bytes⟩ :=
      externParam_agree (vp := ⟨v₁, v₂⟩) (pp := ⟨p₁, p₂⟩)
        (fun sl _ _ g₁ g₂ => p.shape 0 _ _ (by simp [sl]) (by simpa using g₁) (by simpa using g₂))
        hh₁ hh₂
    refine
      ⟨⟨ex₁, (externParam_shape hh₂).1, fun e => some₁ (ex₁.trans e), passes, bytes, fun pub => ?_⟩,
        externParams_agree (vsp := ⟨_, _⟩) (psp := ⟨_, _⟩)
          ⟨by simpa using p.len, PublicAgree.tail p.agree,
            ShapeAgree.tail (vp := ⟨v₁, v₂⟩) (vsp := ⟨_, _⟩) p.shape, hl₁, hl₂⟩⟩
    have hhead : ValAgree (.leaf s) v₁ v₂ := PublicAgree.head p.agree
    simp only [pub, ValAgree] at hhead
    rw [hhead trivial, hh₂, Option.some.injEq] at hh₁
    exact hh₁.symm
  | [], _, ⟨_ :: _, _⟩, _, p | _ :: _, _, ⟨[], _⟩, _, p => by
    have h₁ := p.params₁
    simp [externParams] at h₁
  | [], _, ⟨[], _ :: _⟩, _, p | _ :: _, _, ⟨_ :: _, []⟩, _, p => by
    have h₂ := p.params₂
    simp [externParams] at h₂
  | _ :: _, [], ⟨_ :: _, _ :: _⟩, _, p | [], _ :: _, ⟨[], []⟩, _, p => by
    have hlen := p.len
    simp at hlen

/-- Lists that agree where the labels are public, with only public labels, are equal. -/
private theorem eq_of_public {secret : List Bool} {vs₁ vs₂ : List Val}
    (agree : PublicAgree (secret.map .leaf) vs₁ vs₂) (len : vs₁.length = secret.length)
    (pub : secret.any id = false) : vs₁ = vs₂ :=
  List.ext_getElem? fun k => by
    by_cases lt : k < secret.length
    · have lt₁ : k < vs₁.length := by omega
      have lt₂ : k < vs₂.length := by
        have hlen := agree.1
        omega
      have hk : (secret.map LabelTree.leaf)[k]? = some (.leaf false) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem lt]
        simp [show secret[k] = false by
              simpa using List.any_eq_false.mp pub _ (List.getElem_mem lt)]
      have vag :=
        agree.2 k (.leaf false) hk _ _ (List.getElem?_eq_getElem lt₁) (List.getElem?_eq_getElem lt₂)
      rw [List.getElem?_eq_getElem lt₁, List.getElem?_eq_getElem lt₂, vag rfl]
    · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none
          (by
            have hlen := agree.1
            omega)]

/-- Every member of `exclusiveLabels tys ls` is a member of `ls`. -/
private theorem mem_exclusiveLabels {α : Type} {x : α} :
    ∀ {tys : List Ty} {ls : List α}, x ∈ exclusiveLabels tys ls → x ∈ ls
  | ty :: _, _ :: _, h => by
    by_cases e : ty.isExclusive <;>
      simp only [exclusiveLabels, e, ite_true, ite_false, Bool.false_eq_true] at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (mem_exclusiveLabels h)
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

/-- Evidence linking intermediate marshalling results to a succeeding `Ctx.callExtern`. This is
proof-only evidence. -/
private structure CallExternOk (s : TypeSound.ExternCallSite) (params : List ExternParam)
    (written : ExternFinals) : Prop where
  /-- `externParams` produces `params` -/
  paramsEq : externParams s.ctx.width s.sig.params s.passed = some params
  /-- `externFinals` produces `written` -/
  finalsEq :
    externFinals s.ctx.width params (s.ctx.oracle s.world (externCall s.name params)).bytesOut =
      some written
  /-- `externResult` decodes `s.res.result` -/
  resultEq :
    externResult s.ctx.width s.sig.result (s.ctx.oracle s.world (externCall s.name params))
        written.rest =
      some s.res.result
  /-- `s.res.finals` equals `written.finals` -/
  outFinalsEq : s.res.finals = written.finals
  /-- `s.res.world` appends the recorded extern event -/
  worldEq :
    s.res.world =
      s.world ++ [⟨externCall s.name params, s.ctx.oracle s.world (externCall s.name params)⟩]

/-- A succeeding `Ctx.callExtern` decomposes into `CallExternOk`. -/
private theorem callExtern_some {s : TypeSound.ExternCallSite}
    (h : s.ctx.callExtern s.name s.sig s.passed s.world = some s.res) :
    ∃ params written, CallExternOk s params written := by
  unfold Ctx.callExtern at h
  cases hn : s.name <;> simp only [hn, Bool.true_or, Bool.false_or, ite_true, World.callExtern] at h
  case' syscall => split at h <;> try cases h
  all_goals
    repeat' split at h <;> try cases h
    have heq := Option.some.inj h
    refine ⟨_, _, ⟨‹_›, ?_, ?_, by rw [← heq], ?_⟩⟩
    · simpa only [hn, externCall] using ‹_›
    · rw [← heq]
      simpa only [hn, externCall] using ‹_›
    · rw [← heq]
      simp [hn, externCall]

/-- A fixed flat extern signature instantiates to flat leaf label trees regardless of `inst`. -/
private theorem extern_fixed_trees {own : FnLabels} {inst : Nat → Bool}
    (fixed :
      (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
          (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
          (own.resTree == .leaf own.result)) =
        true) :
    own.paramTreesList.map (·.at inst) = (own.params.map (·.secret)).map .leaf ∧
      own.resTree.at inst = .leaf own.result.secret := by
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at fixed
  obtain ⟨h1, hrt⟩ := fixed
  obtain ⟨h2, hpt⟩ := h1
  refine ⟨?_, ?_⟩
  · rw [hpt, List.map_map, List.map_map]
    exact
      List.map_congr_left fun l hl => by
        have hfl :=
          h2.1 (.leaf l)
            (by
              rw [hpt]
              exact List.mem_map_of_mem hl)
        simp [SigLabelTree.fixed, List.isEmpty_iff] at hfl
        simp [SigLabelTree.at, SigLabel.at, hfl]
  · have hfr := h2.2
    rw [hrt] at hfr ⊢
    simp [SigLabelTree.fixed, List.isEmpty_iff] at hfr
    simp [SigLabelTree.at, SigLabel.at, hfr]

/-- The instantiated final labels of a fixed flat extern call simplify to flat leaf trees on
exclusive parameters. -/
private theorem extern_final_labels {name : ExternName} {own : FnLabels} {sig : Sig}
    {inst : Nat → Bool}
    (hp : own.paramTreesList.map (·.at inst) = (own.params.map (·.secret)).map .leaf)
    (hr : own.resTree.at inst = .leaf own.result.secret) :
    finalLabels (calleeOf name) own sig.params inst =
      (exclusiveLabels sig.params (own.params.map fun p => p.secret || own.result.secret)).map
        .leaf := by
  have hjoin :
    (own.paramTreesList.map (·.at inst)).map (·.join (own.resTree.at inst)) =
      (own.params.map fun p => p.secret || own.result.secret).map .leaf := by
    rw [hp, hr, List.map_map, List.map_map, List.map_map]
    exact
      List.map_congr_left fun p _ => by
        cases hp_sec : p.secret <;> cases hr_sec : own.result.secret <;>
          simp [hp_sec, LabelTree.join]
  cases name <;> simp only [finalLabels, calleeOf] <;> rw [hjoin, ← exclusiveLabels_map]

/-- Premises for `extern_publicCall_eq`. This is proof-only evidence. -/
private structure ExternPublicCallOk (labels : Callee → Option FnLabels) (name : ExternName)
    (sig : Sig) (width : Width) (own : FnLabels) (ap : Pair (List Val))
    (pp : Pair (List ExternParam)) : Prop where
  /-- `labels` binds `calleeOf name` to `own` -/
  found : labels (calleeOf name) = some own
  /-- arguments agree at `own`'s flat parameter secrecy labels -/
  pub : PublicAgree ((own.params.map (·.secret)).map .leaf) ap.left ap.right
  /-- parameter secrecy list length matches `sig.params.length` -/
  plen : (own.params.map (·.secret)).length = sig.params.length
  /-- `externParams` encodes `ap.left` to `pp.left` -/
  params₁ : externParams width sig.params ap.left = some pp.left
  /-- `externParams` encodes `ap.right` to `pp.right` -/
  params₂ : externParams width sig.params ap.right = some pp.right

/-- Two runs of an extern call with agreeing public arguments record the same public call. -/
private theorem extern_publicCall_eq {labels : Callee → Option FnLabels} {name : ExternName}
    {sig : Sig} {width : Width} {own : FnLabels} :
    ∀ {ap : Pair (List Val)} {pp : Pair (List ExternParam)},
      ExternPublicCallOk labels name sig width own ap pp →
        publicCall labels (externCall name pp.left) =
          publicCall labels (externCall name pp.right) := by
  intro ap pp ok
  simp only [publicCall, externCall, ok.found]
  split
  · rfl
  · rename_i none
    have hpEq :=
      eq_of_public ok.pub (by rw [(externParams_shape ok.params₁).1, ok.plen])
        (by simpa [List.any_map] using none)
    have hp₂ := ok.params₂
    rw [← hpEq, ok.params₁, Option.some.injEq] at hp₂
    rw [hp₂]

/-- Secret-result extern calls produce trivially agreeing finals of matching length. -/
private theorem extern_secret_finals_agree {sig : Sig} {own : FnLabels} {fs₁ fs₂ : List Val}
    (lenEq : fs₁.length = fs₂.length) :
    PublicAgree ((exclusiveLabels sig.params (own.params.map fun p => p.secret || true)).map .leaf)
      fs₁ fs₂ := by
  refine ⟨lenEq, fun k t hk v₁ v₂ _ _ => ?_⟩
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hk)
  have hmem := mem_exclusiveLabels ht'
  simp only [List.mem_map, Bool.or_true] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  exact ValAgree.of_allSecret rfl

/-- An extern call noninterferes for the labels the check gives it. -/
public theorem externs_noninterfere (width : Width) (labels : Callee → Option FnLabels) :
    ExternsNoninterfere width labels := by
  intro name sig own inst hown fixed len slices o₁ o₂ a₁ a₂ w₁ w₂ r₁ r₂ agree trace pub shape _ _ m₁
    m₂
  obtain ⟨hp, hr⟩ := extern_fixed_trees (inst := inst) fixed
  obtain ⟨p₁, wr₁, ok₁⟩ := callExtern_some (s := ⟨⟨width, default, o₁⟩, name, sig, a₁, w₁, r₁⟩) m₁
  obtain ⟨p₂, wr₂, ok₂⟩ := callExtern_some (s := ⟨⟨width, default, o₂⟩, name, sig, a₂, w₂, r₂⟩) m₂
  obtain ⟨_, ex₁, passes₁⟩ := externParams_shape ok₁.paramsEq
  obtain ⟨-, ex₂, passes₂⟩ := externParams_shape ok₂.paramsEq
  simp only [callLabels] at pub shape ⊢
  rw [hp] at pub
  replace shape := ShapeAgree.congr (slicesFit_iff slices) shape
  have plen : (own.params.map (·.secret)).length = sig.params.length := by
    have hlen := congrArg List.length hp
    simp [len] at hlen
    simpa using hlen.symm
  have pcall :=
    extern_publicCall_eq (ap := ⟨a₁, a₂⟩) (pp := ⟨p₁, p₂⟩)
      ⟨hown, pub, plen, ok₁.paramsEq, ok₂.paramsEq⟩
  have answer :
    answerPublic labels name = true → o₁ w₁ (externCall name p₁) = o₂ w₂ (externCall name p₂) :=
    agree w₁ w₂ _ _ trace pcall
  have same (quiet : own.result.secret = false) :
    wr₁.rest = wr₂.rest ∧
      PublicAgree ((exclusiveLabels sig.params (own.params.map (·.secret))).map .leaf) wr₁.finals
        wr₂.finals ∧
      o₁ w₁ (externCall name p₁) = o₂ w₂ (externCall name p₂) := by
    have hsame := answer (by simp [answerPublic, hown, quiet])
    have ag :=
      externFinals_agree
        (externParams_agree (vsp := ⟨a₁, a₂⟩) (psp := ⟨p₁, p₂⟩)
          ⟨plen, pub, shape, ok₁.paramsEq, ok₂.paramsEq⟩)
        (by simpa [hsame] using ok₁.finalsEq) ok₂.finalsEq
    exact ⟨ag.1, ag.2, hsame⟩
  refine ⟨?_, ?_, ?_⟩
  · have hw₁ : r₁.world = w₁ ++ [⟨externCall name p₁, o₁ w₁ (externCall name p₁)⟩] := ok₁.worldEq
    have hw₂ : r₂.world = w₂ ++ [⟨externCall name p₂, o₂ w₂ (externCall name p₂)⟩] := ok₂.worldEq
    have hn : (externCall name p₁).name = name ∧ (externCall name p₂).name = name := ⟨rfl, rfl⟩
    simp only [publicTrace, hw₁, hw₂, List.map_append] at trace ⊢
    by_cases hc : answerPublic labels name = true <;>
      simp [trace, publicEvent, pcall, hn.1, hn.2, hc, answer]
  · rw [hr]
    cases r : own.result.secret
    · obtain ⟨rest, -, hsame⟩ := same r
      have hres₁ :
        externResult width sig.result (o₂ w₂ (externCall name p₂)) wr₂.rest = some r₁.result := by
        simpa [hsame, rest] using ok₁.resultEq
      exact fun _ => Option.some.inj (hres₁.symm.trans ok₂.resultEq)
    · exact ValAgree.of_allSecret rfl
  · rw [ok₁.outFinalsEq, ok₂.outFinalsEq, extern_final_labels hp hr]
    cases r : own.result.secret
    · simpa using (same r).2.1
    · refine extern_secret_finals_agree ?_
      rw [externFinals_length passes₁ ok₁.finalsEq, externFinals_length passes₂ ok₂.finalsEq]
      exact congrArg (List.count true) (ex₁.trans ex₂.symm)

/-! ## Functions -/

/-- Shared type, borrow, and environment premises for `fn_visits_typed`. This is proof-only
evidence. -/
public structure FnTypedPremises (labels : Callee → Option FnLabels) (env : Oracle → Env) (f : Fn) :
    Prop where
  /-- `f` passes the Core type checker -/
  checked : Check.fn .w64 (Lower.callSites f.body) f = .ok ()
  /-- `f` passes the Core borrow checker -/
  borrowed : Borrow.fn .w64 f = .ok ()
  /-- every callee in `f.body` fits its signature -/
  fits : ∀ sym sig, (sym, sig) ∈ Lower.callSites f.body → ∀ o, MeaningFits sig (env o sym)
  /-- every Core function in `env` satisfies `EnvLabelled` -/
  envOk : EnvLabelled labels env

/-- Every visit of a type- and borrow-checked Core function from valid entry cells is well-typed.
Shared by `LabelSoundFn.statement` and `CtSound.ctCheck_sound`. -/
public theorem fn_visits_typed {labels : Callee → Option FnLabels} {env : Oracle → Env} {f : Fn}
    (prem : FnTypedPremises labels env f) (o : Oracle) :
    ∀ {args : List Val} {w : World} {e : EntryCells},
      Each (PassedFits · · .w64) f.sig.params args →
        Core.entryCells f.sig.params args 0 = some e →
        ∀
          x ∈
            Borrow.NoAlias.visits ⟨.w64, env o, o⟩ f.body
              ⟨e.params.reverse ++ e.targets.reverse, w, 0⟩,
          TypeSound.Typed ⟨.w64, env o, o⟩ x := by
  intro args w e fit he
  simpa only [Borrow.NoAlias.fnVisits, he] using
    TypeSound.fn_typed (ctx := ⟨.w64, env o, o⟩)
      ⟨prem.checked, prem.borrowed, fun sym sig m => prem.fits sym sig m o, fun sym _ =>
        prem.envOk.refFree sym o⟩
      (world := w) fit

/-- Premises for `fn_result_agree`. This is proof-only evidence. -/
private structure FnResultOk (ce : CheckEnv) (body : Exp) (out : Out) (sp : Pair Signal)
    (vp : Pair Val) : Prop where
  /-- `body` checks to `out` under `ce` -/
  bodyOk : ce.check body = .ok out
  /-- `out.tree` flows into `ce.scope.result` -/
  flows : LabelTree.le out.tree ce.scope.result = true
  /-- when `out` is quiet, the final signals agree at `out.tree` -/
  agree : out.exit = false → Agree ce.scope out.tree sp.left sp.right
  /-- first signal returns `vp.left` -/
  res₁ : sp.left.result = some vp.left
  /-- second signal returns `vp.right` -/
  res₂ : sp.right.result = some vp.right

/-- Return values of two checked function runs agree at the function's declared result label. -/
private theorem fn_result_agree {ce : CheckEnv} {body : Exp} {out : Out} {sp : Pair Signal}
    {vp : Pair Val} (ok : FnResultOk ce body out sp vp) :
    ValAgree ce.scope.result vp.left vp.right := by
  have res₁ := ok.res₁
  have res₂ := ok.res₂
  cases hsec : ce.scope.result.allSecret
  · have quiet : out.exit = false := by
      cases ex : out.exit
      · rfl
      · exact absurd (exit_result ok.bodyOk ex) (by simp [hsec])
    have ag := ok.agree quiet
    cases hs₁ : sp.left <;> cases hs₂ : sp.right <;>
      simp only [Signal.result, Agree, hs₁, hs₂, Option.some.injEq] at res₁ res₂ ag
    all_goals try contradiction
    · subst res₁ res₂
      exact ValAgree.mono ok.flows ag
    · subst res₁ res₂
      exact ag
  · exact ValAgree.of_allSecret hsec

/-- Evidence unpacked from `fnOk labels f own = .ok ()` at a normalized instantiation `inst'` and
checked body outcome `out`. This is proof-only evidence. -/
private structure FnCheckedAt (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels)
    (inst inst' : Nat → Bool) (out : Out) : Prop where
  /-- `own.at inst = own.at inst'` -/
  atEq : own.at inst = own.at inst'
  /-- `f.body` passes `checkLens` at `inst'` -/
  bodyOk :
    checkLens ⟨labels, own.resTree.at inst'⟩
        (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst')))
        (LabelCheck.entryLens f.sig.params) false f.body =
      .ok out
  /-- parameter label tree count matches `f.sig.params.length` -/
  paramLen : own.paramTreesList.length = f.sig.params.length
  /-- final label trees match exclusive parameter label trees -/
  finalsEq : own.finalTreesList = exclusiveLabels f.sig.params own.paramTreesList
  /-- slice flags match `f.sig.params` -/
  slices : slicesFit own.slices f.sig.params = true
  /-- `out.tree` flows into `own.resTree.at inst'` -/
  flows : LabelTree.le out.tree (own.resTree.at inst') = true

/-- Unpacks `fnOk labels f own = .ok ()` at any instantiation `inst`. -/
private theorem fnOk_at {labels : Callee → Option FnLabels} {f : Fn} {own : FnLabels}
    (ok : fnOk labels f own = .ok ()) (inst : Nat → Bool) :
    ∃ inst' out, FnCheckedAt labels f own inst inst' out := by
  dsimp only [fnOk] at ok
  split at ok
  · cases ok
  rename_i closed
  have hat :=
    forM_ok ok ((List.range own.vars).map inst)
      (by simpa using mem_instantiations ((List.range own.vars).map inst))
  have hEq :=
    FnLabels.at_congr (i := inst) (j := fun v => ((List.range own.vars).map inst).getD v false)
      (by simpa using closed) (fun v hv => by simp [hv])
  dsimp only [fnAt] at hat
  repeat' split at hat
  all_goals try cases hat
  obtain ⟨out, hbody, hret⟩ := bind_eq_ok hat
  split at hret
  · cases hret
  exact ⟨_, out, ⟨hEq, hbody, by simp_all, by simp_all, by simp_all, by simp_all⟩⟩

/-- Decomposition of a succeeding `Fn.meaning` evaluation into entry cells `entry` and body outcome
`out`. This is proof-only evidence. -/
private structure FnMeaningOk (env : Env) (o : Oracle) (f : Fn) (args : List Val) (w : World)
    (r : CallResult) (entry : EntryCells) (out : Outcome) : Prop where
  /-- `Core.entryCells` succeeds -/
  entryEq : Core.entryCells f.sig.params args 0 = some entry
  /-- `f.body` evaluates to `out` -/
  bodyEq :
    f.body.eval ⟨.w64, env, o⟩ ⟨entry.params.reverse ++ entry.targets.reverse, w, 0⟩ = some out
  /-- `out.signal` yields `r.result` -/
  resEq : out.signal.result = some r.result
  /-- `finalValues` reads `r.finals` -/
  finalsEq : finalValues out.state f.sig.params 0 = some r.finals
  /-- `r.world` equals `out.state.world` -/
  worldEq : r.world = out.state.world

/-- Unpacks a succeeding `Fn.meaning` call into `FnMeaningOk`. -/
private theorem fnMeaning_some {env : Env} {o : Oracle} {f : Fn} :
    ∀ {args : List Val} {w : World} {r : CallResult},
      Fn.meaning ⟨.w64, env, o⟩ f args w = some r →
        ∃ entry out, FnMeaningOk env o f args w r entry out := by
  intro args w r m
  simp only [Fn.meaning] at m
  split at m <;> try cases m
  split at m <;> try cases m
  split at m <;> try cases m
  exact ⟨_, _, ⟨‹_›, ‹_›, ‹_›, ‹_›, rfl⟩⟩

/-- Every function Core's label, type, and borrow checks accept noninterferes at every instantiation
of its label variables. -/
private theorem statement : Statement := by
  intro labels env f own prem inst
  obtain ⟨inst', out, chk⟩ := fnOk_at prem.labelled inst
  rw [chk.atEq]
  intro o₁ o₂ args₁ args₂ w₁ w₂ r₁ r₂ agree trace pub shape fit₁ fit₂ m₁ m₂
  obtain ⟨e₁, o₁', ev₁⟩ := fnMeaning_some m₁
  obtain ⟨e₂, o₂', ev₂⟩ := fnMeaning_some m₂
  have tprem : FnTypedPremises labels env f := ⟨prem.checked, prem.borrowed, prem.fits, prem.envOk⟩
  let paramTrees := own.paramTreesList.map (·.at inst')
  have len : paramTrees.length = f.sig.params.length := by simpa [paramTrees] using chk.paramLen
  have srel :=
    start_rel_lens (s := ⟨labels, f.sig.params, paramTrees, args₁, args₂, e₁, e₂, w₁, w₂⟩)
      ⟨len, by simpa [FnLabels.at, paramTrees] using pub,
        ShapeAgree.congr (slicesFit_iff chk.slices) shape, fit₁.mem fun _ _ fits => fits.refFree,
        fit₂.mem fun _ _ fits => fits.refFree, ev₁.entryEq, ev₂.entryEq, trace⟩
      fit₁ fit₂
  have lk :=
    lockLens (s :=
      ⟨⟨⟨labels, own.resTree.at inst'⟩, env, .w64, o₁, o₂⟩, f.body,
        LabelCheck.entryCells f.sig.params paramTrees, out,
        ⟨e₁.params.reverse ++ e₁.targets.reverse, w₁, 0⟩,
        ⟨e₂.params.reverse ++ e₂.targets.reverse, w₂, 0⟩, o₁', o₂'⟩)
      (lens := LabelCheck.entryLens f.sig.params)
      ⟨prem.envOk, externs_noninterfere .w64 labels, agree,
        fn_visits_typed tprem o₁ fit₁ ev₁.entryEq, fn_visits_typed tprem o₂ fit₂ ev₂.entryEq,
        fun sym sig m own' inst'' hown => prem.callees sym sig m own' hown inst'', ev₁.bodyEq,
        ev₂.bodyEq⟩
      ⟨chk.bodyOk, srel⟩
  refine
    ⟨by
      rw [ev₁.worldEq, ev₂.worldEq]
      exact lk.1.rel.world,
      fn_result_agree (ce :=
        ⟨⟨labels, own.resTree.at inst'⟩, LabelCheck.entryCells f.sig.params paramTrees,
          some (LabelCheck.entryLens f.sig.params), false⟩)
        (sp := ⟨o₁'.signal, o₂'.signal⟩) (vp := ⟨r₁.result, r₂.result⟩)
        ⟨chk.bodyOk, chk.flows, lk.2, ev₁.resEq, ev₂.resEq⟩,
      ?_⟩
  show PublicAgree (own.finalTreesList.map (·.at inst')) _ _
  rw [chk.finalsEq, exclusiveLabels_map]
  exact
    finalValues_agree len
      (fun j c v₁ v₂ hc => by
        rw [Nat.zero_add]
        exact lk.1.rel.cellAt_same (sp := ⟨o₁'.state, o₂'.state⟩) hc v₁ v₂)
      ev₁.finalsEq ev₂.finalsEq

end Millipede.LabelSound
