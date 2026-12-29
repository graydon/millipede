module

public import Millipede.Compile.LabelSoundLock
public import Millipede.Core.LayoutProofs

/-!
# Functions the label check accepts noninterfere

`statement` proves `Millipede.LabelSound.Statement`: every function Core's label, type and borrow
checks accept noninterferes at every instantiation of its label variables. `externs_noninterfere`
proves that each extern call noninterferes for the labels the check gives it. The call shows its
words and bytes only when every parameter is public, and its answer only when its result is public.
The answer's bytes are split over the exclusive parameters at offsets that their sizes and lengths
set, which are public, so each public final value is read at the same offset in both answers.
`noninterferes_of_externs` proves the guarantee for a function from that fact.

The proof for a function reads, from the check of the function at an instantiation that agrees
with the given one on its label variables, the check of the body on the store at entry. The two
runs' stores at entry are related, since their public arguments are equal and their slice
parameters hold slices of equal lengths, and `lockLens` relates the stores and signals at the end.
A public result means that the body never leaves early under a secret program counter, so both runs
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

/-- Unpacked facts from a succeeding `fnAt` check at instantiation `inst`. This is proof-only
evidence. -/
private structure FnAtOk (labels : Callee → Option FnLabels) (f : Fn) (own : FnLabels)
    (inst : Nat → Bool) (out : Out) : Prop where
  /-- parameter label count matches `f.sig.params.length` -/
  paramLen : own.paramTreesList.length = f.sig.params.length
  /-- final label trees match exclusive parameters -/
  finalsEq : own.finalTreesList = exclusiveLabels f.sig.params own.paramTreesList
  /-- slice flags match `f.sig.params` -/
  slicesOk : slicesFit own.slices f.sig.params = true
  /-- `checkLens` accepts `f.body` with outcome `out` -/
  bodyOk :
    checkLens ⟨labels, own.resTree.at inst⟩
        (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at inst)))
        (LabelCheck.entryLens f.sig.params) false f.body =
      .ok out
  /-- `out.tree` flows into the function's instantiated result tree -/
  resultFlows : LabelTree.le out.tree (own.resTree.at inst) = true

/-- A succeeding `fnAt` check yields an `Out` satisfying `FnAtOk`. -/
private theorem fnAt_ok {labels : Callee → Option FnLabels} {f : Fn} {own : FnLabels}
    {inst : Nat → Bool} (h : fnAt labels f own inst = .ok ()) :
    ∃ out, FnAtOk labels f own inst out := by
  dsimp only [fnAt] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨out, ho, h⟩ := bind_eq_ok h
  split at h
  · cases h
  · exact ⟨out, ⟨by simp_all, by simp_all, by simp_all, ho, by simp_all⟩⟩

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

/-- What the entry cells of one run hold with target cells numbered from level `next`, recording
that value parameters hold arguments and reference or slice parameters point to their own target
cells. This is proof-only evidence. -/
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
              v.target = some ⟨next + j, []⟩ ∧ (targetCells tys trees)[j]? = some ⟨c.label, false⟩)

/-- Parameters for prepending one entry cell in `EntryOk.byRef` or `EntryOk.byVal`. This is
data. -/
private structure EntryStepData where
  /-- the target-cell level offset -/
  next : Nat
  /-- the remaining parameter types -/
  tys : List Ty
  /-- the remaining parameter label trees -/
  trees : List LabelTree
  /-- the remaining argument values -/
  vals : List Val
  /-- the remaining entry cells -/
  entry : EntryCells
  /-- the prepended parameter type -/
  ty : Ty
  /-- the prepended parameter label tree -/
  tree : LabelTree
  /-- the prepended argument value -/
  val : Val

/-- Extending `EntryOk` with a by-reference parameter preserves `EntryOk`. -/
private theorem EntryOk.byRef {s : EntryStepData} {p : Val}
    (ok : EntryOk (s.next + 1) s.tys s.trees s.vals s.entry) (byRef : s.ty.isByRef = true)
    (points : p.target = some ⟨s.next, []⟩) :
    EntryOk s.next (s.ty :: s.tys) (s.tree :: s.trees) (s.val :: s.vals)
      ⟨p :: s.entry.params, s.val :: s.entry.targets⟩ := by
  refine
    ⟨by
      rw [targetCells_byRef byRef]
      simp [ok.targets], fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .head _
      · exact .tail _ (ok.target w hw), by
      have hlen := ok.params
      simp [paramCells] at hlen ⊢
      omega, fun k c w hc hw => ?_⟩
  rw [targetCells_byRef byRef]
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw
    subst hc hw
    exact ⟨by simp [byRef], fun _ => ⟨0, points, rfl⟩⟩
  | succ
    k =>
    obtain ⟨byVal, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw)
    exact
      ⟨fun r => .tail _ (byVal r), fun r =>
        let ⟨j, pt, hj⟩ := ref r
        ⟨j + 1, by rw [pt, show s.next + 1 + j = s.next + (j + 1) by omega], by simpa using hj⟩⟩

/-- Extending `EntryOk` with a by-value parameter preserves `EntryOk`. -/
private theorem EntryOk.byVal {s : EntryStepData} (ok : EntryOk s.next s.tys s.trees s.vals s.entry)
    (byVal : s.ty.isByRef = false) :
    EntryOk s.next (s.ty :: s.tys) (s.tree :: s.trees) (s.val :: s.vals)
      ⟨s.val :: s.entry.params, s.entry.targets⟩ := by
  refine
    ⟨by
      rw [targetCells_byVal byVal]
      exact ok.targets, fun _ hw => .tail _ (ok.target _ hw), by
      have hlen := ok.params
      simp [paramCells] at hlen ⊢
      omega, fun k c w hc hw => ?_⟩
  rw [targetCells_byVal byVal]
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw
    subst hc hw
    exact ⟨fun _ => .head _, by simp [byVal]⟩
  | succ
    k =>
    obtain ⟨bv, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw)
    exact ⟨fun r => .tail _ (bv r), ref⟩

/-- Pointwise agreement on target cells is preserved by consing an agreeing cell pair. -/
private theorem agree_cons {cs : List Cell} {xs ys : List Val} {c₀ : Cell} {a b : Val}
    (h₀ : ValAgree c₀.label a b)
    (h :
      ∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
        cs[j]? = some c → xs[j]? = some v₁ → ys[j]? = some v₂ → ValAgree c.label v₁ v₂) :
    ∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
      (c₀ :: cs)[j]? = some c →
        (a :: xs)[j]? = some v₁ → (b :: ys)[j]? = some v₂ → ValAgree c.label v₁ v₂
  | 0, c, v₁, v₂, hc, h₁, h₂ => by
    simp at hc h₁ h₂
    subst hc h₁ h₂
    exact h₀
  | j + 1, c, v₁, v₂, hc, h₁, h₂ => by
    simpa using h j c v₁ v₂ (by simpa using hc) (by simpa using h₁) (by simpa using h₂)

/-- Agreement on a head pair and tail lists extends to `PublicAgree` on the cons lists. -/
private theorem PublicAgree.cons {t : LabelTree} {ts : List LabelTree} {v₁ v₂ : Val}
    {vs₁ vs₂ : List Val} (head : ValAgree t v₁ v₂) (tail : PublicAgree ts vs₁ vs₂) :
    PublicAgree (t :: ts) (v₁ :: vs₁) (v₂ :: vs₂) :=
  ⟨by simp [tail.1], fun k t' hk v₁' v₂' h₁ h₂ => by
    cases k with
    | zero =>
      simp at hk h₁ h₂
      subst hk h₁ h₂
      exact head
    | succ k =>
      exact tail.2 k t' (by simpa using hk) v₁' v₂' (by simpa using h₁) (by simpa using h₂)⟩

/-- Agreement on lists implies `ShapeAgree` on their tails. -/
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

/-- `entryParam` always produces a reference or slice targeting level `next` with empty
selector. -/
private theorem entryParam_target (ty : Ty) (next : Nat) (v : Val) :
    (entryParam ty next v).target = some ⟨next, []⟩ := by
  unfold entryParam
  split <;> rfl

/-- Inputs for inverting `Core.entryCells` on a cons pair. This is data. -/
private structure EntryConsSite where
  /-- the head parameter type -/
  ty : Ty
  /-- the tail parameter types -/
  tys : List Ty
  /-- the head argument value -/
  val : Val
  /-- the tail argument values -/
  vals : List Val
  /-- the target-cell level offset -/
  next : Nat
  /-- the resulting entry cells -/
  entry : EntryCells

/-- Evidence for the by-reference branch of `entryCells_cons`. This is proof-only evidence. -/
private structure EntryConsByRef (s : EntryConsSite) (rest : EntryCells) : Prop where
  /-- `s.ty` is passed by reference -/
  isByRef : s.ty.isByRef = true
  /-- if `s.ty` is a slice, `s.val` is an aggregate -/
  isAgg : Inline.isSlice s.ty = true → ∃ elems, s.val = .agg elems
  /-- the tail arguments build `rest` from level `s.next + 1` -/
  tailOk : Core.entryCells s.tys s.vals (s.next + 1) = some rest
  /-- `s.entry` prepends `entryParam` and `s.val` to `rest` -/
  entryEq : s.entry = ⟨entryParam s.ty s.next s.val :: rest.params, s.val :: rest.targets⟩

/-- Evidence for the by-value branch of `entryCells_cons`. This is proof-only evidence. -/
private structure EntryConsByVal (s : EntryConsSite) (rest : EntryCells) : Prop where
  /-- `s.ty` is passed by value -/
  notByRef : s.ty.isByRef = false
  /-- the tail arguments build `rest` from level `s.next` -/
  tailOk : Core.entryCells s.tys s.vals s.next = some rest
  /-- `s.entry` prepends `s.val` to `rest.params` -/
  entryEq : s.entry = ⟨s.val :: rest.params, rest.targets⟩

/-- A succeeding `Core.entryCells` on a cons pair splits into either `EntryConsByRef` or
`EntryConsByVal`. -/
private theorem entryCells_cons {s : EntryConsSite}
    (h : Core.entryCells (s.ty :: s.tys) (s.val :: s.vals) s.next = some s.entry) :
    (∃ rest, EntryConsByRef s rest) ∨ (∃ rest, EntryConsByVal s rest) := by
  cases hty : s.ty with
  | ref ex target =>
    rw [hty] at h
    simp only [Core.entryCells, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, he⟩ := h
    exact
      .inl
        ⟨l,
          ⟨by
            rw [hty]
            rfl, by
            rw [hty]
            exact nofun, hl, by
            rw [← he, hty]
            rfl⟩⟩
  | slice ex elem =>
    rw [hty] at h
    cases hv : s.val with
    | agg elems =>
      rw [hv] at h
      simp only [Core.entryCells, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, he⟩ := h
      exact
        .inl
          ⟨l,
            ⟨by
              rw [hty]
              rfl, fun _ => ⟨elems, hv⟩, hl, by
              rw [← he, hty, hv]
              rfl⟩⟩
    | _ =>
      rw [hv] at h
      simp [Core.entryCells] at h
  | _ =>
    rw [hty] at h
    simp only [Core.entryCells, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, he⟩ := h
    exact
      .inr
        ⟨l,
          ⟨by
            rw [hty]
            rfl, hl, he.symm⟩⟩

/-- Combined relation between two runs' entry cells produced by `entry_rel`. This is proof-only
evidence. -/
private structure EntryRelOk (next : Nat) (tys : List Ty) (trees : List LabelTree)
    (vals₁ vals₂ : List Val) (e₁ e₂ : EntryCells) : Prop where
  /-- the first entry cells satisfy `EntryOk` -/
  ok₁ : EntryOk next tys trees vals₁ e₁
  /-- the second entry cells satisfy `EntryOk` -/
  ok₂ : EntryOk next tys trees vals₂ e₂
  /-- corresponding target cells agree at their label trees -/
  targetsAgree :
    ∀ (j : Nat) (c : Cell) (v₁ v₂ : Val),
      (targetCells tys trees)[j]? = some c →
        e₁.targets[j]? = some v₁ → e₂.targets[j]? = some v₂ → ValAgree c.label v₁ v₂
  /-- corresponding parameter cells are identical when references and agree when values -/
  paramsAgree :
    ∀ (k : Nat) (c : Cell),
      (paramCells tys trees)[k]? = some c →
        (c.ref = true → e₁.params[k]? = e₂.params[k]?) ∧
          (c.ref = false →
            ∀ v₁ v₂, e₁.params[k]? = some v₁ → e₂.params[k]? = some v₂ → ValAgree c.label v₁ v₂)
  /-- corresponding slice parameters have equal slice length -/
  sliceLen :
    ∀ (k : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
      e₁.params[k]? = some (.slice a₁ s₁ n₁) → e₂.params[k]? = some (.slice a₂ s₂ n₂) → n₁ = n₂

/-- Data for the by-reference inductive step of `entry_rel`. This is data. -/
private structure EntryRelByRefSite where
  /-- the target-cell level offset -/
  next : Nat
  /-- the head parameter type -/
  ty : Ty
  /-- the tail parameter types -/
  tys : List Ty
  /-- the head parameter label tree -/
  tree : LabelTree
  /-- the tail parameter label trees -/
  trees : List LabelTree
  /-- the first run's head argument value -/
  val₁ : Val
  /-- the second run's head argument value -/
  val₂ : Val
  /-- the first run's tail argument values -/
  vals₁ : List Val
  /-- the second run's tail argument values -/
  vals₂ : List Val
  /-- the first run's tail entry cells -/
  rest₁ : EntryCells
  /-- the second run's tail entry cells -/
  rest₂ : EntryCells

/-- Premises for `entry_rel_byRef`. This is proof-only evidence. -/
private structure EntryRelByRefOk (s : EntryRelByRefSite) : Prop where
  /-- `s.ty` is passed by reference -/
  byRef : s.ty.isByRef = true
  /-- the head argument values agree at `s.tree` -/
  same : ValAgree s.tree s.val₁ s.val₂
  /-- if `s.ty` is a slice, `s.val₁` is an aggregate -/
  agg₁ : Inline.isSlice s.ty = true → ∃ elems, s.val₁ = .agg elems
  /-- if `s.ty` is a slice, `s.val₂` is an aggregate -/
  agg₂ : Inline.isSlice s.ty = true → ∃ elems, s.val₂ = .agg elems
  /-- slice arguments have equal element counts -/
  shapeHead :
    Inline.isSlice s.ty = true →
      ∀ e₁ e₂, s.val₁ = .agg e₁ → s.val₂ = .agg e₂ → e₁.length = e₂.length
  /-- the tail entry cells satisfy `EntryRelOk` -/
  tail : EntryRelOk (s.next + 1) s.tys s.trees s.vals₁ s.vals₂ s.rest₁ s.rest₂

/-- By-reference step of `entry_rel`. -/
private theorem entry_rel_byRef {s : EntryRelByRefSite} (ok : EntryRelByRefOk s) :
    EntryRelOk s.next (s.ty :: s.tys) (s.tree :: s.trees) (s.val₁ :: s.vals₁) (s.val₂ :: s.vals₂)
      ⟨entryParam s.ty s.next s.val₁ :: s.rest₁.params, s.val₁ :: s.rest₁.targets⟩
      ⟨entryParam s.ty s.next s.val₂ :: s.rest₂.params, s.val₂ :: s.rest₂.targets⟩ := by
  have br := ok.byRef
  have ih := ok.tail
  have paramSame : entryParam s.ty s.next s.val₁ = entryParam s.ty s.next s.val₂ := by
    cases hty : s.ty <;> simp only [entryParam]
    case
      slice =>
      have hsl : Inline.isSlice s.ty = true := by
        rw [hty]
        rfl
      obtain ⟨e₁, he₁⟩ := ok.agg₁ hsl
      obtain ⟨e₂, he₂⟩ := ok.agg₂ hsl
      have hlen := ok.shapeHead hsl e₁ e₂ he₁ he₂
      rw [he₁, he₂]
      simp [hlen]
    all_goals rfl
  refine
    ⟨ih.ok₁.byRef (s := ⟨s.next, s.tys, s.trees, s.vals₁, s.rest₁, s.ty, s.tree, s.val₁⟩) br
        (entryParam_target ..),
      ih.ok₂.byRef (s := ⟨s.next, s.tys, s.trees, s.vals₂, s.rest₂, s.ty, s.tree, s.val₂⟩) br
        (entryParam_target ..),
      by
      rw [targetCells_byRef br]
      exact agree_cons ok.same ih.targetsAgree, fun k c hc => by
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
    unfold entryParam at g₁
    split at g₁ <;> simp only [Val.slice.injEq, reduceCtorEq] at g₁
    rename_i ex elem elems₁ hty hv₁
    have hsl : Inline.isSlice s.ty = true := by
      rw [hty]
      rfl
    obtain ⟨elems₂, hv₂⟩ := ok.agg₂ hsl
    rw [hty, hv₂] at g₂
    simp only [entryParam, Val.slice.injEq] at g₂
    rw [← g₁.2.2, ← g₂.2.2]
    exact ok.shapeHead hsl elems₁ elems₂ hv₁ hv₂
  | succ k => exact ih.sliceLen k a₁ a₂ s₁ s₂ n₁ n₂ (by simpa using g₁) (by simpa using g₂)

/-- By-value step of `entry_rel`. -/
private theorem entry_rel_byVal {s : EntryRelByRefSite} (notByRef : s.ty.isByRef = false)
    (same : ValAgree s.tree s.val₁ s.val₂) (free₁ : refFree s.val₁ = true)
    (tail : EntryRelOk s.next s.tys s.trees s.vals₁ s.vals₂ s.rest₁ s.rest₂) :
    EntryRelOk s.next (s.ty :: s.tys) (s.tree :: s.trees) (s.val₁ :: s.vals₁) (s.val₂ :: s.vals₂)
      ⟨s.val₁ :: s.rest₁.params, s.rest₁.targets⟩ ⟨s.val₂ :: s.rest₂.params, s.rest₂.targets⟩ := by
  refine
    ⟨tail.ok₁.byVal (s := ⟨s.next, s.tys, s.trees, s.vals₁, s.rest₁, s.ty, s.tree, s.val₁⟩)
        notByRef,
      tail.ok₂.byVal (s := ⟨s.next, s.tys, s.trees, s.vals₂, s.rest₂, s.ty, s.tree, s.val₂⟩)
        notByRef,
      by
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

/-- The entry cells of two runs whose arguments agree on the public parameters and on the lengths
of the slices hold what `EntryOk` says, agree on the public cells, and give every slice parameter
a slice of the same length in both runs. -/
private theorem entry_rel {tys : List Ty} :
    ∀ {trees : List LabelTree} {vals₁ vals₂ : List Val} {next : Nat} {e₁ e₂ : EntryCells},
      trees.length = tys.length →
        PublicAgree trees vals₁ vals₂ →
        ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ →
        (∀ v ∈ vals₁, refFree v = true) →
        (∀ v ∈ vals₂, refFree v = true) →
        Core.entryCells tys vals₁ next = some e₁ →
        Core.entryCells tys vals₂ next = some e₂ → EntryRelOk next tys trees vals₁ vals₂ e₁ e₂ := by
  induction tys with
  | nil =>
    intro trees vals₁ vals₂ next e₁ e₂ len _agree _shape _free₁ _free₂ h₁ h₂
    cases vals₁ <;> cases vals₂ <;> simp [Core.entryCells] at h₁ h₂
    subst h₁ h₂
    obtain rfl : trees = [] := List.eq_nil_of_length_eq_zero len
    exact
      ⟨⟨rfl, by simp, rfl, by simp [paramCells]⟩, ⟨rfl, by simp, rfl, by simp [paramCells]⟩, by
        simp [targetCells], by simp [paramCells], by simp⟩
  | cons ty tys ih =>
    intro trees vals₁ vals₂ next e₁ e₂ len agree shape free₁ free₂ h₁ h₂
    rcases trees with _ | ⟨t, ts⟩
    · simp at len
    rcases vals₁ with _ | ⟨v₁, vs₁⟩
    · cases h₁
    rcases vals₂ with _ | ⟨v₂, vs₂⟩
    · cases h₂
    have same := PublicAgree.head agree
    have ih' {nxt l₁ l₂} (hl₁ : Core.entryCells tys vs₁ nxt = some l₁)
      (hl₂ : Core.entryCells tys vs₂ nxt = some l₂) :=
      ih (by simpa using len) (PublicAgree.tail agree) (ShapeAgree.tail shape)
        (fun v hv => free₁ v (.tail _ hv)) (fun v hv => free₂ v (.tail _ hv)) hl₁ hl₂
    rcases entryCells_cons (s := ⟨ty, tys, v₁, vs₁, next, e₁⟩) h₁ with ⟨l₁, c₁⟩ | ⟨l₁, c₁⟩
    · rcases entryCells_cons (s := ⟨ty, tys, v₂, vs₂, next, e₂⟩) h₂ with ⟨l₂, c₂⟩ | ⟨l₂, c₂⟩
      · have he₁ : e₁ = _ := c₁.entryEq
        have he₂ : e₂ = _ := c₂.entryEq
        rw [he₁, he₂]
        exact
          entry_rel_byRef (s := ⟨next, ty, tys, t, ts, v₁, v₂, vs₁, vs₂, l₁, l₂⟩)
            ⟨c₁.isByRef, same, c₁.isAgg, c₂.isAgg, fun sl a b ha hb =>
              shape 0 a b (by simp [sl]) (by simpa using ha) (by simpa using hb),
              ih' c₁.tailOk c₂.tailOk⟩
      · exact absurd c₂.notByRef (by simp [c₁.isByRef])
    · rcases entryCells_cons (s := ⟨ty, tys, v₂, vs₂, next, e₂⟩) h₂ with ⟨l₂, c₂⟩ | ⟨l₂, c₂⟩
      · exact absurd c₁.notByRef (by simp [c₂.isByRef])
      · have he₁ : e₁ = _ := c₁.entryEq
        have he₂ : e₂ = _ := c₂.entryEq
        rw [he₁, he₂]
        exact
          entry_rel_byVal (s := ⟨next, ty, tys, t, ts, v₁, v₂, vs₁, vs₂, l₁, l₂⟩) c₁.notByRef same
            (free₁ v₁ (.head _)) (ih' c₁.tailOk c₂.tailOk)

/-- Reference target invariant at one cell level in `LevelsOk`. This is proof-only evidence. -/
private structure LevelRefOk (cs : List Cell) (lvl : Nat) (label : LabelTree) (v : Val)
    (path : Path) : Prop where
  /-- `v` targets `path` -/
  points : v.target = some path
  /-- `path` targets a whole cell -/
  selNil : path.sel = []
  /-- the target root is strictly older than `lvl` -/
  below : path.root < lvl
  /-- the target cell holds `label` without a reference -/
  targetCell : cs[path.root]? = some ⟨label, false⟩

/-- Level-wise cell invariant from oldest to newest ensuring value cells are reference-free and
reference or slice cells point to older non-reference cells with matching labels. This is a
`Prop`. -/
private def LevelsOk (cs : List Cell) (vs : List Val) : Prop :=
  ∀ (lvl : Nat) (c : Cell) (v : Val),
    cs[lvl]? = some c →
      vs[lvl]? = some v →
      (c.ref = false → refFree v = true) ∧ (c.ref = true → ∃ path, LevelRefOk cs lvl c.label v path)

/-- Reversing level-wise `LevelsOk` cells produces a store satisfying `Holds`. -/
private theorem holds_levels {cs : List Cell} {vs : List Val} {w : World} {n : Nat}
    (len : vs.length = cs.length) (ok : LevelsOk cs vs) : Holds cs.reverse ⟨vs.reverse, w, n⟩ := by
  refine ⟨by simp [len], fun idx c v hc hv => ?_⟩
  have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
  rw [List.getElem?_reverse (by simpa using lt)] at hc
  rw [List.getElem?_reverse (by simpa [len] using lt), len] at hv
  obtain ⟨free, ref⟩ := ok _ c v hc hv
  refine ⟨free, fun r => ?_⟩
  obtain ⟨path, refOk⟩ := ref r
  have hbelow := refOk.below
  refine
    ⟨⟨path, ⟨c.label, false⟩⟩,
      ⟨refOk.points, by
        simp
        omega, ?_, rfl, by simp [refOk.selNil, LabelTree.atPath]⟩⟩
  rw [List.getElem?_reverse
      (by
        simp
        omega),
    List.length_reverse, show cs.length - 1 - (cs.length - 1 - path.root) = path.root by omega]
  exact refOk.targetCell

/-- Level-wise premises for constructing `Rel` on reversed stores. This is proof-only evidence. -/
private structure RelLevelsOk (labels : Callee → Option FnLabels) (cs : List Cell)
    (vs₁ vs₂ : List Val) (w₁ w₂ : World) : Prop where
  /-- first cell list length matches `cs` -/
  len₁ : vs₁.length = cs.length
  /-- second cell list length matches `cs` -/
  len₂ : vs₂.length = cs.length
  /-- first cell list satisfies `LevelsOk` -/
  ok₁ : LevelsOk cs vs₁
  /-- second cell list satisfies `LevelsOk` -/
  ok₂ : LevelsOk cs vs₂
  /-- cells agree level by level -/
  same :
    ∀ (lvl : Nat) (c : Cell),
      cs[lvl]? = some c →
        (c.ref = true → c.label.allSecret = false → vs₁[lvl]? = vs₂[lvl]?) ∧
          (c.ref = false →
            ∀ v₁ v₂, vs₁[lvl]? = some v₁ → vs₂[lvl]? = some v₂ → ValAgree c.label v₁ v₂)
  /-- slice cells have equal lengths level by level -/
  slice :
    ∀ (lvl : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
      vs₁[lvl]? = some (.slice a₁ s₁ n₁) → vs₂[lvl]? = some (.slice a₂ s₂ n₂) → n₁ = n₂
  /-- worlds agree on public extern events -/
  world : publicTrace labels w₁ = publicTrace labels w₂

/-- Level-wise `RelLevelsOk` premises establish `Rel` on reversed stores. -/
private theorem rel_levels {labels : Callee → Option FnLabels} {cs : List Cell} {vs₁ vs₂ : List Val}
    {w₁ w₂ : World} (ok : RelLevelsOk labels cs vs₁ vs₂ w₁ w₂) :
    Rel ⟨labels, cs.reverse⟩ ⟨vs₁.reverse, w₁, 0⟩ ⟨vs₂.reverse, w₂, 0⟩ := by
  refine
    ⟨holds_levels ok.len₁ ok.ok₁, holds_levels ok.len₂ ok.ok₂, fun idx c hc => ?_,
      fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, ok.world⟩
  · have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
    rw [List.getElem?_reverse (by simpa using lt)] at hc
    simp only
    rw [List.getElem?_reverse (by simpa [ok.len₁] using lt),
      List.getElem?_reverse (by simpa [ok.len₂] using lt), ok.len₁, ok.len₂]
    exact ok.same _ c hc
  · have lt : idx < cs.length := by
      have hlt := (List.getElem?_eq_some_iff.mp g₁).1
      simp [ok.len₁] at hlt
      exact hlt
    simp only at g₁ g₂
    rw [List.getElem?_reverse (by simpa [ok.len₁] using lt), ok.len₁] at g₁
    rw [List.getElem?_reverse (by simpa [ok.len₂] using lt), ok.len₂] at g₂
    exact ok.slice _ a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

/-- `EntryOk` at level 0 with reference-free arguments implies `LevelsOk`. -/
private theorem EntryOk.levels {tys : List Ty} {trees : List LabelTree} {vals : List Val}
    {e : EntryCells} (ok : EntryOk 0 tys trees vals e) (free : ∀ v ∈ vals, refFree v = true) :
    LevelsOk (targetCells tys trees ++ paramCells tys trees) (e.targets ++ e.params) := by
  intro lvl c v hc hv
  by_cases lt : lvl < (targetCells tys trees).length
  · rw [List.getElem?_append_left lt] at hc
    have lt' : lvl < e.targets.length := by
      rw [ok.targets]
      exact lt
    rw [List.getElem?_append_left lt'] at hv
    have cref : c.ref = false := by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
      rfl
    exact ⟨fun _ => free v (ok.target v (List.mem_of_getElem? hv)), fun r => by simp_all⟩
  · rw [List.getElem?_append_right (by omega)] at hc
    rw [List.getElem?_append_right
        (by
          rw [ok.targets]
          omega),
      ok.targets] at hv
    obtain ⟨byVal, ref⟩ := ok.param _ c v hc hv
    cases r : c.ref
    · exact ⟨fun _ => free v (byVal r), nofun⟩
    obtain ⟨j, points, hj⟩ := ref r
    have jlt : j < (targetCells tys trees).length := (List.getElem?_eq_some_iff.mp hj).1
    exact
      ⟨nofun, fun _ =>
        ⟨_,
          ⟨points, rfl, by
            simp
            omega, by simpa [List.getElem?_append_left jlt] using hj⟩⟩⟩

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
  have er := entry_rel ok.len ok.agree ok.shape ok.free₁ ok.free₂ ok.entry₁Eq ok.entry₂Eq
  rw [entryCells_eq, ← List.reverse_append, ← List.reverse_append]
  refine
    rel_levels
      ⟨by simp [er.ok₁.targets, er.ok₁.params], by simp [er.ok₂.targets, er.ok₂.params],
        er.ok₁.levels ok.free₁, er.ok₂.levels ok.free₂, fun lvl c hc => ?_,
        fun lvl a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, ok.world⟩
  · by_cases lt : lvl < (targetCells s.tys s.trees).length
    · rw [List.getElem?_append_left lt] at hc
      have cref : c.ref = false := by
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
        rfl
      have lt₁ : lvl < s.entry₁.targets.length := by
        rw [er.ok₁.targets]
        exact lt
      have lt₂ : lvl < s.entry₂.targets.length := by
        rw [er.ok₂.targets]
        exact lt
      rw [List.getElem?_append_left lt₁, List.getElem?_append_left lt₂]
      exact ⟨fun h => by simp [cref] at h, fun _ v₁ v₂ h₁ h₂ => er.targetsAgree _ c v₁ v₂ hc h₁ h₂⟩
    · rw [List.getElem?_append_right (by omega)] at hc
      rw [List.getElem?_append_right
          (by
            rw [er.ok₁.targets]
            omega),
        List.getElem?_append_right
          (by
            rw [er.ok₂.targets]
            omega),
        er.ok₁.targets, er.ok₂.targets]
      exact ⟨fun hr _ => (er.paramsAgree _ c hc).1 hr, (er.paramsAgree _ c hc).2⟩
  · by_cases lt : lvl < (targetCells s.tys s.trees).length
    · have lt₁ : lvl < s.entry₁.targets.length := by
        rw [er.ok₁.targets]
        exact lt
      rw [List.getElem?_append_left lt₁] at g₁
      have hfree := ok.free₁ _ (er.ok₁.target _ (List.mem_of_getElem? g₁))
      simp [Borrow.NoAlias.pointsBelow] at hfree
    · rw [List.getElem?_append_right
          (by
            rw [er.ok₁.targets]
            omega),
        er.ok₁.targets] at g₁
      rw [List.getElem?_append_right
          (by
            rw [er.ok₂.targets]
            omega),
        er.ok₂.targets] at g₂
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

/-- Target fixed-length flags prepend `ty.targetHasFixedLen` for a by-reference parameter. -/
private theorem targetLens_byRef {ty : Ty} {tys : List Ty} (h : ty.isByRef = true) :
    targetLens (ty :: tys) = ty.targetHasFixedLen :: targetLens tys := by simp [targetLens, h]

/-- Target fixed-length flags are unchanged by a by-value parameter. -/
private theorem targetLens_byVal {ty : Ty} {tys : List Ty} (h : ty.isByRef = false) :
    targetLens (ty :: tys) = targetLens tys := by simp [targetLens, h]

/-- Fixed-length invariants relating two runs' entry cells. This is proof-only evidence. -/
private structure EntryLensRel (next : Nat) (tys : List Ty) (e₁ e₂ : EntryCells) : Prop where
  /-- tracked target array cells have equal element counts -/
  targetArr :
    ∀ (k : Nat) (es₁ es₂ : List Val),
      (targetLens tys)[k]? = some true →
        e₁.targets[k]? = some (.agg es₁) →
        e₂.targets[k]? = some (.agg es₂) → es₁.length = es₂.length
  /-- tracked by-value parameter array cells have equal element counts -/
  paramArr :
    ∀ (k : Nat) (es₁ es₂ : List Val),
      (paramLens tys)[k]? = some true →
        tys[k]?.map (·.isByRef) = some false →
        e₁.params[k]? = some (.agg es₁) → e₂.params[k]? = some (.agg es₂) → es₁.length = es₂.length
  /-- tracked by-reference parameter cells hold identical paths -/
  paramRef :
    ∀ (k : Nat) (p₁ p₂ : Path),
      (paramLens tys)[k]? = some true →
        tys[k]?.map (·.isByRef) = some true →
        e₁.params[k]? = some (.ref p₁) → e₂.params[k]? = some (.ref p₂) → p₁ = p₂
  /-- tracked by-reference parameter cells point to whole tracked target cells -/
  paramTgt :
    ∀ (k : Nat) (p : Path),
      (paramLens tys)[k]? = some true →
        tys[k]?.map (·.isByRef) = some true →
        (e₁.params[k]? = some (.ref p) ∨ e₂.params[k]? = some (.ref p)) →
        ∃ j, p = ⟨next + j, []⟩ ∧ (targetLens tys)[j]? = some true

/-- Two aggregates fitting the same static array type have equal length. -/
private theorem arr_len_eq_of_fits {elem : Ty} {n : Nat} {width : Width} {es₁ es₂ : List Val}
    (f₁ : TypeSound.Fits (.arr elem n) (.agg es₁) width)
    (f₂ : TypeSound.Fits (.arr elem n) (.agg es₂) width) : es₁.length = es₂.length := by
  obtain ⟨_, a₁⟩ := TypeSound.fits_arr.mp f₁
  obtain ⟨_, a₂⟩ := TypeSound.fits_arr.mp f₂
  have h₁ := a₁.valEq
  have h₂ := a₂.valEq
  cases h₁
  cases h₂
  have hl₁ := a₁.lengthEq
  have hl₂ := a₂.lengthEq
  omega

/-- Data for the by-reference inductive step of `entryLens_rel`. This is data. -/
private structure EntryLensByRefSite where
  /-- the target-cell level offset -/
  next : Nat
  /-- the head parameter type -/
  ty : Ty
  /-- the tail parameter types -/
  tys : List Ty
  /-- the first run's head argument value -/
  val₁ : Val
  /-- the second run's head argument value -/
  val₂ : Val
  /-- the first run's tail entry cells -/
  rest₁ : EntryCells
  /-- the second run's tail entry cells -/
  rest₂ : EntryCells
  /-- the target word width -/
  width : Width

/-- Premises for `entryLens_rel_byRef`. This is proof-only evidence. -/
private structure EntryLensByRefOk (s : EntryLensByRefSite) : Prop where
  /-- `s.ty` is passed by reference -/
  byRef : s.ty.isByRef = true
  /-- if `s.ty` is a slice, `s.val₁` is an aggregate -/
  agg₁ : Inline.isSlice s.ty = true → ∃ elems, s.val₁ = .agg elems
  /-- if `s.ty` is a slice, `s.val₂` is an aggregate -/
  agg₂ : Inline.isSlice s.ty = true → ∃ elems, s.val₂ = .agg elems
  /-- `s.val₁` fits `s.ty` as a passed argument -/
  fit₁ : TypeSound.PassedFits s.ty s.val₁ s.width
  /-- `s.val₂` fits `s.ty` as a passed argument -/
  fit₂ : TypeSound.PassedFits s.ty s.val₂ s.width
  /-- the tail entry cells satisfy `EntryLensRel` -/
  tail : EntryLensRel (s.next + 1) s.tys s.rest₁ s.rest₂

/-- Target-pointing invariant for `entryLens_rel_byRef`. -/
private theorem entryLens_rel_byRef_tgt {s : EntryLensByRefSite} (ok : EntryLensByRefOk s) :
    ∀ (k : Nat) (p : Path),
      (paramLens (s.ty :: s.tys))[k]? = some true →
        (s.ty :: s.tys)[k]?.map (·.isByRef) = some true →
        ((entryParam s.ty s.next s.val₁ :: s.rest₁.params)[k]? = some (.ref p) ∨
          (entryParam s.ty s.next s.val₂ :: s.rest₂.params)[k]? = some (.ref p)) →
        ∃ j, p = ⟨s.next + j, []⟩ ∧ (targetLens (s.ty :: s.tys))[j]? = some true := by
  intro k p hk hbr' gor
  rw [targetLens_byRef ok.byRef]
  cases k with
  | zero =>
    simp only [paramLens, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hk
    cases hty : s.ty with
    | ref ex target =>
      rw [hty] at hk gor
      cases target with
      | arr _ _ =>
        simp only [List.getElem?_cons_zero, entryParam, Option.some.injEq] at gor
        rcases gor with h | h <;> cases h <;> exact ⟨0, rfl, rfl⟩
      | _ => simp [Ty.hasFixedLen] at hk
    | slice ex
      elem =>
      have hsl : Inline.isSlice s.ty = true := by
        rw [hty]
        rfl
      obtain ⟨e₁, hv₁⟩ := ok.agg₁ hsl
      obtain ⟨e₂, hv₂⟩ := ok.agg₂ hsl
      rw [hty, hv₁, hv₂] at gor
      simp only [List.getElem?_cons_zero, entryParam, Option.some.injEq] at gor
      rcases gor with h | h <;> cases h
    | _ =>
      have br := ok.byRef
      rw [hty] at br
      simp [Ty.isByRef] at br
  | succ
    k =>
    obtain ⟨j, hp, hj⟩ :=
      ok.tail.paramTgt k p (by simpa [paramLens] using hk) (by simpa using hbr')
        (by simpa using gor)
    exact ⟨j + 1, by rw [hp, show s.next + 1 + j = s.next + (j + 1) by omega], by simpa using hj⟩

/-- By-reference inductive step of `entryLens_rel`. -/
private theorem entryLens_rel_byRef {s : EntryLensByRefSite} (ok : EntryLensByRefOk s) :
    EntryLensRel s.next (s.ty :: s.tys)
      ⟨entryParam s.ty s.next s.val₁ :: s.rest₁.params, s.val₁ :: s.rest₁.targets⟩
      ⟨entryParam s.ty s.next s.val₂ :: s.rest₂.params, s.val₂ :: s.rest₂.targets⟩ := by
  have hTgt := entryLens_rel_byRef_tgt ok
  have br := ok.byRef
  have ih := ok.tail
  refine
    ⟨fun k es₁ es₂ hk g₁ g₂ => ?_, fun k es₁ es₂ hk nb g₁ g₂ => ?_, fun k p₁ p₂ hk hbr' g₁ g₂ => ?_,
      hTgt⟩
  · rw [targetLens_byRef br] at hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk g₁ g₂
      cases hty : s.ty with
      | ref ex target =>
        rw [hty] at hk
        cases target with
        | arr elem len =>
          have hf₁ := ok.fit₁
          have hf₂ := ok.fit₂
          rw [hty, g₁] at hf₁
          rw [hty, g₂] at hf₂
          exact arr_len_eq_of_fits hf₁ hf₂
        | _ => simp [Ty.targetHasFixedLen] at hk
      | _ =>
        rw [hty] at hk
        simp [Ty.targetHasFixedLen] at hk
    | succ k => exact ih.targetArr k es₁ es₂ hk (by simpa using g₁) (by simpa using g₂)
  · cases k with
    | zero => simp [br] at nb
    | succ k =>
      exact
        ih.paramArr k es₁ es₂ (by simpa [paramLens] using hk) (by simpa using nb)
          (by simpa using g₁) (by simpa using g₂)
  · cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk g₁ g₂
      cases hty : s.ty with
      | ref _ _ =>
        rw [hty] at g₁ g₂
        simp only [entryParam, Val.ref.injEq] at g₁ g₂
        rw [← g₁, ← g₂]
      | slice _
        _ =>
        have hsl : Inline.isSlice s.ty = true := by
          rw [hty]
          rfl
        obtain ⟨e₁, hv₁⟩ := ok.agg₁ hsl
        rw [hty, hv₁] at g₁
        simp [entryParam] at g₁
      | _ =>
        rw [hty] at br
        simp [Ty.isByRef] at br
    | succ k =>
      exact
        ih.paramRef k p₁ p₂ (by simpa [paramLens] using hk) (by simpa using hbr')
          (by simpa using g₁) (by simpa using g₂)

/-- Two well-typed argument lists produce entry cells satisfying `EntryLensRel`. -/
private theorem entryLens_rel {width : Width} :
    ∀ {next : Nat} {tys : List Ty} {args₁ args₂ : List Val} {e₁ e₂ : EntryCells},
      TypeSound.Each (TypeSound.PassedFits · · width) tys args₁ →
        TypeSound.Each (TypeSound.PassedFits · · width) tys args₂ →
        Core.entryCells tys args₁ next = some e₁ →
        Core.entryCells tys args₂ next = some e₂ → EntryLensRel next tys e₁ e₂
  | _, [], [], [], _, _, _, _, h₁, h₂ => by
    simp only [Core.entryCells, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact
      ⟨fun _ _ _ h => by simp [targetLens] at h, fun _ _ _ h => by simp [paramLens] at h,
        fun _ _ _ h => by simp [paramLens] at h, fun _ _ h => by simp [paramLens] at h⟩
  | next, ty :: tys, v₁ :: vs₁, v₂ :: vs₂, e₁, e₂, fit₁, fit₂, h₁, h₂ => by
    by_cases br : ty.isByRef = true
    · rcases entryCells_cons (s := ⟨ty, tys, v₁, vs₁, next, e₁⟩) h₁ with ⟨l₁, c₁⟩ | ⟨_, c₁⟩
      · rcases entryCells_cons (s := ⟨ty, tys, v₂, vs₂, next, e₂⟩) h₂ with ⟨l₂, c₂⟩ | ⟨_, c₂⟩
        · have he₁ : e₁ = _ := c₁.entryEq
          have he₂ : e₂ = _ := c₂.entryEq
          rw [he₁, he₂]
          exact
            entryLens_rel_byRef (s := ⟨next, ty, tys, v₁, v₂, l₁, l₂, width⟩)
              ⟨br, c₁.isAgg, c₂.isAgg, fit₁.1, fit₂.1,
                entryLens_rel fit₁.2 fit₂.2 c₁.tailOk c₂.tailOk⟩
        · exact absurd c₂.notByRef (by simp [br])
      · exact absurd c₁.notByRef (by simp [br])
    · have nb : ty.isByRef = false := Bool.eq_false_iff.mpr br
      rcases entryCells_cons (s := ⟨ty, tys, v₁, vs₁, next, e₁⟩) h₁ with ⟨_, c₁⟩ | ⟨l₁, c₁⟩
      · exact absurd c₁.isByRef (by simp [nb])
      · rcases entryCells_cons (s := ⟨ty, tys, v₂, vs₂, next, e₂⟩) h₂ with ⟨_, c₂⟩ | ⟨l₂, c₂⟩
        · exact absurd c₂.isByRef (by simp [nb])
        · have he₁ : e₁ = _ := c₁.entryEq
          have he₂ : e₂ = _ := c₂.entryEq
          rw [he₁, he₂]
          have ih := entryLens_rel fit₁.2 fit₂.2 c₁.tailOk c₂.tailOk
          refine
            ⟨fun k es₁ es₂ hk g₁ g₂ => by
              rw [targetLens_byVal nb] at hk
              exact ih.targetArr k es₁ es₂ hk g₁ g₂, fun k es₁ es₂ hk nb' g₁ g₂ => ?_,
              fun k p₁ p₂ hk br' g₁ g₂ => ?_, fun k p hk br' gor => ?_⟩
          · cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk g₁ g₂
              subst g₁ g₂
              cases ty with
              | arr _ _ => exact arr_len_eq_of_fits fit₁.1 fit₂.1
              | _ => simp [paramLens, Ty.hasFixedLen, Ty.isByRef] at hk nb
            | succ k =>
              exact
                ih.paramArr k es₁ es₂ (by simpa [paramLens] using hk) (by simpa using nb')
                  (by simpa using g₁) (by simpa using g₂)
          · cases k with
            | zero => simp [nb] at br'
            | succ k =>
              exact
                ih.paramRef k p₁ p₂ (by simpa [paramLens] using hk) (by simpa using br')
                  (by simpa using g₁) (by simpa using g₂)
          · rw [targetLens_byVal nb]
            cases k with
            | zero => simp [nb] at br'
            | succ k =>
              exact
                ih.paramTgt k p (by simpa [paramLens] using hk) (by simpa using br')
                  (by simpa using gor)
  | _, _ :: _, [], _, _, _, _, _, h₁, _ | _, _ :: _, _, [], _, _, _, _, _, h₁ | _, [], _ :: _, _, _,
    _, _, _, h₁, _ | _, [], _, _ :: _, _, _, _, _, _, h₁ => by simp [Core.entryCells] at h₁

/-- Evidence connecting a parameter cell lookup to its parameter type and label tree. This is
proof-only evidence. -/
private structure ParamCellHit (tys : List Ty) (trees : List LabelTree) (k : Nat) (c : Cell)
    (ty : Ty) (tree : LabelTree) : Prop where
  /-- parameter `k` has type `ty` -/
  tyEq : tys[k]? = some ty
  /-- parameter `k` has label tree `tree` -/
  treeEq : trees[k]? = some tree
  /-- cell `c` carries `tree` and `ty.isByRef` -/
  cellEq : c = ⟨tree, ty.isByRef⟩

/-- Looking up in `paramCells` recovers the corresponding parameter type and label tree. -/
private theorem paramCells_getElem? {tys : List Ty} {trees : List LabelTree} {k : Nat} {c : Cell}
    (hc : (paramCells tys trees)[k]? = some c) : ∃ ty t, ParamCellHit tys trees k c ty t := by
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
        exact ⟨ty, t, ⟨rfl, rfl, hc.symm⟩⟩
      | succ k =>
        obtain ⟨ty', t', hit⟩ := ih (by simpa [paramCells] using hc)
        exact ⟨ty', t', ⟨by simpa using hit.tyEq, by simpa using hit.treeEq, hit.cellEq⟩⟩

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
      simp only [List.length_cons, Nat.succ.injEq] at len
      by_cases hbr : ty.isByRef <;> simpa [targetLens, targetCells, hbr] using ih len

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

/-- Target-cell branch of `entryLens_split`. This is proof-only evidence. -/
private structure EntryLensTargetHit (s : StartRelSite) (idx : Nat) (c : Cell) : Prop where
  /-- the flipped level lies in the target-cell region -/
  inTargets :
    (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 - idx <
      (targetCells s.tys s.trees).length
  /-- target cells hold no references -/
  noRef : c.ref = false
  /-- the target cell is tracked as fixed-length -/
  fixedLen :
    (targetLens
          s.tys)[(targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 -
          idx]? =
      some true
  /-- cell `idx` in the first entry store equals the target entry -/
  val₁Eq :
    (s.entry₁.params.reverse ++ s.entry₁.targets.reverse)[idx]? =
      s.entry₁.targets[(targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 -
          idx]?
  /-- cell `idx` in the second entry store equals the target entry -/
  val₂Eq :
    (s.entry₂.params.reverse ++ s.entry₂.targets.reverse)[idx]? =
      s.entry₂.targets[(targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 -
          idx]?

/-- Parameter-cell branch of `entryLens_split`. This is proof-only evidence. -/
private structure EntryLensParamHit (s : StartRelSite) (idx : Nat) (c : Cell) (k : Nat) : Prop where
  /-- parameter `k` is tracked as fixed-length -/
  fixedLen : (paramLens s.tys)[k]? = some true
  /-- parameter `k`'s by-ref flag matches `c.ref` -/
  byRefEq : s.tys[k]?.map Ty.isByRef = some c.ref
  /-- cell `idx` in the first entry store equals parameter `k` -/
  val₁Eq : (s.entry₁.params.reverse ++ s.entry₁.targets.reverse)[idx]? = s.entry₁.params[k]?
  /-- cell `idx` in the second entry store equals parameter `k` -/
  val₂Eq : (s.entry₂.params.reverse ++ s.entry₂.targets.reverse)[idx]? = s.entry₂.params[k]?

/-- Premises for `entryLens_split`. This is proof-only evidence. -/
private structure EntryLensSplitOk (s : StartRelSite) (idx : Nat) (c : Cell) : Prop where
  /-- parameter label tree count matches `s.tys.length` -/
  len : s.trees.length = s.tys.length
  /-- the first entry cells satisfy `EntryOk` -/
  ok₁ : EntryOk 0 s.tys s.trees s.args₁ s.entry₁
  /-- the second entry cells satisfy `EntryOk` -/
  ok₂ : EntryOk 0 s.tys s.trees s.args₂ s.entry₂
  /-- entry cell `idx` has label `c` -/
  cellEq : (LabelCheck.entryCells s.tys s.trees)[idx]? = some c
  /-- entry cell `idx` is tracked as fixed-length -/
  fixedLen : (LabelCheck.entryLens s.tys)[idx]? = some true

/-- A tracked entry cell at index `idx` is either a target cell or a parameter cell. -/
private theorem entryLens_split {s : StartRelSite} {idx : Nat} {c : Cell}
    (ok : EntryLensSplitOk s idx c) :
    EntryLensTargetHit s idx c ∨ ∃ k : Nat, EntryLensParamHit s idx c k := by
  have hc := ok.cellEq
  have hl := ok.fixedLen
  have len_t := targetLens_length ok.len
  have len_p : (paramLens s.tys).length = (paramCells s.tys s.trees).length := by
    simp [paramLens, paramCells, ok.len]
  rw [entryCells_eq, List.reverse_append] at hc
  rw [entryLens_eq, List.reverse_append] at hl
  have lt : idx < (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length := by
    have hlt := (List.getElem?_eq_some_iff.mp hc).1
    simp only [List.length_append, List.length_reverse] at hlt
    omega
  rw [getElem?_reverse_append _ _ lt] at hc
  rw [getElem?_reverse_append _ _
      (by omega : idx < (targetLens s.tys).length + (paramLens s.tys).length)] at hl
  have rev₁ :=
    getElem?_reverse_append s.entry₁.targets s.entry₁.params
      (by
        rw [ok.ok₁.targets, ok.ok₁.params]
        exact lt)
  have rev₂ :=
    getElem?_reverse_append s.entry₂.targets s.entry₂.params
      (by
        rw [ok.ok₂.targets, ok.ok₂.params]
        exact lt)
  simp only [len_t, len_p, ok.ok₁.targets, ok.ok₁.params, ok.ok₂.targets,
    ok.ok₂.params] at hl rev₁ rev₂
  by_cases hlt :
    (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 - idx <
      (targetCells s.tys s.trees).length
  · simp only [hlt, ite_true] at hc hl rev₁ rev₂
    have cref : c.ref = false := by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
      rfl
    exact .inl ⟨hlt, cref, hl, rev₁, rev₂⟩
  · simp only [hlt, ite_false] at hc hl rev₁ rev₂
    obtain ⟨ty, _, hit⟩ := paramCells_getElem? hc
    have hce := hit.cellEq
    subst hce
    exact .inr ⟨_, ⟨hl, Option.map_eq_some_iff.mpr ⟨ty, hit.tyEq, rfl⟩, rev₁, rev₂⟩⟩

/-- Passed-argument typing premises for `start_rel_lens`. This is proof-only evidence. -/
private structure StartRelFitsOk (s : StartRelSite) (width : Width) : Prop where
  /-- the first run's arguments fit `s.tys` at `width` -/
  fit₁ : TypeSound.Each (TypeSound.PassedFits · · width) s.tys s.args₁
  /-- the second run's arguments fit `s.tys` at `width` -/
  fit₂ : TypeSound.Each (TypeSound.PassedFits · · width) s.tys s.args₂

/-- Two runs' stores at entry are related with fixed-length tracking. -/
private theorem start_rel_lens {s : StartRelSite} {width : Width} (ok : StartRelOk s)
    (fits : StartRelFitsOk s width) :
    RelLens ⟨s.labels, LabelCheck.entryCells s.tys s.trees, LabelCheck.entryLens s.tys⟩
      ⟨s.entry₁.params.reverse ++ s.entry₁.targets.reverse, s.world₁, 0⟩
      ⟨s.entry₂.params.reverse ++ s.entry₂.targets.reverse, s.world₂, 0⟩ := by
  have rel := start_rel ok
  have er := entry_rel ok.len ok.agree ok.shape ok.free₁ ok.free₂ ok.entry₁Eq ok.entry₂Eq
  have el := entryLens_rel fits.fit₁ fits.fit₂ ok.entry₁Eq ok.entry₂Eq
  refine ⟨rel, ?_, ?_, ?_⟩
  · intro idx c es₁ es₂ hc hl nr g₁ g₂
    rcases entryLens_split ⟨ok.len, er.ok₁, er.ok₂, hc, hl⟩ with th | ⟨k, ph⟩
    · exact el.targetArr _ es₁ es₂ th.fixedLen (th.val₁Eq.symm.trans g₁) (th.val₂Eq.symm.trans g₂)
    · exact
        el.paramArr k es₁ es₂ ph.fixedLen (by simpa [nr] using ph.byRefEq) (ph.val₁Eq.symm.trans g₁)
          (ph.val₂Eq.symm.trans g₂)
  · intro idx c p₁ p₂ hc hl hr g₁ g₂
    rcases entryLens_split ⟨ok.len, er.ok₁, er.ok₂, hc, hl⟩ with th | ⟨k, ph⟩
    · have := th.noRef
      simp [hr] at this
    · exact
        el.paramRef k p₁ p₂ ph.fixedLen (by simpa [hr] using ph.byRefEq) (ph.val₁Eq.symm.trans g₁)
          (ph.val₂Eq.symm.trans g₂)
  · intro idx c p hc hl hr gor
    rcases entryLens_split ⟨ok.len, er.ok₁, er.ok₂, hc, hl⟩ with th | ⟨k, ph⟩
    · have := th.noRef
      simp [hr] at this
    · dsimp only at gor
      rw [ph.val₁Eq, ph.val₂Eq] at gor
      obtain ⟨j, rfl, hj⟩ := el.paramTgt k p ph.fixedLen (by simpa [hr] using ph.byRefEq) gor
      have len_t := targetLens_length ok.len
      have len_p : (paramLens s.tys).length = (paramCells s.tys s.trees).length := by
        simp [paramLens, paramCells, ok.len]
      have jlt : j < (targetCells s.tys s.trees).length := by
        rw [← len_t]
        exact (List.getElem?_eq_some_iff.mp hj).1
      refine
        ⟨by
          dsimp only
          rw [entryCells_eq, List.length_reverse, List.length_append]
          omega, rfl, ?_⟩
      dsimp only
      rw [entryCells_eq, List.length_reverse, List.length_append, entryLens_eq, List.reverse_append,
        getElem?_reverse_append _ _
          (by omega :
            (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 - (0 + j) <
              (targetLens s.tys).length + (paramLens s.tys).length)]
      simp only [len_t, len_p]
      rw [show
          (targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 -
              ((targetCells s.tys s.trees).length + (paramCells s.tys s.trees).length - 1 -
                (0 + j)) =
            j
          by omega]
      simp only [jlt, ↓reduceIte]
      exact hj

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
      simp only [br, Bool.false_eq_true, ite_false] at h₁ h₂
      simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
      exact
        finalValues_agree len'
          (fun j c v₁ v₂ hc =>
            same j c v₁ v₂
              (by
                rw [targetCells_byVal br]
                exact hc))
          h₁ h₂
    · have shift :
        ∀ j c v₁ v₂,
          (targetCells tys ts)[j]? = some c →
            st₁.cellAt (next + 1 + j) = some v₁ →
            st₂.cellAt (next + 1 + j) = some v₂ → ValAgree c.label v₁ v₂ :=
        fun j c v₁ v₂ hc h₁' h₂' =>
        same (j + 1) c v₁ v₂
          (by
            rw [targetCells_byRef br]
            simpa using hc)
          (by rwa [show next + (j + 1) = next + 1 + j by omega])
          (by rwa [show next + (j + 1) = next + 1 + j by omega])
      simp only [br, ite_true] at h₁ h₂
      cases ex : ty.isExclusive
      · simp only [ex, Bool.false_eq_true, ite_false] at h₁ h₂
        simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
        exact finalValues_agree len' shift h₁ h₂
      · simp only [ex, ite_true] at h₁ h₂
        simp only [exclusiveLabels, ex, ite_true]
        rcases hc₁ : st₁.cellAt next with _ | v₁ <;> simp only [hc₁] at h₁
        · cases h₁
        rcases hc₂ : st₂.cellAt next with _ | v₂ <;> simp only [hc₂] at h₂
        · cases h₂
        rcases hr₁ : finalValues st₁ tys (next + 1) with _ | fs₁ <;> simp only [hr₁] at h₁
        · cases h₁
        rcases hr₂ : finalValues st₂ tys (next + 1) with _ | fs₂ <;> simp only [hr₂] at h₂
        · cases h₂
        cases h₁
        cases h₂
        exact
          PublicAgree.cons
            (same 0 ⟨t, false⟩ v₁ v₂
              (by
                rw [targetCells_byRef br]
                rfl)
              (by simpa using hc₁) (by simpa using hc₂))
            (finalValues_agree len' shift hr₁ hr₂)
  | _ :: _, [], _, _, _, len, _, _, _ => by simp at len

/-- Function entry label environment for `Rel.cellAt_same`. This is data. -/
private structure EntryRelEnv where
  /-- the function-label map -/
  labels : Callee → Option FnLabels
  /-- the function parameter types -/
  tys : List Ty
  /-- the instantiated parameter label trees -/
  trees : List LabelTree

/-- Two related stores at entry agree on each target cell. -/
private theorem Rel.cellAt_same {e : EntryRelEnv} {st₁ st₂ : State}
    (rel : Rel ⟨e.labels, LabelCheck.entryCells e.tys e.trees⟩ st₁ st₂) {j : Nat} {c : Cell}
    (hc : (targetCells e.tys e.trees)[j]? = some c) :
    ∀ v₁ v₂, st₁.cellAt j = some v₁ → st₂.cellAt j = some v₂ → ValAgree c.label v₁ v₂ := by
  intro v₁ v₂ hv₁ hv₂
  have jlt := (List.getElem?_eq_some_iff.mp hc).1
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  rw [entryCells_eq, List.length_reverse, List.length_append] at l₁ l₂
  have jlt' : j < (targetCells e.tys e.trees).length + (paramCells e.tys e.trees).length := by omega
  simp only [State.cellAt, l₁, l₂, jlt', ↓reduceIte] at hv₁ hv₂
  have cref : c.ref = false := by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc)
    rfl
  refine (rel.same _ c ?_).2 cref v₁ v₂ hv₁ hv₂
  rw [entryCells_eq, List.reverse_append, getElem?_reverse_append _ _ (by omega)]
  have hidx :
    (targetCells e.tys e.trees).length + (paramCells e.tys e.trees).length - 1 -
        ((targetCells e.tys e.trees).length + (paramCells e.tys e.trees).length - 1 - j) =
      j := by
    omega
  simp only [hidx, jlt, ↓reduceIte]
  exact hc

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

/-- Agreement of two marshalled extern parameter lists where each exclusive parameter passes memory
of the same type and size and each public parameter crosses identically. This is a `Prop`. -/
private def ExclAgree : List Ty → List Bool → List ExternParam → List ExternParam → Prop
  | [], [], [], [] => True
  | ty :: tys, s :: ss, p :: ps, q :: qs => ExclParamAgree ty s p q ∧ ExclAgree tys ss ps qs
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
        r₁.rest = r₂.rest ∧ PublicAgree ((exclusiveLabels tys secret).map .leaf) r₁.finals r₂.finals
  | [], [], [], [], _, _, _, _, h₁, h₂ => by
    simp only [externFinals, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, rfl, by simp [exclusiveLabels]⟩
  | ty :: _, s :: _, p :: _, q :: _, _, _, _, ag, h₁, h₂ => by
    obtain ⟨head, rest⟩ := ag
    have e₁ : p.exclusive = ty.isExclusive := head.excl₁
    have e₂ : q.exclusive = ty.isExclusive := head.excl₂
    have passes : p.passes = q.passes := head.passesEq
    have len : p.bytes.length = q.bytes.length := head.bytesLenEq
    cases ex : ty.isExclusive
    · rw [ex] at e₁ e₂
      simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
      simp only [externFinals, e₁, e₂] at h₁ h₂
      cases hp : p.passes <;>
        · rw [hp] at h₁ passes
          rw [← passes] at h₂
          exact externFinals_agree rest h₁ h₂
    · rw [ex] at e₁ e₂
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (head.exclSome ex)
      have hqt : q.passes = some t := passes.symm.trans ht
      simp only [externFinals, e₁, e₂, ht, hqt] at h₁ h₂
      split at h₁ <;> try cases h₁
      rename_i _ _ hf₁ hl₁
      split at h₂ <;> try cases h₂
      rename_i _ _ hf₂ hl₂
      rw [len] at hl₁
      obtain ⟨r, agree⟩ := externFinals_agree rest hl₁ hl₂
      simp only [exclusiveLabels, ex, ite_true, List.map_cons]
      refine ⟨r, PublicAgree.cons ?_ agree⟩
      cases s
      · intro _
        have hpeq := head.publicEq rfl
        have hbeq : p.bytes = q.bytes := congrArg ExternParam.bytes hpeq
        rw [hbeq] at hf₁
        rw [hf₂, Option.some.injEq] at hf₁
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
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Ty.isExclusive]
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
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

/-- Inputs and marshalled outputs for two runs of `externParam`. This is data. -/
private structure ExternParamPair where
  /-- the target word width -/
  width : Width
  /-- the parameter type -/
  ty : Ty
  /-- the first run's passed value -/
  val₁ : Val
  /-- the second run's passed value -/
  val₂ : Val
  /-- the first run's marshalled extern parameter -/
  param₁ : ExternParam
  /-- the second run's marshalled extern parameter -/
  param₂ : ExternParam

/-- Two values of the same shape cross an extern call passing memory of the same type and size
because a reference's target type and a slice's element type and length determine the buffer
size. -/
private theorem externParam_agree {s : ExternParamPair}
    (shape :
      Inline.isSlice s.ty = true →
        ∀ e₁ e₂, s.val₁ = .agg e₁ → s.val₂ = .agg e₂ → e₁.length = e₂.length)
    (h₁ : externParam s.width s.ty s.val₁ = some s.param₁)
    (h₂ : externParam s.width s.ty s.val₂ = some s.param₂) :
    s.param₁.passes = s.param₂.passes ∧ s.param₁.bytes.length = s.param₂.bytes.length := by
  cases hty : s.ty with
  | scalar _ =>
    rw [hty] at h₁ h₂
    dsimp only [externParam] at h₁ h₂
    obtain ⟨_, -, hp₁⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨_, -, hp₂⟩ := Option.map_eq_some_iff.mp h₂
    rw [← hp₁, ← hp₂]
    exact ⟨rfl, rfl⟩
  | ref _ target =>
    rw [hty] at h₁ h₂
    dsimp only [externParam] at h₁ h₂
    obtain ⟨_, hb₁, hp₁⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨_, hb₂, hp₂⟩ := Option.map_eq_some_iff.mp h₂
    rw [← hp₁, ← hp₂]
    exact
      ⟨rfl, by
        rw [(Ty.encode_roundTrip s.width target s.val₁ _ hb₁).1,
          (Ty.encode_roundTrip s.width target s.val₂ _ hb₂).1]⟩
  | slice _ elem =>
    rw [hty] at h₁ h₂
    dsimp only [externParam] at h₁ h₂
    cases hv₁ : s.val₁ with
    | agg elems₁ =>
      cases hv₂ : s.val₂ with
      | agg elems₂ =>
        rw [hv₁] at h₁
        rw [hv₂] at h₂
        obtain ⟨_, hb₁, hp₁⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨_, hb₂, hp₂⟩ := Option.map_eq_some_iff.mp h₂
        have hsl : Inline.isSlice s.ty = true := by
          rw [hty]
          rfl
        have same := shape hsl elems₁ elems₂ hv₁ hv₂
        rw [← hp₁, ← hp₂]
        exact
          ⟨by simp [same], by
            rw [(Ty.encode_roundTrip s.width (.arr elem _) _ _ hb₁).1,
              (Ty.encode_roundTrip s.width (.arr elem _) _ _ hb₂).1, same]⟩
      | _ =>
        rw [hv₂] at h₂
        cases h₂
    | _ =>
      rw [hv₁] at h₁
      cases h₁
  | _ =>
    rw [hty] at h₁ h₂
    dsimp only [externParam] at h₁ h₂
    repeat' split at h₁
    all_goals repeat' split at h₂
    all_goals try simp only [reduceCtorEq] at h₁
    all_goals try simp only [reduceCtorEq] at h₂
    all_goals
      have hp₁ := Option.some.inj h₁
      have hp₂ := Option.some.inj h₂
      rw [← hp₁, ← hp₂]
      exact ⟨rfl, rfl⟩

/-- Two runs that agree on public arguments and slice lengths cross an extern call with matching
exclusive shapes and identical public parameters. -/
private theorem externParams_agree {width : Width} :
    ∀ {tys : List Ty} {secret : List Bool} {vs₁ vs₂ : List Val} {ps₁ ps₂ : List ExternParam},
      secret.length = tys.length →
        PublicAgree (secret.map .leaf) vs₁ vs₂ →
        ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ →
        externParams width tys vs₁ = some ps₁ →
        externParams width tys vs₂ = some ps₂ → ExclAgree tys secret ps₁ ps₂
  | [], [], [], [], _, _, _, _, _, h₁, h₂ => by
    simp only [externParams, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    trivial
  | ty :: _, s :: _, v₁ :: _, v₂ :: _, _, _, len, agree, shape, h₁, h₂ => by
    simp only [externParams] at h₁ h₂
    split at h₁ <;> try cases h₁
    rename_i p₁ _ hh₁ hl₁
    split at h₂ <;> try cases h₂
    rename_i p₂ _ hh₂ hl₂
    obtain ⟨ex₁, some₁⟩ := externParam_shape hh₁
    obtain ⟨passes, bytes⟩ :=
      externParam_agree (s := ⟨width, ty, v₁, v₂, p₁, p₂⟩)
        (fun sl _ _ g₁ g₂ => shape 0 _ _ (by simp [sl]) (by simpa using g₁) (by simpa using g₂)) hh₁
        hh₂
    refine
      ⟨⟨ex₁, (externParam_shape hh₂).1, fun e => some₁ (ex₁.trans e), passes, bytes, fun pub => ?_⟩,
        externParams_agree (by simpa using len) (PublicAgree.tail agree) (ShapeAgree.tail shape) hl₁
          hl₂⟩
    have hhead : ValAgree (.leaf s) v₁ v₂ := PublicAgree.head agree
    simp only [pub, ValAgree] at hhead
    rw [hhead trivial, hh₂, Option.some.injEq] at hh₁
    exact hh₁.symm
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
  | ty :: tys, _ :: _, h => by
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

/-- Unpacked intermediate results of a succeeding `Ctx.callExtern`. This is data. -/
private structure CallExternData where
  /-- the marshalled extern parameters -/
  params : List ExternParam
  /-- the decoded exclusive write-back finals and trailing bytes -/
  written : ExternFinals

/-- Evidence linking `CallExternData` to a succeeding `Ctx.callExtern`. This is proof-only
evidence. -/
private structure CallExternOk (s : TypeSound.ExternCallSite) (d : CallExternData) : Prop where
  /-- `externParams` produces `d.params` -/
  paramsEq : externParams s.ctx.width s.sig.params s.passed = some d.params
  /-- `externFinals` produces `d.written` -/
  finalsEq :
    externFinals s.ctx.width d.params (s.ctx.oracle s.world (externCall s.name d.params)).bytesOut =
      some d.written
  /-- `externResult` decodes `s.res.result` -/
  resultEq :
    externResult s.ctx.width s.sig.result (s.ctx.oracle s.world (externCall s.name d.params))
        d.written.rest =
      some s.res.result
  /-- `s.res.finals` equals `d.written.finals` -/
  outFinalsEq : s.res.finals = d.written.finals
  /-- `s.res.world` appends the recorded extern event -/
  worldEq :
    s.res.world =
      s.world ++ [⟨externCall s.name d.params, s.ctx.oracle s.world (externCall s.name d.params)⟩]

/-- A succeeding `Ctx.callExtern` decomposes into `CallExternData` and `CallExternOk`. -/
private theorem callExtern_some {s : TypeSound.ExternCallSite}
    (h : s.ctx.callExtern s.name s.sig s.passed s.world = some s.res) :
    ∃ d : CallExternData, CallExternOk s d := by
  unfold Ctx.callExtern at h
  cases hn : s.name <;> simp only [hn, Bool.true_or, Bool.false_or, ite_true, World.callExtern] at h
  case' syscall => split at h <;> try cases h
  all_goals
    cases hps : externParams s.ctx.width s.sig.params s.passed with
    | none => simp [hps] at h
    | some params =>
      simp only [hps] at h
      cases hfin :
        externFinals s.ctx.width params
          (s.ctx.oracle s.world (externCall s.name params)).bytesOut with
      | none =>
        have hfin' := hfin
        simp only [hn, externCall] at hfin'
        simp only [hfin'] at h
        cases h
      | some written =>
        have hfin' := hfin
        simp only [hn, externCall] at hfin'
        simp only [hfin'] at h
        cases hres :
          externResult s.ctx.width s.sig.result (s.ctx.oracle s.world (externCall s.name params))
            written.rest with
        | none =>
          have hres' := hres
          simp only [hn, externCall] at hres'
          simp only [hres'] at h
          cases h
        | some cell =>
          have hres' := hres
          simp only [hn, externCall] at hres'
          simp only [hres', Option.some.injEq] at h
          exact
            ⟨⟨params, written⟩,
              ⟨hps, hfin, by
                rw [← h]
                exact hres, by rw [← h], by
                rw [← h]
                simp [hn, externCall]⟩⟩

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
  obtain ⟨hfp, hfr⟩ := h2
  refine ⟨?_, ?_⟩
  · rw [hpt, List.map_map, List.map_map]
    refine List.map_congr_left fun l hl => ?_
    have hmem : SigLabelTree.leaf l ∈ own.paramTreesList := by
      rw [hpt]
      exact List.mem_map_of_mem hl
    have hfl := hfp (.leaf l) hmem
    simp only [SigLabelTree.fixed, List.isEmpty_iff] at hfl
    simp [SigLabelTree.at, SigLabel.at, hfl]
  · rw [hrt] at hfr ⊢
    simp only [SigLabelTree.fixed, List.isEmpty_iff] at hfr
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

/-- Data for proving public call agreement across two extern call runs. This is data. -/
private structure ExternPublicCallSite where
  /-- the function-label map -/
  labels : Callee → Option FnLabels
  /-- the extern callee name -/
  name : ExternName
  /-- the extern signature -/
  sig : Sig
  /-- the target word width -/
  width : Width
  /-- the extern's declared label summary -/
  own : FnLabels
  /-- the first run's passed arguments -/
  args₁ : List Val
  /-- the second run's passed arguments -/
  args₂ : List Val
  /-- the first run's marshalled extern parameters -/
  params₁ : List ExternParam
  /-- the second run's marshalled extern parameters -/
  params₂ : List ExternParam

/-- Premises for `extern_publicCall_eq`. This is proof-only evidence. -/
private structure ExternPublicCallOk (s : ExternPublicCallSite) : Prop where
  /-- `s.labels` maps `s.name` to `s.own` -/
  labelEq : s.labels (calleeOf s.name) = some s.own
  /-- arguments agree at the flat parameter labels -/
  pub : PublicAgree ((s.own.params.map (·.secret)).map .leaf) s.args₁ s.args₂
  /-- flat parameter label count matches `s.sig.params.length` -/
  plen : (s.own.params.map (·.secret)).length = s.sig.params.length
  /-- `externParams` produces `s.params₁` -/
  params₁Eq : externParams s.width s.sig.params s.args₁ = some s.params₁
  /-- `externParams` produces `s.params₂` -/
  params₂Eq : externParams s.width s.sig.params s.args₂ = some s.params₂

/-- Two runs of an extern call with agreeing public arguments record the same public call. -/
private theorem extern_publicCall_eq {s : ExternPublicCallSite} (ok : ExternPublicCallOk s) :
    publicCall s.labels (externCall s.name s.params₁) =
      publicCall s.labels (externCall s.name s.params₂) := by
  simp only [publicCall, externCall, ok.labelEq]
  split
  · rfl
  · rename_i none
    have len₁ := (externParams_shape ok.params₁Eq).1
    have hpEq : s.args₁ = s.args₂ :=
      eq_of_public ok.pub (by rw [len₁, ok.plen]) (by simpa [List.any_map] using none)
    have hps₁ := ok.params₁Eq
    have hps₂ := ok.params₂Eq
    rw [← hpEq, hps₁, Option.some.injEq] at hps₂
    rw [hps₂]

/-- Secret-result extern calls produce trivially agreeing finals of matching length. -/
private theorem extern_secret_finals_agree {sig : Sig} {own : FnLabels} {d₁ d₂ : CallExternData}
    (lenEq : d₁.written.finals.length = d₂.written.finals.length) :
    PublicAgree ((exclusiveLabels sig.params (own.params.map fun p => p.secret || true)).map .leaf)
      d₁.written.finals d₂.written.finals := by
  refine ⟨lenEq, fun k t hk v₁ v₂ _ _ => ?_⟩
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hk)
  have hmem := mem_exclusiveLabels ht'
  simp only [List.mem_map, Bool.or_true] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  exact ValAgree.of_allSecret rfl

/-- Premises for `extern_world_trace_eq`. This is proof-only evidence. -/
private structure ExternWorldTraceOk (labels : Callee → Option FnLabels)
    (s₁ s₂ : TypeSound.ExternCallSite) (d₁ d₂ : CallExternData) : Prop where
  /-- both sites invoke the same extern callee -/
  sameName : s₁.name = s₂.name
  /-- the starting worlds have equal public traces -/
  trace : publicTrace labels s₁.world = publicTrace labels s₂.world
  /-- the recorded extern calls have equal public projections -/
  pcall :
    publicCall labels (externCall s₁.name d₁.params) =
      publicCall labels (externCall s₂.name d₂.params)
  /-- when the extern answer is public, both oracles return the same answer -/
  answer :
    answerPublic labels s₁.name = true →
      s₁.ctx.oracle s₁.world (externCall s₁.name d₁.params) =
        s₂.ctx.oracle s₂.world (externCall s₂.name d₂.params)

/-- Two runs of an extern call with equal public calls and agreeing worlds emit equal public
traces after appending their events. -/
private theorem extern_world_trace_eq {s₁ s₂ : TypeSound.ExternCallSite} {d₁ d₂ : CallExternData}
    {labels : Callee → Option FnLabels} (ok₁ : CallExternOk s₁ d₁) (ok₂ : CallExternOk s₂ d₂)
    (ok : ExternWorldTraceOk labels s₁ s₂ d₁ d₂) :
    publicTrace labels s₁.res.world = publicTrace labels s₂.res.world := by
  have trace := ok.trace
  have hw₁ := ok₁.worldEq
  have hw₂ := ok₂.worldEq
  simp only [publicTrace, hw₁, hw₂, List.map_append] at trace ⊢
  rw [trace]
  have hn₁ : (externCall s₁.name d₁.params).name = s₁.name := rfl
  have hn₂ : (externCall s₂.name d₂.params).name = s₁.name := by simp [externCall, ok.sameName]
  by_cases hc : answerPublic labels s₁.name = true <;>
    simp [publicEvent, ok.pcall, hn₁, hn₂, hc, ok.answer]

/-- An extern call noninterferes for the labels the check gives it. Its public events are equal,
because the call shows its words and bytes only when every parameter is public, and its answer,
which the oracles agree on, only when its result is public. When the result is public both runs
get the same answer, and lay it over exclusive parameters of the same sizes, since a slice's
length is public, so they read the same result and the same final value of each public exclusive
parameter. -/
public theorem externs_noninterfere (width : Width) (labels : Callee → Option FnLabels) :
    ExternsNoninterfere width labels := by
  intro name sig own inst hown fixed len slices o₁ o₂ a₁ a₂ w₁ w₂ r₁ r₂ agree trace pub shape _ _ m₁
    m₂
  obtain ⟨hp, hr⟩ := extern_fixed_trees (inst := inst) fixed
  obtain ⟨d₁, ok₁⟩ := callExtern_some (s := ⟨⟨width, default, o₁⟩, name, sig, a₁, w₁, r₁⟩) m₁
  obtain ⟨d₂, ok₂⟩ := callExtern_some (s := ⟨⟨width, default, o₂⟩, name, sig, a₂, w₂, r₂⟩) m₂
  obtain ⟨_, ex₁, passes₁⟩ := externParams_shape ok₁.paramsEq
  obtain ⟨-, ex₂, passes₂⟩ := externParams_shape ok₂.paramsEq
  simp only [callLabels] at pub shape ⊢
  rw [hp] at pub
  replace shape := ShapeAgree.congr (slicesFit_iff slices) shape
  have plen : (own.params.map (·.secret)).length = sig.params.length := by
    have hlen := congrArg List.length hp
    simp [len] at hlen
    simpa using hlen.symm
  have pcall :
    publicCall labels (externCall name d₁.params) = publicCall labels (externCall name d₂.params) :=
    extern_publicCall_eq (s := ⟨labels, name, sig, width, own, a₁, a₂, d₁.params, d₂.params⟩)
      ⟨hown, pub, plen, ok₁.paramsEq, ok₂.paramsEq⟩
  have answer :
    answerPublic labels name = true →
      o₁ w₁ (externCall name d₁.params) = o₂ w₂ (externCall name d₂.params) :=
    agree w₁ w₂ _ _ trace pcall
  have same :
    own.result.secret = false →
      d₁.written.rest = d₂.written.rest ∧
        PublicAgree ((exclusiveLabels sig.params (own.params.map (·.secret))).map .leaf)
          d₁.written.finals d₂.written.finals ∧
        o₁ w₁ (externCall name d₁.params) = o₂ w₂ (externCall name d₂.params) :=
    fun quiet => by
    have hsame := answer (by simp [answerPublic, hown, quiet])
    have hw₁ := ok₁.finalsEq
    dsimp only at hw₁
    rw [hsame] at hw₁
    have ag :=
      externFinals_agree (externParams_agree plen pub shape ok₁.paramsEq ok₂.paramsEq) hw₁
        ok₂.finalsEq
    exact ⟨ag.1, ag.2, hsame⟩
  refine ⟨extern_world_trace_eq ok₁ ok₂ ⟨rfl, trace, pcall, answer⟩, ?_, ?_⟩
  · rw [hr]
    cases r : own.result.secret
    · obtain ⟨rest, -, hsame⟩ := same r
      have hres₁ := ok₁.resultEq
      have hres₂ := ok₂.resultEq
      dsimp only at hres₁ hres₂
      rw [hsame, rest, hres₂, Option.some.injEq] at hres₁
      simp [ValAgree, hres₁]
    · exact ValAgree.of_allSecret rfl
  · have hf₁ : r₁.finals = d₁.written.finals := ok₁.outFinalsEq
    have hf₂ : r₂.finals = d₂.written.finals := ok₂.outFinalsEq
    rw [hf₁, hf₂, extern_final_labels hp hr]
    cases r : own.result.secret
    · simpa using (same r).2.1
    · refine extern_secret_finals_agree ?_
      rw [externFinals_length passes₁ ok₁.finalsEq, externFinals_length passes₂ ok₂.finalsEq]
      exact congrArg (List.count true) (ex₁.trans ex₂.symm)

/-! ## Functions -/

/-- Unpacked intermediate results of a succeeding `Fn.meaning`. This is data. -/
private structure FnMeaningData where
  /-- the initial entry cells -/
  entry : EntryCells
  /-- the body evaluation outcome -/
  out : Outcome
  /-- the final values read back from exclusive target cells -/
  finals : List Val

/-- Evidence linking `FnMeaningData` to `f.meaning ctx args world = some res`. This is proof-only
evidence. -/
private structure FnMeaningOk (ctx : Ctx) (f : Fn) (args : List Val) (world : World)
    (res : CallResult) (d : FnMeaningData) : Prop where
  /-- `entryCells` builds `d.entry` -/
  entryEq : entryCells f.sig.params args 0 = some d.entry
  /-- `f.body` evaluates to `d.out` -/
  bodyEq :
    f.body.eval ctx ⟨d.entry.params.reverse ++ d.entry.targets.reverse, world, 0⟩ = some d.out
  /-- `finalValues` reads `d.finals` from `d.out.state` -/
  finalsEq : finalValues d.out.state f.sig.params 0 = some d.finals
  /-- `d.out.signal.result` equals `some res.result` -/
  resultEq : d.out.signal.result = some res.result
  /-- `d.finals` equals `res.finals` -/
  outFinalsEq : d.finals = res.finals
  /-- `d.out.state.world` equals `res.world` -/
  worldEq : d.out.state.world = res.world

/-- A succeeding `Fn.meaning` decomposes into `FnMeaningData` and `FnMeaningOk`. -/
private theorem fn_meaning_some {ctx : Ctx} {f : Fn} {args : List Val} {world : World}
    {res : CallResult} (h : f.meaning ctx args world = some res) :
    ∃ d : FnMeaningData, FnMeaningOk ctx f args world res d := by
  simp only [Fn.meaning] at h
  repeat' split at h
  all_goals cases h
  exact ⟨⟨_, _, _⟩, ⟨‹_›, ‹_›, ‹_›, ‹_›, rfl, rfl⟩⟩

/-- Function and checked label environment for `noninterferes_of_externs`. This is data. -/
private structure FnNonintTarget where
  /-- the function-label map -/
  labels : Callee → Option FnLabels
  /-- the oracle-indexed function environment -/
  env : Oracle → Env
  /-- the Core function under verification -/
  fn : Fn
  /-- the function's declared label summary -/
  own : FnLabels

/-- Every visit of a checked function body satisfies both `Typed` and `VisitRun`. -/
private theorem fn_body_visits_ok {t : FnNonintTarget} (prem : Premises t.labels t.env t.fn t.own)
    (o : Oracle) {e : TypeSound.FnEntry} (fit : Each PassedFits t.fn.sig.params e.passed)
    (he : Core.entryCells t.fn.sig.params e.passed 0 = some e.entry) :
    (∀
        x ∈
          Borrow.NoAlias.visits ⟨.w64, t.env o, o⟩ t.fn.body
            ⟨e.entry.params.reverse ++ e.entry.targets.reverse, e.world, 0⟩,
        TypeSound.Typed ⟨.w64, t.env o, o⟩ x) ∧
      (∀
        x ∈
          Borrow.NoAlias.visits ⟨.w64, t.env o, o⟩ t.fn.body
            ⟨e.entry.params.reverse ++ e.entry.targets.reverse, e.world, 0⟩,
        VisitRun ⟨.w64, t.env o, o⟩ x) := by
  have hprem : TypeSound.FnPremises ⟨.w64, t.env o, o⟩ t.fn :=
    ⟨prem.checked, prem.borrowed, fun sym sig m => prem.fits sym sig m o, fun sym _ =>
      prem.envOk.refFree sym o⟩
  obtain ⟨tyB, ready⟩ := TypeSound.fn_entry_run (e := e) hprem fit he
  exact
    ⟨by
      simpa only [Borrow.NoAlias.fnVisits, he] using
        TypeSound.fn_typed hprem (world := e.world) fit,
      visits_run ⟨.w64, t.env o, o⟩ t.fn.body _ _ tyB ready.bodyRun ready.bodyTyped⟩

/-- Data for deriving return-value agreement from `lockLens` and `FnAtOk`. This is data. -/
private structure FnResultSite where
  /-- the label-check environment of the function body -/
  ce : CheckEnv
  /-- the function body expression -/
  body : Exp
  /-- the body check output -/
  out : Out
  /-- the first run's body signal -/
  sig₁ : Signal
  /-- the second run's body signal -/
  sig₂ : Signal
  /-- the first run's returned value -/
  val₁ : Val
  /-- the second run's returned value -/
  val₂ : Val

/-- Premises for `fn_result_agree`. This is proof-only evidence. -/
private structure FnResultOk (s : FnResultSite) : Prop where
  /-- the function body passes `checkMode` -/
  bodyOk : checkMode s.ce.scope s.ce.cells s.ce.mode s.ce.pc s.body = .ok s.out
  /-- the body output label flows to the declared result label -/
  flows : LabelTree.le s.out.tree s.ce.scope.result = true
  /-- non-exiting signals agree under `Agree` -/
  agree : s.out.exit = false → Agree s.ce.scope s.out.tree s.sig₁ s.sig₂
  /-- `s.sig₁` returns `s.val₁` -/
  res₁ : s.sig₁.result = some s.val₁
  /-- `s.sig₂` returns `s.val₂` -/
  res₂ : s.sig₂.result = some s.val₂

/-- Return values of two checked function runs agree at the function's declared result label. -/
private theorem fn_result_agree {s : FnResultSite} (ok : FnResultOk s) :
    ValAgree s.ce.scope.result s.val₁ s.val₂ := by
  cases hsec : s.ce.scope.result.allSecret
  · have quiet : s.out.exit = false := by
      cases ex : s.out.exit
      · rfl
      · exfalso
        have hres := exit_result ok.bodyOk ex
        simp_all
    have ag := ok.agree quiet
    have hr₁ := ok.res₁
    have hr₂ := ok.res₂
    cases hs₁ : s.sig₁ <;> cases hs₂ : s.sig₂ <;>
      simp only [Signal.result, Agree, hs₁, hs₂, Option.some.injEq] at hr₁ hr₂ ag
    all_goals try contradiction
    · subst hr₁ hr₂
      exact ValAgree.mono ok.flows ag
    · subst hr₁ hr₂
      exact ag
  · exact ValAgree.of_allSecret hsec

/-- A function that Core's label check, type check and borrow check accept at labels `t.own`
noninterferes at every instantiation of its label variables, when every extern call noninterferes
for the labels the check gives it. This is `Millipede.LabelSound.Statement` under the hypothesis
`ExternsNoninterfere`. -/
private theorem noninterferes_of_externs (t : FnNonintTarget)
    (prem : Premises t.labels t.env t.fn t.own) (ext : ExternsNoninterfere .w64 t.labels)
    (inst : Nat → Bool) :
    Noninterferes t.labels t.fn.sig.params (t.own.at inst)
      (fun o => t.fn.meaning ⟨.w64, t.env o, o⟩) := by
  have ok := prem.labelled
  dsimp only [fnOk] at ok
  split at ok
  · cases ok
  rename_i closed
  have hat :=
    forM_ok ok ((List.range t.own.vars).map inst)
      (by simpa using mem_instantiations ((List.range t.own.vars).map inst))
  rw [FnLabels.at_congr (j := fun v => ((List.range t.own.vars).map inst).getD v false)
      (by simpa using closed) (fun v hv => by simp [hv])]
  obtain ⟨out, atOk⟩ := fnAt_ok hat
  generalize (fun v => ((List.range t.own.vars).map inst).getD v false) = inst' at atOk ⊢
  intro o₁ o₂ args₁ args₂ w₁ w₂ r₁ r₂ agree trace pub shape fit₁ fit₂ m₁ m₂
  have free₁ : ∀ v ∈ args₁, refFree v = true := fit₁.mem fun _ _ fits => fits.refFree
  have free₂ : ∀ v ∈ args₂, refFree v = true := fit₂.mem fun _ _ fits => fits.refFree
  obtain ⟨d₁, mk₁⟩ := fn_meaning_some m₁
  obtain ⟨d₂, mk₂⟩ := fn_meaning_some m₂
  have vis₁ := fn_body_visits_ok prem o₁ (e := ⟨args₁, w₁, d₁.entry⟩) fit₁ mk₁.entryEq
  have vis₂ := fn_body_visits_ok prem o₂ (e := ⟨args₂, w₂, d₂.entry⟩) fit₂ mk₂.entryEq
  let paramTrees := t.own.paramTreesList.map (·.at inst')
  have len : paramTrees.length = t.fn.sig.params.length := by simpa [paramTrees] using atOk.paramLen
  have srel :=
    start_rel_lens (s :=
      ⟨t.labels, t.fn.sig.params, paramTrees, args₁, args₂, d₁.entry, d₂.entry, w₁, w₂⟩)
      ⟨len, by simpa [FnLabels.at, paramTrees] using pub,
        ShapeAgree.congr (slicesFit_iff atOk.slicesOk) shape, free₁, free₂, mk₁.entryEq,
        mk₂.entryEq, trace⟩
      ⟨fit₁, fit₂⟩
  have lk :=
    lockLens (s :=
      ⟨⟨⟨t.labels, t.own.resTree.at inst'⟩, t.env, .w64, o₁, o₂⟩, t.fn.body,
        LabelCheck.entryCells t.fn.sig.params paramTrees, out,
        ⟨d₁.entry.params.reverse ++ d₁.entry.targets.reverse, w₁, 0⟩,
        ⟨d₂.entry.params.reverse ++ d₂.entry.targets.reverse, w₂, 0⟩, d₁.out, d₂.out⟩)
      (lens := LabelCheck.entryLens t.fn.sig.params)
      ⟨prem.envOk, ext, agree, vis₁.1, vis₂.1, fun sym sig member own' inst'' hown =>
        prem.callees sym sig member own' hown inst'', mk₁.bodyEq, mk₂.bodyEq⟩
      ⟨atOk.bodyOk, srel, vis₁.2, vis₂.2⟩
  refine
    ⟨by
      rw [← mk₁.worldEq, ← mk₂.worldEq]
      exact lk.1.rel.world,
      fn_result_agree (s :=
        ⟨⟨⟨t.labels, t.own.resTree.at inst'⟩, LabelCheck.entryCells t.fn.sig.params paramTrees,
            some (LabelCheck.entryLens t.fn.sig.params), false⟩,
          t.fn.body, out, d₁.out.signal, d₂.out.signal, r₁.result, r₂.result⟩)
        ⟨atOk.bodyOk, atOk.resultFlows, lk.2, mk₁.resultEq, mk₂.resultEq⟩,
      ?_⟩
  show PublicAgree (t.own.finalTreesList.map (·.at inst')) r₁.finals r₂.finals
  rw [atOk.finalsEq, exclusiveLabels_map, ← mk₁.outFinalsEq, ← mk₂.outFinalsEq]
  exact
    finalValues_agree len
      (fun j c v₁ v₂ hc => by
        rw [Nat.zero_add]
        exact lk.1.rel.cellAt_same (e := ⟨t.labels, t.fn.sig.params, _⟩) hc v₁ v₂)
      mk₁.finalsEq mk₂.finalsEq

/-- Core's label check is sound because every function accepted by the label, type, and borrow
checks noninterferes at every instantiation of its label variables under `Premises`. -/
private theorem statement : Statement := fun labels env f own prem inst =>
  noninterferes_of_externs ⟨labels, env, f, own⟩ prem (externs_noninterfere .w64 labels) inst

end Millipede.LabelSound
