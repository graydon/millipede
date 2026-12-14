module

public import Millipede.Compile.LabelSoundLock
public import Millipede.Core.LayoutProofs

/-!
# Functions the label check accepts noninterfere

`statement` proves `Millipede.LabelSound.Statement`: every function Core's label check accepts
noninterferes at every instantiation of its label variables. `externs_noninterfere` proves that
each extern call noninterferes for the labels the check gives it. The call shows its words and
bytes only when every parameter is public, and its answer only when its result is public. The
answer's bytes are split over the exclusive parameters at offsets that their sizes and lengths
set, which are public, so each public final value is read at the same offset in both answers.
`noninterferes_of_externs` proves the guarantee for a function from that fact.

The proof for a function reads, from the check of the function at an instantiation that agrees
with the given one on its label variables, the check of the body on the store at entry. The two
runs' stores at entry are related, since their public arguments are equal and their slice
parameters' arrays have equal lengths, and `lock` relates the stores and signals at the end. A
public result means that the body never leaves early under a secret program counter, so both runs
give the same result, and the final values of the public exclusive parameters are read from
public cells, which are equal.
-/

@[expose] public section

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree)

/-! ## Instantiations -/

theorem forM_ok {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hx => by simp at hx
  | y :: ys, h, x, hx => by
    obtain ⟨u, hu, h⟩ := ok_of_bind h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · exact forM_ok h x hx

theorem mem_instantiations : ∀ (l : List Bool), l ∈ instantiations l.length
  | [] => by simp [instantiations]
  | b :: l => by
    simp only [instantiations, List.length_cons, List.mem_flatMap]
    exact ⟨l, mem_instantiations l, by cases b <;> simp⟩

theorem any_congr {xs : List Nat} {i j : Nat → Bool} (h : ∀ v ∈ xs, i v = j v) :
    xs.any i = xs.any j := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.any_cons, h x (by simp), ih fun v hv => h v (by simp [hv])]

/-- A function's labels name only its own label variables, so they are the same at two
instantiations that agree on those. -/
theorem FnLabels.at_congr {own : FnLabels} {i j : Nat → Bool} (closed : own.closed = true)
    (h : ∀ v < own.vars, i v = j v) : own.at i = own.at j := by
  have each : ∀ l ∈ own.result :: own.params ++ own.finals, l.at i = l.at j := fun l hl => by
    have below := List.all_eq_true.mp closed l hl
    simp only [SigLabel.at]
    rw [any_congr fun v hv => h v (by simpa using List.all_eq_true.mp below v hv)]
  simp only [FnLabels.at, CallLabels.mk.injEq]
  exact ⟨List.map_congr_left fun l hl => each l (by simp [hl]),
    List.map_congr_left fun l hl => each l (by simp [hl]), each _ (by simp), trivial⟩

theorem fnAt_ok {labels : Callee → Option FnLabels} {f : Fn} {own : FnLabels} {inst : Nat → Bool}
    (h : fnAt labels f own inst = .ok ()) :
    own.params.length = f.sig.params.length ∧ own.finals = exclusiveLabels f.sig.params own.params ∧
      slicesFit own.slices f.sig.params = true ∧ ∃ out, check ⟨labels, own.result.at inst⟩
          (LabelCheck.entryCells f.sig.params (own.params.map (·.at inst))) false f.body = .ok out ∧
        (out.value = true → own.result.at inst = true) := by
  simp only [fnAt] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨out, ho, h⟩ := ok_of_bind h
  split at h
  · cases h
  exact ⟨by simp_all, by simp_all, by simp_all, out, ho, fun e => by simp_all⟩

/-! ## The store at entry -/

/-- The labels of a function's target cells, oldest first. -/
def targetCells (tys : List Ty) (secret : List Bool) : List Cell :=
  ((tys.zip secret).filter (·.1.isByRef)).map fun pair => ⟨pair.2, false, Inline.isSlice pair.1⟩

/-- The labels of a function's parameter cells, oldest first. -/
def paramCells (tys : List Ty) (secret : List Bool) : List Cell :=
  (tys.zip secret).map fun pair => ⟨pair.2, pair.1.isByRef, Inline.isSlice pair.1⟩

theorem entryCells_eq (tys : List Ty) (secret : List Bool) :
    LabelCheck.entryCells tys secret = (targetCells tys secret ++ paramCells tys secret).reverse := by
  simp [LabelCheck.entryCells, targetCells, paramCells]

theorem targetCells_byRef {ty : Ty} {tys : List Ty} {s : Bool} {ss : List Bool}
    (h : ty.isByRef = true) :
    targetCells (ty :: tys) (s :: ss) = ⟨s, false, Inline.isSlice ty⟩ :: targetCells tys ss := by
  simp [targetCells, h]

theorem targetCells_byVal {ty : Ty} {tys : List Ty} {s : Bool} {ss : List Bool}
    (h : ty.isByRef = false) : targetCells (ty :: tys) (s :: ss) = targetCells tys ss := by
  simp [targetCells, h]

/-- What the entry cells of one run hold, the target cells numbered from level `next`: a parameter
that holds no reference holds an argument, and a reference or slice parameter points at its own
target cell, which has its label. A reference parameter holds a reference, and a slice parameter
a slice of all of its target cell's array. This is a `Prop`. -/
structure EntryOk (next : Nat) (tys : List Ty) (secret : List Bool) (vals : List Val)
    (e : EntryCells) : Prop where
  /-- one target cell for each reference or slice parameter -/
  targets : e.targets.length = (targetCells tys secret).length
  /-- each target cell holds an argument -/
  target : ∀ v ∈ e.targets, v ∈ vals
  /-- one cell for each parameter -/
  params : e.params.length = (paramCells tys secret).length
  /-- what each parameter cell holds -/
  param : ∀ (k : Nat) (c : Cell) (v : Val), (paramCells tys secret)[k]? = some c →
    e.params[k]? = some v → (c.ref = false → v ∈ vals) ∧
      (c.ref = true → ∃ j, v.target = some ⟨next + j, []⟩ ∧
        (targetCells tys secret)[j]? = some ⟨c.secret, false, c.fixed⟩ ∧
        (c.fixed = false → v = .ref ⟨next + j, []⟩) ∧
        (c.fixed = true → ∃ elems, v = .slice ⟨next + j, []⟩ 0 elems.length ∧
          e.targets[j]? = some (.agg elems)))

theorem EntryOk.byRef {next : Nat} {tys : List Ty} {ss : List Bool} {vals : List Val}
    {e : EntryCells} {ty : Ty} {s : Bool} {v p : Val} (ok : EntryOk (next + 1) tys ss vals e)
    (byRef : ty.isByRef = true) (points : p.target = some ⟨next, []⟩)
    (ref : Inline.isSlice ty = false → p = .ref ⟨next, []⟩)
    (slice : Inline.isSlice ty = true → ∃ elems, v = .agg elems ∧ p = .slice ⟨next, []⟩ 0 elems.length) :
    EntryOk next (ty :: tys) (s :: ss) (v :: vals) ⟨p :: e.params, v :: e.targets⟩ := by
  refine ⟨by rw [targetCells_byRef byRef]; simp [ok.targets],
    fun w hw => (List.mem_cons.mp hw).elim (· ▸ List.mem_cons_self ..)
      fun hw => List.mem_cons_of_mem _ (ok.target w hw),
    by have := ok.params; simp [paramCells] at this ⊢; omega, fun k c w hc hw => ?_⟩
  rw [targetCells_byRef byRef]
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw
    subst hc hw
    refine ⟨by simp [byRef], fun _ => ⟨0, points, rfl, fun f => ref f, fun f => ?_⟩⟩
    obtain ⟨elems, rfl, rfl⟩ := slice f
    exact ⟨elems, rfl, rfl⟩
  | succ k =>
    obtain ⟨byVal, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw)
    refine ⟨fun r => List.mem_cons_of_mem _ (byVal r), fun r => ?_⟩
    obtain ⟨j, t, hj, isRef, isSlice⟩ := ref r
    have shift : next + 1 + j = next + (j + 1) := by omega
    refine ⟨j + 1, by rw [t, shift], by simpa using hj, fun f => by rw [isRef f, shift],
      fun f => ?_⟩
    obtain ⟨elems, hv, ht⟩ := isSlice f
    exact ⟨elems, by rw [hv, shift], by simpa using ht⟩

theorem EntryOk.byVal {next : Nat} {tys : List Ty} {ss : List Bool} {vals : List Val}
    {e : EntryCells} {ty : Ty} {s : Bool} {v : Val} (ok : EntryOk next tys ss vals e)
    (byVal : ty.isByRef = false) :
    EntryOk next (ty :: tys) (s :: ss) (v :: vals) ⟨v :: e.params, e.targets⟩ := by
  refine ⟨by rw [targetCells_byVal byVal]; exact ok.targets,
    fun w hw => List.mem_cons_of_mem _ (ok.target w hw),
    by have := ok.params; simp [paramCells] at this ⊢; omega, fun k c w hc hw => ?_⟩
  rw [targetCells_byVal byVal]
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw
    subst hc hw
    exact ⟨fun _ => List.mem_cons_self .., by simp [byVal]⟩
  | succ k =>
    obtain ⟨byVal, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw)
    exact ⟨fun r => List.mem_cons_of_mem _ (byVal r), ref⟩

theorem same_cons {cs : List Cell} {xs ys : List Val} {c₀ : Cell} {a b : Val}
    (h₀ : c₀.seen = true → a = b)
    (h : ∀ (j : Nat) (c : Cell), cs[j]? = some c → c.seen = true → xs[j]? = ys[j]?) :
    ∀ (j : Nat) (c : Cell), (c₀ :: cs)[j]? = some c → c.seen = true →
      (a :: xs)[j]? = (b :: ys)[j]?
  | 0, c, hc, pub => by simp at hc; subst hc; simp [h₀ pub]
  | j + 1, c, hc, pub => by simpa using h j c (by simpa using hc) pub

theorem PublicAgree.cons {l : Bool} {ls : List Bool} {v₁ v₂ : Val} {vs₁ vs₂ : List Val}
    (head : l = false → v₁ = v₂) (tail : PublicAgree ls vs₁ vs₂) :
    PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂) :=
  ⟨by simp [tail.1], fun k hk => by
    cases k with
    | zero => simp_all
    | succ k => simpa using tail.2 k (by simpa using hk)⟩

theorem ShapeAgree.tail {b : Bool} {bs : List Bool} {v₁ v₂ : Val} {vs₁ vs₂ : List Val}
    (h : ShapeAgree (b :: bs) (v₁ :: vs₁) (v₂ :: vs₂)) : ShapeAgree bs vs₁ vs₂ :=
  fun k e₁ e₂ hk h₁ h₂ => h (k + 1) e₁ e₂ (by simpa using hk) (by simpa using h₁) (by simpa using h₂)

/-- What `Core.entryCells` puts in the cell of a reference or slice parameter whose target cell is
at level `next`. -/
def entryParam (ty : Ty) (next : Nat) (v : Val) : Val :=
  match ty, v with
  | .slice _ _, .agg elems => .slice ⟨next, []⟩ 0 elems.length
  | _, _ => .ref ⟨next, []⟩

theorem entryParam_target (ty : Ty) (next : Nat) (v : Val) :
    (entryParam ty next v).target = some ⟨next, []⟩ := by
  unfold entryParam; split <;> rfl

theorem entryParam_ref {ty : Ty} {next : Nat} {v : Val} (h : Inline.isSlice ty = false) :
    entryParam ty next v = .ref ⟨next, []⟩ := by
  unfold entryParam; split <;> simp_all [Inline.isSlice]

theorem entryCells_cons {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {next : Nat}
    {e : EntryCells} (h : Core.entryCells (ty :: tys) (v :: vs) next = some e) :
    (ty.isByRef = true ∧ (Inline.isSlice ty = true → ∃ elems, v = .agg elems) ∧
      ∃ l, Core.entryCells tys vs (next + 1) = some l ∧
      e = ⟨entryParam ty next v :: l.params, v :: l.targets⟩) ∨
    (ty.isByRef = false ∧ ∃ l, Core.entryCells tys vs next = some l ∧
      e = ⟨v :: l.params, l.targets⟩) := by
  simp only [Core.entryCells] at h
  split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h <;> obtain ⟨l, hl, rfl⟩ := h
  · exact .inl ⟨rfl, nofun, l, hl, rfl⟩
  · exact .inl ⟨rfl, fun _ => ⟨_, rfl⟩, l, hl, rfl⟩
  · exact .inr ⟨by cases ty <;> simp_all [Ty.isByRef], l, hl, rfl⟩

/-- **Two runs' entry cells**: the entry cells of two runs whose arguments agree on the public
parameters and on the lengths of the slices hold what `EntryOk` says, and agree on the cells both
runs see. -/
theorem entry_rel {tys : List Ty} : ∀ {secret : List Bool} {vals₁ vals₂ : List Val} {next : Nat}
    {e₁ e₂ : EntryCells}, secret.length = tys.length → PublicAgree secret vals₁ vals₂ →
    ShapeAgree (tys.map Inline.isSlice) vals₁ vals₂ →
    Core.entryCells tys vals₁ next = some e₁ → Core.entryCells tys vals₂ next = some e₂ →
    EntryOk next tys secret vals₁ e₁ ∧ EntryOk next tys secret vals₂ e₂ ∧
    (∀ (j : Nat) (c : Cell), (targetCells tys secret)[j]? = some c → c.seen = true →
      e₁.targets[j]? = e₂.targets[j]?) ∧
    (∀ (k : Nat) (c : Cell), (paramCells tys secret)[k]? = some c → c.seen = true →
      e₁.params[k]? = e₂.params[k]?) := by
  induction tys with
  | nil =>
    intro secret vals₁ vals₂ next e₁ e₂ len _ _ h₁ h₂
    cases vals₁ <;> cases vals₂ <;> simp [Core.entryCells] at h₁ h₂
    subst h₁ h₂
    obtain rfl : secret = [] := List.eq_nil_of_length_eq_zero len
    exact ⟨⟨rfl, by simp, rfl, by simp [paramCells]⟩, ⟨rfl, by simp, rfl, by simp [paramCells]⟩,
      by simp [targetCells], by simp [paramCells]⟩
  | cons ty tys ih =>
    intro secret vals₁ vals₂ next e₁ e₂ len agree shape h₁ h₂
    obtain ⟨s, ss, rfl⟩ : ∃ s ss, secret = s :: ss := by
      cases secret with
      | nil => simp at len
      | cons s ss => exact ⟨s, ss, rfl⟩
    obtain ⟨v₁, vs₁, rfl⟩ : ∃ v vs, vals₁ = v :: vs := by
      cases vals₁ with
      | nil => simp [Core.entryCells] at h₁
      | cons v vs => exact ⟨v, vs, rfl⟩
    obtain ⟨v₂, vs₂, rfl⟩ : ∃ v vs, vals₂ = v :: vs := by
      cases vals₂ with
      | nil => simp [Core.entryCells] at h₂
      | cons v vs => exact ⟨v, vs, rfl⟩
    have len' : ss.length = tys.length := by simpa using len
    have same := PublicAgree.head agree
    have pcells : paramCells (ty :: tys) (s :: ss) =
        ⟨s, ty.isByRef, Inline.isSlice ty⟩ :: paramCells tys ss := rfl
    rcases entryCells_cons h₁ with ⟨br, agg₁, l₁, hl₁, rfl⟩ | ⟨br, l₁, hl₁, rfl⟩
    · obtain ⟨-, agg₂, l₂, hl₂, rfl⟩ :=
        (entryCells_cons h₂).resolve_right fun ⟨b, _⟩ => by simp [br] at b
      obtain ⟨ok₁, ok₂, st, sp⟩ := ih len' (PublicAgree.tail agree) (ShapeAgree.tail shape) hl₁ hl₂
      have slice : ∀ {v : Val}, (Inline.isSlice ty = true → ∃ elems, v = .agg elems) →
          Inline.isSlice ty = true → ∃ elems, v = .agg elems ∧
            entryParam ty next v = .slice ⟨next, []⟩ 0 elems.length := fun agg sl => by
        obtain ⟨elems, rfl⟩ := agg sl
        refine ⟨elems, rfl, ?_⟩
        cases ty <;> simp_all [Inline.isSlice, entryParam]
      refine ⟨ok₁.byRef br (entryParam_target ..) entryParam_ref (slice agg₁),
        ok₂.byRef br (entryParam_target ..) entryParam_ref (slice agg₂), ?_, ?_⟩
      · rw [targetCells_byRef br]
        exact same_cons (fun pub => same (by simpa [Cell.seen] using pub)) st
      · rw [pcells]
        refine same_cons (fun pub => ?_) sp
        cases s
        · rw [same rfl]
        · -- a secret slice parameter, a slice of the same length in both runs
          have sl : Inline.isSlice ty = true := by simpa [Cell.seen, br] using pub
          obtain ⟨e₁, rfl, p₁⟩ := slice agg₁ sl
          obtain ⟨e₂, rfl, p₂⟩ := slice agg₂ sl
          rw [p₁, p₂, shape 0 e₁ e₂ (by simp [sl]) rfl rfl]
    · obtain ⟨-, l₂, hl₂, rfl⟩ := (entryCells_cons h₂).resolve_left fun ⟨b, _⟩ => by simp [br] at b
      obtain ⟨ok₁, ok₂, st, sp⟩ := ih len' (PublicAgree.tail agree) (ShapeAgree.tail shape) hl₁ hl₂
      refine ⟨ok₁.byVal br, ok₂.byVal br, ?_, ?_⟩
      · rw [targetCells_byVal br]; exact st
      · rw [pcells]; exact same_cons (fun pub => same (by simpa [Cell.seen, br] using pub)) sp

/-- What cells hold, level by level from the oldest: a cell without references holds a value
without one, and a reference or slice points into an older cell that holds no reference and has
its label, as `CellOk` says, and a slice of all of a slice parameter's array lies within it. This
is a `Prop`. -/
def LevelsOk (cs : List Cell) (vs : List Val) : Prop :=
  ∀ (lvl : Nat) (c : Cell) (v : Val), cs[lvl]? = some c → vs[lvl]? = some v →
    (c.ref = false → refFree v = true) ∧
    (c.ref = true → ∃ path fx, v.target = some path ∧ path.root < lvl ∧
      cs[path.root]? = some ⟨c.secret, false, fx⟩ ∧ (fx = true → v = .ref path → path.sel ≠ []) ∧
      (c.fixed = true → fx = true ∧ path.sel = [] ∧ ∃ start len, v = .slice path start len)) ∧
    (∀ array start len s, v = .slice array start len → array.sel = [] →
      cs[array.root]? = some ⟨s, false, true⟩ →
      ∃ elems, vs[array.root]? = some (.agg elems) ∧ start + len ≤ elems.length)

theorem holds_levels {cs : List Cell} {vs : List Val} {w : World} {n : Nat}
    (len : vs.length = cs.length) (ok : LevelsOk cs vs) : Holds cs.reverse ⟨vs.reverse, w, n⟩ := by
  -- a cell's index from its level
  have flip : ∀ {root}, root < cs.length → cs.length - 1 - (cs.length - 1 - root) = root := by
    intro root lt; omega
  refine ⟨by simp [len], fun idx c v hc hv => ?_, fun idx v hv => ?_⟩
  · have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
    rw [List.getElem?_reverse (by simpa using lt)] at hc
    rw [List.getElem?_reverse (by simpa [len] using lt), len] at hv
    obtain ⟨free, ref, -⟩ := ok _ c v hc hv
    refine ⟨free, fun r => ?_⟩
    obtain ⟨path, fx, points, below, label, rest⟩ := ref r
    refine ⟨path, fx, points, by simp; omega, ?_, rest⟩
    rw [List.getElem?_reverse (by simp; omega), List.length_reverse, flip (by omega)]
    exact label
  · have lt : idx < cs.length := by
      have := (List.getElem?_eq_some_iff.mp hv).1; simp at this; omega
    rw [List.getElem?_reverse (by simpa [len] using lt), len] at hv
    obtain ⟨c, hc⟩ : ∃ c, cs[cs.length - 1 - idx]? = some c :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨free, ref, inside⟩ := ok _ c v hc hv
    intro array start n s e sel label
    -- a slice is held by a cell that holds references, so it points below that cell
    have rlt : array.root < cs.length := by
      cases r : c.ref
      · have := free r; subst e; simp [Borrow.NoAlias.pointsBelow] at this
      · obtain ⟨path, -, points, below, -⟩ := ref r
        subst e; simp only [Val.target, Option.some.injEq] at points; subst points; omega
    rw [List.getElem?_reverse (by simp; omega), List.length_reverse, flip rlt] at label
    obtain ⟨elems, got, fits⟩ := inside array start n s e sel label
    refine ⟨elems, ?_, fits⟩
    simp only [State.cellAt, List.length_reverse, len, rlt, ite_true]
    rw [List.getElem?_reverse (by simp [len]; omega), len, flip rlt]
    exact got

theorem rel_levels {labels : Callee → Option FnLabels} {cs : List Cell} {vs₁ vs₂ : List Val}
    {w₁ w₂ : World} (len₁ : vs₁.length = cs.length) (len₂ : vs₂.length = cs.length)
    (ok₁ : LevelsOk cs vs₁) (ok₂ : LevelsOk cs vs₂)
    (same : ∀ (lvl : Nat) (c : Cell), cs[lvl]? = some c → c.seen = true → vs₁[lvl]? = vs₂[lvl]?)
    (world : publicTrace labels w₁ = publicTrace labels w₂) :
    Rel labels cs.reverse ⟨vs₁.reverse, w₁, 0⟩ ⟨vs₂.reverse, w₂, 0⟩ := by
  refine ⟨holds_levels len₁ ok₁, holds_levels len₂ ok₂, fun idx c hc pub => ?_, world⟩
  have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
  rw [List.getElem?_reverse (by simpa using lt)] at hc
  simp only
  rw [List.getElem?_reverse (by simpa [len₁] using lt), List.getElem?_reverse (by simpa [len₂] using lt),
    len₁, len₂]
  exact same _ c hc pub

theorem EntryOk.levels {tys : List Ty} {secret : List Bool} {vals : List Val} {e : EntryCells}
    (ok : EntryOk 0 tys secret vals e) (free : ∀ v ∈ vals, refFree v = true) :
    LevelsOk (targetCells tys secret ++ paramCells tys secret) (e.targets ++ e.params) := by
  intro lvl c v hc hv
  by_cases lt : lvl < (targetCells tys secret).length
  · rw [List.getElem?_append_left lt] at hc
    rw [List.getElem?_append_left (ok.targets ▸ lt)] at hv
    have : c.ref = false := by
      obtain ⟨pair, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc); rfl
    have fv := free v (ok.target v (List.mem_of_getElem? hv))
    exact ⟨fun _ => fv, fun r => by simp_all, fun _ _ _ _ e => by
      subst e; simp [Borrow.NoAlias.pointsBelow] at fv⟩
  · rw [List.getElem?_append_right (by omega)] at hc
    rw [List.getElem?_append_right (by rw [ok.targets]; omega), ok.targets] at hv
    obtain ⟨byVal, ref⟩ := ok.param _ c v hc hv
    cases r : c.ref
    · have fv := free v (byVal r)
      exact ⟨fun _ => fv, nofun, fun _ _ _ _ e => by
        subst e; simp [Borrow.NoAlias.pointsBelow] at fv⟩
    obtain ⟨j, points, hj, isRef, isSlice⟩ := ref r
    have jlt : j < (targetCells tys secret).length := (List.getElem?_eq_some_iff.mp hj).1
    have label : (targetCells tys secret ++ paramCells tys secret)[j]? =
        some ⟨c.secret, false, c.fixed⟩ := by
      rw [List.getElem?_append_left jlt]; exact hj
    refine ⟨nofun, fun _ => ⟨_, c.fixed, points, by simp; omega, by simpa using label, fun f e => ?_,
      fun f => ?_⟩, fun array start len s e sel at_ => ?_⟩
    · obtain ⟨elems, hv, -⟩ := isSlice f; rw [hv] at e; cases e
    · obtain ⟨elems, hv, -⟩ := isSlice f; exact ⟨f, rfl, _, _, by simpa using hv⟩
    · cases fx : c.fixed
      · rw [isRef fx] at e; cases e
      · obtain ⟨elems, hv', ht⟩ := isSlice fx
        rw [hv'] at e
        simp only [Val.slice.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        refine ⟨elems, ?_, by simp⟩
        rw [Nat.zero_add, List.getElem?_append_left (ok.targets ▸ jlt)]
        exact ht

/-- **Two runs' stores at entry are related**: the stores a function's body starts from, for two
calls whose arguments agree on the public parameters and on the lengths of the slices and hold no
reference, are related at the labels the check gives the entry cells. -/
theorem start_rel {labels : Callee → Option FnLabels} {tys : List Ty} {secret : List Bool}
    {args₁ args₂ : List Val} {e₁ e₂ : EntryCells} {w₁ w₂ : World} (len : secret.length = tys.length)
    (agree : PublicAgree secret args₁ args₂) (shape : ShapeAgree (tys.map Inline.isSlice) args₁ args₂)
    (free₁ : ∀ v ∈ args₁, refFree v = true)
    (free₂ : ∀ v ∈ args₂, refFree v = true) (h₁ : Core.entryCells tys args₁ 0 = some e₁)
    (h₂ : Core.entryCells tys args₂ 0 = some e₂)
    (world : publicTrace labels w₁ = publicTrace labels w₂) :
    Rel labels (LabelCheck.entryCells tys secret)
      ⟨e₁.params.reverse ++ e₁.targets.reverse, w₁, 0⟩
      ⟨e₂.params.reverse ++ e₂.targets.reverse, w₂, 0⟩ := by
  obtain ⟨ok₁, ok₂, st, sp⟩ := entry_rel len agree shape h₁ h₂
  rw [entryCells_eq, ← List.reverse_append, ← List.reverse_append]
  refine rel_levels (by simp [ok₁.targets, ok₁.params]) (by simp [ok₂.targets, ok₂.params])
    (ok₁.levels free₁) (ok₂.levels free₂)
    (fun lvl c hc pub => ?_) world
  by_cases lt : lvl < (targetCells tys secret).length
  · rw [List.getElem?_append_left lt] at hc
    rw [List.getElem?_append_left (ok₁.targets ▸ lt), List.getElem?_append_left (ok₂.targets ▸ lt)]
    exact st _ c hc pub
  · rw [List.getElem?_append_right (by omega)] at hc
    rw [List.getElem?_append_right (by rw [ok₁.targets]; omega),
      List.getElem?_append_right (by rw [ok₂.targets]; omega), ok₁.targets, ok₂.targets]
    exact sp _ c hc pub

/-! ## Final values -/

theorem exclusiveLabels_map {α β : Type} (f : α → β) :
    ∀ (tys : List Ty) (ls : List α), (exclusiveLabels tys ls).map f = exclusiveLabels tys (ls.map f)
  | ty :: tys, l :: ls => by
    by_cases h : ty.isExclusive <;> simp [exclusiveLabels, h, exclusiveLabels_map f tys ls]
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- Two stores that agree on the public target cells give the same public final values. -/
theorem finalValues_agree {st₁ st₂ : State} : ∀ {tys : List Ty} {secret : List Bool} {next : Nat}
    {f₁ f₂ : List Val}, secret.length = tys.length →
    (∀ (j : Nat) (c : Cell), (targetCells tys secret)[j]? = some c → c.secret = false →
      st₁.cellAt (next + j) = st₂.cellAt (next + j)) →
    finalValues st₁ tys next = some f₁ → finalValues st₂ tys next = some f₂ →
    PublicAgree (exclusiveLabels tys secret) f₁ f₂
  | [], _, _, _, _, _, _, h₁, h₂ => by
    simp only [finalValues, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, by simp [exclusiveLabels]⟩
  | ty :: tys, s :: ss, next, f₁, f₂, len, same, h₁, h₂ => by
    have len' : ss.length = tys.length := by simpa using len
    simp only [finalValues] at h₁ h₂
    cases br : ty.isByRef
    · have ex : ty.isExclusive = false := by cases ty <;> simp_all [Ty.isByRef, Ty.isExclusive]
      simp only [br, Bool.false_eq_true, ite_false] at h₁ h₂
      simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
      exact finalValues_agree len' (fun j c hc pub => same j c (by
        rw [targetCells_byVal br]; exact hc) pub) h₁ h₂
    · have shift : ∀ (j : Nat) (c : Cell), (targetCells tys ss)[j]? = some c → c.secret = false →
          st₁.cellAt (next + 1 + j) = st₂.cellAt (next + 1 + j) := fun j c hc pub => by
        have := same (j + 1) c (by rw [targetCells_byRef br]; simpa using hc) pub
        rwa [show next + (j + 1) = next + 1 + j by omega] at this
      simp only [br, ite_true] at h₁ h₂
      cases ex : ty.isExclusive
      · simp only [ex, Bool.false_eq_true, ite_false] at h₁ h₂
        simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
        exact finalValues_agree len' shift h₁ h₂
      · simp only [ex, ite_true] at h₁ h₂
        simp only [exclusiveLabels, ex, ite_true]
        split at h₁ <;> try cases h₁
        rename_i v₁ later₁ hv₁ hl₁
        split at h₂ <;> try cases h₂
        rename_i v₂ later₂ hv₂ hl₂
        have head := same 0 ⟨s, false, Inline.isSlice ty⟩ (by rw [targetCells_byRef br]; rfl)
        refine PublicAgree.cons (fun pub => ?_) (finalValues_agree len' shift hl₁ hl₂)
        have := head pub
        rw [Nat.add_zero, hv₁, hv₂, Option.some.injEq] at this
        exact this
  | _ :: _, [], _, _, _, len, _, _, _ => by simp at len

/-- Two related stores at entry agree on a public target cell. -/
theorem Rel.cellAt_same {labels : Callee → Option FnLabels} {tys : List Ty} {secret : List Bool}
    {st₁ st₂ : State} (rel : Rel labels (LabelCheck.entryCells tys secret) st₁ st₂) {j : Nat}
    {c : Cell} (hc : (targetCells tys secret)[j]? = some c) (pub : c.secret = false) :
    st₁.cellAt j = st₂.cellAt j := by
  have jlt := (List.getElem?_eq_some_iff.mp hc).1
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  rw [entryCells_eq, List.length_reverse, List.length_append] at l₁ l₂
  have flip : (targetCells tys secret).length + (paramCells tys secret).length - 1 -
      ((targetCells tys secret).length + (paramCells tys secret).length - 1 - j) = j := by omega
  have label := rel.same ((targetCells tys secret).length + (paramCells tys secret).length - 1 - j) c (by
    rw [entryCells_eq, List.getElem?_reverse (by simp; omega), List.length_append, flip,
      List.getElem?_append_left jlt]
    exact hc) (seen_of_public pub)
  have jlt' : j < (targetCells tys secret).length + (paramCells tys secret).length := by omega
  simp only [State.cellAt, l₁, l₂, jlt', ↓reduceIte]
  exact label

/-! ## Externs -/

/-- Two lists of how parameters of types `tys` and labels `secret` cross an extern call agree:
each exclusive parameter passes memory of the same type and size in both, and a public parameter
crosses alike. This is a `Prop`. -/
def ExclAgree : List Ty → List Bool → List ExternParam → List ExternParam → Prop
  | [], [], [], [] => True
  | ty :: tys, s :: ss, p :: ps, q :: qs =>
    p.exclusive = ty.isExclusive ∧ q.exclusive = ty.isExclusive ∧
      (ty.isExclusive = true → p.passes.isSome = true) ∧ p.passes = q.passes ∧
      p.bytes.length = q.bytes.length ∧ (s = false → p = q) ∧ ExclAgree tys ss ps qs
  | _, _, _, _ => False

/-- The same answer's bytes, laid over exclusive parameters that agree, leave the same bytes after
them and give the same final value of each public parameter, since each parameter takes as many
bytes in both. -/
theorem externFinals_agree {width : Width} : ∀ {tys : List Ty} {secret : List Bool}
    {ps qs : List ExternParam} {out : List UInt8} {r₁ r₂ : ExternFinals},
    ExclAgree tys secret ps qs → externFinals width ps out = some r₁ →
    externFinals width qs out = some r₂ →
    r₁.rest = r₂.rest ∧ PublicAgree (exclusiveLabels tys secret) r₁.finals r₂.finals
  | [], [], [], [], _, _, _, _, h₁, h₂ => by
    simp only [externFinals, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact ⟨rfl, rfl, by simp [exclusiveLabels]⟩
  | ty :: tys, s :: ss, ⟨pw, pp, pb, pe⟩ :: ps, ⟨qw, qp, qb, qe⟩ :: qs, out, r₁, r₂,
      ⟨e₁, e₂, isSome, passes, len, pub, rest⟩, h₁, h₂ => by
    simp only at e₁ e₂ isSome passes len pub
    subst passes e₁ e₂
    cases ex : ty.isExclusive
    · simp only [exclusiveLabels, ex, Bool.false_eq_true, ite_false]
      simp only [externFinals, ex] at h₁ h₂
      cases pp <;> exact externFinals_agree rest h₁ h₂
    · obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp (isSome ex)
      simp only [externFinals, ex] at h₁ h₂
      split at h₁ <;> try cases h₁
      rename_i f₁ l₁ hf₁ hl₁
      split at h₂ <;> try cases h₂
      rename_i f₂ l₂ hf₂ hl₂
      rw [len] at hl₁
      obtain ⟨r, agree⟩ := externFinals_agree rest hl₁ hl₂
      refine ⟨r, ?_⟩
      simp only [exclusiveLabels, ex, ite_true]
      refine PublicAgree.cons (fun e => ?_) agree
      simp only [ExternParam.mk.injEq] at pub
      obtain ⟨-, -, rfl, -⟩ := pub e
      rw [hf₂, Option.some.injEq] at hf₁
      exact hf₁.symm
  | [], [], [], _ :: _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, _, h, _, _
  | [], _ :: _, _, _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, h, _, _
  | _ :: _, _ :: _, [], _, _, _, _, h, _, _ | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _ =>
    by cases h

theorem externFinals_length {width : Width} : ∀ {ps : List ExternParam} {out : List UInt8}
    {r : ExternFinals}, (∀ p ∈ ps, p.exclusive = true → p.passes.isSome = true) →
    externFinals width ps out = some r → r.finals.length = (ps.map (·.exclusive)).count true
  | [], _, _, _, h => by simp only [externFinals, Option.some.injEq] at h; subst h; rfl
  | p :: ps, out, r, passes, h => by
    have rest := fun q hq => passes q (List.mem_cons_of_mem _ hq)
    obtain ⟨pw, pp, pb, pe⟩ := p
    cases pe
    · cases pp <;> simpa using externFinals_length rest h
    · obtain ⟨ty, rfl⟩ := Option.isSome_iff_exists.mp (passes _ (List.mem_cons_self ..) rfl)
      simp only [externFinals] at h
      split at h <;> try cases h
      rename_i later _ hl
      simp [externFinals_length rest hl]

theorem externParam_shape {width : Width} {ty : Ty} {v : Val} {p : ExternParam}
    (h : externParam width ty v = some p) :
    p.exclusive = ty.isExclusive ∧ (p.exclusive = true → p.passes.isSome = true) := by
  unfold externParam at h
  split at h
  · split at h <;> cases h; simp [Ty.isExclusive]
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [Ty.isExclusive]
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [Ty.isExclusive]
  · split at h
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; simp [Ty.isExclusive]
    · cases h
  · split at h <;> try cases h
    split at h <;> cases h
    cases ty <;> simp_all [Ty.isExclusive]

theorem externParams_shape {width : Width} : ∀ {tys : List Ty} {vs : List Val}
    {ps : List ExternParam}, externParams width tys vs = some ps →
    vs.length = tys.length ∧ ps.map (·.exclusive) = tys.map (·.isExclusive) ∧
      ∀ p ∈ ps, p.exclusive = true → p.passes.isSome = true
  | [], [], _, h => by simp only [externParams, Option.some.injEq] at h; subst h; simp
  | ty :: tys, v :: vs, ps, h => by
    simp only [externParams] at h
    split at h <;> try cases h
    rename_i here later hh hl
    obtain ⟨ex, passes⟩ := externParam_shape hh
    obtain ⟨len, exs, rest⟩ := externParams_shape hl
    exact ⟨by simp [len], by simp [ex, exs], fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact passes
      · exact rest q hq⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [externParams] at h

/-- A parameter crosses an extern call passing memory of the same type and size for two values
of the same shape: a reference's target type sets its size, and a slice's length and element type
set its array's. -/
theorem externParam_agree {width : Width} {ty : Ty} {v₁ v₂ : Val} {p q : ExternParam}
    (shape : Inline.isSlice ty = true → ∀ e₁ e₂, v₁ = .agg e₁ → v₂ = .agg e₂ →
      e₁.length = e₂.length)
    (h₁ : externParam width ty v₁ = some p) (h₂ : externParam width ty v₂ = some q) :
    p.passes = q.passes ∧ p.bytes.length = q.bytes.length := by
  cases ty with
  | unit =>
    simp only [externParam] at h₁ h₂
    split at h₁ <;> cases h₁
    split at h₂ <;> cases h₂
    exact ⟨rfl, rfl⟩
  | scalar s =>
    simp only [externParam] at h₁ h₂
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact ⟨rfl, rfl⟩
  | ref ex target =>
    simp only [externParam] at h₁ h₂
    obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    exact ⟨rfl, by rw [(Ty.encode_roundTrip _ _ _ _ hb₁).1, (Ty.encode_roundTrip _ _ _ _ hb₂).1]⟩
  | slice ex elem =>
    simp only [externParam] at h₁ h₂
    split at h₁ <;> try cases h₁
    rename_i e₁
    split at h₂ <;> try cases h₂
    rename_i e₂
    obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    have same := shape rfl e₁ e₂ rfl rfl
    refine ⟨by simp [same], ?_⟩
    rw [(Ty.encode_roundTrip _ _ _ _ hb₁).1, (Ty.encode_roundTrip _ _ _ _ hb₂).1, same]
  | arr _ _ | struct _ _ | enum _ _ | slots _ _ =>
    simp only [externParam] at h₁ h₂
    split at h₁ <;> try cases h₁
    split at h₁ <;> cases h₁
    split at h₂ <;> try cases h₂
    split at h₂ <;> cases h₂
    exact ⟨rfl, rfl⟩

/-- Two runs that agree on the public arguments and on the lengths of the slices cross an extern
call alike: in shape at each exclusive parameter, and wholly at each public one. -/
theorem externParams_agree {width : Width} : ∀ {tys : List Ty} {secret : List Bool}
    {vs₁ vs₂ : List Val} {ps₁ ps₂ : List ExternParam}, secret.length = tys.length →
    PublicAgree secret vs₁ vs₂ → ShapeAgree (tys.map Inline.isSlice) vs₁ vs₂ →
    externParams width tys vs₁ = some ps₁ → externParams width tys vs₂ = some ps₂ →
    ExclAgree tys secret ps₁ ps₂
  | [], [], [], [], _, _, _, _, _, h₁, h₂ => by
    simp only [externParams, Option.some.injEq] at h₁ h₂; subst h₁ h₂; trivial
  | ty :: tys, s :: ss, v₁ :: vs₁, v₂ :: vs₂, ps₁, ps₂, len, agree, shape, h₁, h₂ => by
    simp only [externParams] at h₁ h₂
    split at h₁ <;> try cases h₁
    rename_i here₁ later₁ hh₁ hl₁
    split at h₂ <;> try cases h₂
    rename_i here₂ later₂ hh₂ hl₂
    obtain ⟨ex₁, some₁⟩ := externParam_shape hh₁
    have ex₂ := (externParam_shape hh₂).1
    obtain ⟨passes, bytes⟩ := externParam_agree
      (fun sl e₁ e₂ g₁ g₂ => shape 0 e₁ e₂ (by simp [sl]) (by simp [g₁]) (by simp [g₂])) hh₁ hh₂
    refine ⟨ex₁, ex₂, fun e => some₁ (ex₁.trans e), passes, bytes, fun pub => ?_,
      externParams_agree (by simpa using len) (PublicAgree.tail agree) (ShapeAgree.tail shape)
        hl₁ hl₂⟩
    rw [PublicAgree.head agree pub, hh₂, Option.some.injEq] at hh₁
    exact hh₁.symm
  | [], _, _ :: _, _, _, _, _, _, _, h₁, _ | _ :: _, _, [], _, _, _, _, _, _, h₁, _
  | [], _, [], _ :: _, _, _, _, _, _, _, h₂ | _ :: _, _, _ :: _, [], _, _, _, _, _, _, h₂ => by
    simp [externParams] at *
  | _ :: _, [], _ :: _, _ :: _, _, _, len, _, _, _, _ | [], _ :: _, [], [], _, _, len, _, _, _, _ => by
    simp at len

/-- Lists that agree where the labels are public, with only public labels, are equal. -/
theorem eq_of_public {secret : List Bool} {vs₁ vs₂ : List Val} (agree : PublicAgree secret vs₁ vs₂)
    (len : vs₁.length = secret.length) (pub : secret.any id = false) : vs₁ = vs₂ :=
  List.ext_getElem? fun k => by
    by_cases lt : k < secret.length
    · refine agree.2 k ?_
      rw [List.getElem?_eq_getElem lt, Option.some.injEq]
      simpa using List.any_eq_false.mp pub _ (List.getElem_mem lt)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by have := agree.1; omega)]

theorem mem_exclusiveLabels {α : Type} {x : α} :
    ∀ {tys : List Ty} {ls : List α}, x ∈ exclusiveLabels tys ls → x ∈ ls
  | ty :: tys, l :: ls, h => by
    by_cases e : ty.isExclusive <;> simp only [exclusiveLabels, e, ite_true, ite_false,
      Bool.false_eq_true] at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_exclusiveLabels h)
    · exact List.mem_cons_of_mem _ (mem_exclusiveLabels h)
  | [], _, h | _ :: _, [], h => by simp [exclusiveLabels] at h

/-- The call an extern call records, given how its parameters cross it. -/
def externCall (name : ExternName) (ps : List ExternParam) : ExternCall :=
  let readsExclusive : Bool := match name with
    | .cfn _ => true
    | .syscall _ => false
  { name, args := ps.flatMap (·.words),
    bytesIn := ps.flatMap fun p => if p.exclusive && !readsExclusive then [] else p.bytes }

theorem callExtern_some {ctx : Ctx} {name : ExternName} {sig : Sig} {passed : List Val}
    {world : World} {r : CallResult} (h : ctx.callExtern name sig passed world = some r) :
    ∃ ps written, externParams ctx.width sig.params passed = some ps ∧
      externFinals ctx.width ps (ctx.oracle world (externCall name ps)).bytesOut = some written ∧
      externResult ctx.width sig.result (ctx.oracle world (externCall name ps)) written.rest =
        some r.result ∧ r.finals = written.finals ∧
      r.world = world ++ [⟨externCall name ps, ctx.oracle world (externCall name ps)⟩] := by
  cases name <;> simp only [Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals
    repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, _, by assumption, by assumption, by assumption, rfl, rfl⟩)

theorem externCall_name {name : ExternName} {ps : List ExternParam} :
    (externCall name ps).name = name := rfl

theorem SigLabel.at_fixed {l : SigLabel} (inst : Nat → Bool) (h : l.fixed = true) :
    l.at inst = l.secret := by
  simp only [SigLabel.fixed, List.isEmpty_iff] at h
  simp [SigLabel.at, h]

/-- **Externs noninterfere**: an extern call noninterferes for the labels the check gives it. Its
public events are equal, because the call shows its words and bytes only when every parameter is
public, and its answer, which the oracles agree on, only when its result is public. When the
result is public both runs get the same answer, and lay it over exclusive parameters of the same
sizes, since a slice's length is public, so they read the same result and the same final value of
each public exclusive parameter. -/
theorem externs_noninterfere (width : Width) (labels : Callee → Option FnLabels) :
    ExternsNoninterfere width labels := by
  intro name sig own inst hown fixed len slices o₁ o₂ args₁ args₂ w₁ w₂ r₁ r₂ agree trace pub
    shape _ _ m₁ m₂
  simp only [Bool.and_eq_true, List.all_eq_true] at fixed
  have hp : own.params.map (·.at inst) = own.params.map (·.secret) :=
    List.map_congr_left fun l hl => SigLabel.at_fixed inst (fixed.1 l hl)
  have hr : own.result.at inst = own.result.secret := SigLabel.at_fixed inst fixed.2
  obtain ⟨ps₁, wr₁, hps₁, hw₁, hres₁, hfin₁, hworld₁⟩ := callExtern_some m₁
  obtain ⟨ps₂, wr₂, hps₂, hw₂, hres₂, hfin₂, hworld₂⟩ := callExtern_some m₂
  simp only at hps₁ hw₁ hres₁ hworld₁ hps₂ hw₂ hres₂ hworld₂
  obtain ⟨len₁, ex₁, passes₁⟩ := externParams_shape hps₁
  obtain ⟨-, ex₂, passes₂⟩ := externParams_shape hps₂
  simp only [callLabels] at pub shape ⊢
  rw [hp] at pub
  replace shape := ShapeAgree.congr (slicesFit_iff slices) shape
  have plen : (own.params.map (·.secret)).length = sig.params.length := by simpa using len
  -- the public parts of the two calls are equal
  have pcall : publicCall labels (externCall name ps₁) = publicCall labels (externCall name ps₂) := by
    simp only [publicCall, externCall, hown]
    split
    · rfl
    · rename_i none
      obtain rfl := eq_of_public pub (by rw [len₁, plen]) (by simpa [List.any_map] using none)
      rw [hps₁, Option.some.injEq] at hps₂
      subst hps₂
      rfl
  have answer : answerPublic labels name = true →
      o₁ w₁ (externCall name ps₁) = o₂ w₂ (externCall name ps₂) :=
    agree w₁ w₂ _ _ trace pcall
  -- under a public result both runs read the same answer over parameters of the same sizes
  have same : own.result.secret = false → wr₁.rest = wr₂.rest ∧
      PublicAgree (exclusiveLabels sig.params (own.params.map (·.secret))) wr₁.finals wr₂.finals ∧
      o₁ w₁ (externCall name ps₁) = o₂ w₂ (externCall name ps₂) := fun quiet => by
    have same := answer (by simp [answerPublic, hown, quiet])
    rw [same] at hw₁
    have a := externFinals_agree (externParams_agree plen pub shape hps₁ hps₂) hw₁ hw₂
    exact ⟨a.1, a.2, same⟩
  refine ⟨?_, fun quiet => ?_, ?_⟩
  · simp only [publicTrace, hworld₁, hworld₂, List.map_append] at trace ⊢
    rw [trace]
    by_cases hc : answerPublic labels name = true <;>
      simp [publicEvent, pcall, externCall_name, hc, answer]
  · rw [hr] at quiet
    obtain ⟨rest, -, same⟩ := same quiet
    rw [same, rest, hres₂, Option.some.injEq] at hres₁
    exact hres₁.symm
  · rw [hfin₁, hfin₂]
    have finals : finalLabels (calleeOf name) own sig.params inst =
        exclusiveLabels sig.params (own.params.map fun p => p.secret || own.result.secret) := by
      cases name <;> simp only [finalLabels, calleeOf, hr] <;>
        rw [← List.map_congr_left fun l hl => by rw [SigLabel.at_fixed inst (fixed.1 l hl)]]
    rw [finals]
    cases r : own.result.secret
    · obtain ⟨-, agree', -⟩ := same r
      simpa using agree'
    · refine ⟨by rw [externFinals_length passes₁ hw₁, externFinals_length passes₂ hw₂, ex₁, ex₂],
        fun k hk => ?_⟩
      simpa using mem_exclusiveLabels (List.mem_of_getElem? hk)

/-! ## Functions -/

/-- **A checked function noninterferes, given that externs do**: a function that Core's label
check accepts at labels `own` noninterferes at every instantiation of its label variables, in every
environment whose functions meet `EnvLabelled`, when every extern call noninterferes for the labels
the check gives it. This is `Millipede.LabelSound.Statement` under the hypothesis
`ExternsNoninterfere`. -/
theorem noninterferes_of_externs (width : Width) (labels : Callee → Option FnLabels)
    (env : Oracle → Env) (f : Fn) (own : FnLabels) (ok : fnOk labels f own = .ok ())
    (envOk : EnvLabelled labels env) (ext : ExternsNoninterfere width labels) (inst : Nat → Bool) :
    Noninterferes labels (own.at inst) (fun o => f.meaning ⟨width, env o, o⟩) := by
  simp only [fnOk] at ok
  split at ok
  · cases ok
  rename_i closed
  -- the check of the function at the instantiation that agrees with `inst` on its variables
  have hat := forM_ok ok ((List.range own.vars).map inst) (by
    simpa using mem_instantiations ((List.range own.vars).map inst))
  rw [FnLabels.at_congr (j := fun v => ((List.range own.vars).map inst).getD v false)
    (by simpa using closed) (fun v hv => by simp [hv])]
  obtain ⟨plen, hfinals, hslices, out, hbody, hval⟩ := fnAt_ok hat
  generalize (fun v => ((List.range own.vars).map inst).getD v false) = inst' at hbody hval ⊢
  intro o₁ o₂ args₁ args₂ w₁ w₂ r₁ r₂ agree trace pub shape free₁ free₂ m₁ m₂
  simp only [Fn.meaning] at m₁ m₂
  split at m₁ <;> try cases m₁
  rename_i e₁ he₁
  split at m₁ <;> try cases m₁
  rename_i x₁ hx₁
  split at m₁ <;> try cases m₁
  rename_i res₁ fin₁ hres₁ hfin₁
  split at m₂ <;> try cases m₂
  rename_i e₂ he₂
  split at m₂ <;> try cases m₂
  rename_i x₂ hx₂
  split at m₂ <;> try cases m₂
  rename_i res₂ fin₂ hres₂ hfin₂
  have len : (own.params.map (·.at inst')).length = f.sig.params.length := by simpa using plen
  have lk := lock (scope := ⟨labels, own.result.at inst'⟩) envOk ext agree hbody
    (start_rel len pub (ShapeAgree.congr (slicesFit_iff hslices) shape) free₁ free₂ he₁ he₂
      trace) hx₁ hx₂
  refine ⟨lk.rel.world, fun pubResult => ?_, ?_⟩
  · -- a public result: the body never leaves early under a secret program counter
    have result : own.result.at inst' = false := pubResult
    have quiet : out.exit = false := by
      cases e : out.exit
      · rfl
      · simpa [result] using exit_result hbody e
    have value : out.value = false := by
      cases e : out.value
      · rfl
      · simpa [result] using hval e
    have ag := lk.agree quiet
    rw [value] at ag
    revert hres₁ hres₂ ag
    cases x₁.signal <;> cases x₂.signal <;> simp_all [Signal.result, Agree]
  · -- the public final values are read from public target cells
    show PublicAgree (own.finals.map (·.at inst')) fin₁ fin₂
    rw [hfinals, exclusiveLabels_map]
    refine finalValues_agree len (fun j c hc pub => ?_) hfin₁ hfin₂
    rw [Nat.zero_add]
    exact lk.rel.cellAt_same hc pub

/-- **Core's label check is sound**: a function the check accepts noninterferes at every
instantiation of its label variables, in every environment whose functions meet `EnvLabelled`. -/
theorem statement : Statement := fun width labels env f own ok envOk inst =>
  noninterferes_of_externs width labels env f own ok envOk (externs_noninterfere width labels) inst

end Millipede.LabelSound
