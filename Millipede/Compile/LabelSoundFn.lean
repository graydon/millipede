module

public import Millipede.Compile.LabelSoundLock

/-!
# Functions the label check accepts noninterfere

`noninterferes_of_externs` proves the guarantee that `Millipede.LabelSound.Statement` states, for
every function Core's label check accepts and at every instantiation of its label variables, under
the hypothesis `ExternsNoninterfere` that each extern call noninterferes for the labels the check
gives it. Core's extern calls do not meet that hypothesis when a secret exclusive slice comes
before a public exclusive parameter, because the answer's bytes for the later parameter start
after as many bytes as the slice has.

The proof reads, from the check of the function at an instantiation that agrees with the given one
on its label variables, the check of the body on the store at entry. The two runs' stores at entry
are related, since their public arguments are equal, and `lock` relates the stores and signals at
the end. A public result means that the body never leaves early under a secret program counter,
so both runs give the same result, and the final values of the public exclusive parameters are read
from public cells, which are equal.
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
    List.map_congr_left fun l hl => each l (by simp [hl]), each _ (by simp)⟩

theorem fnAt_ok {labels : Callee → Option FnLabels} {f : Fn} {own : FnLabels} {inst : Nat → Bool}
    (h : fnAt labels f own inst = .ok ()) :
    own.params.length = f.sig.params.length ∧ own.finals = exclusiveLabels f.sig.params own.params ∧
      ∃ out, check ⟨labels, own.result.at inst⟩
          (LabelCheck.entryCells f.sig.params (own.params.map (·.at inst))) false f.body = .ok out ∧
        (out.value = true → own.result.at inst = true) := by
  simp only [fnAt] at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨out, ho, h⟩ := ok_of_bind h
  split at h
  · cases h
  exact ⟨by simp_all, by simp_all, out, ho, fun e => by simp_all⟩

/-! ## The store at entry -/

/-- The labels of a function's target cells, oldest first. -/
def targetCells (tys : List Ty) (secret : List Bool) : List Cell :=
  ((tys.zip secret).filter (·.1.isByRef)).map fun pair => ⟨pair.2, false⟩

/-- The labels of a function's parameter cells, oldest first. -/
def paramCells (tys : List Ty) (secret : List Bool) : List Cell :=
  (tys.zip secret).map fun pair => ⟨pair.2, pair.1.isByRef⟩

theorem entryCells_eq (tys : List Ty) (secret : List Bool) :
    LabelCheck.entryCells tys secret = (targetCells tys secret ++ paramCells tys secret).reverse := by
  simp [LabelCheck.entryCells, targetCells, paramCells]

theorem targetCells_byRef {ty : Ty} {tys : List Ty} {s : Bool} {ss : List Bool}
    (h : ty.isByRef = true) : targetCells (ty :: tys) (s :: ss) = ⟨s, false⟩ :: targetCells tys ss := by
  simp [targetCells, h]

theorem targetCells_byVal {ty : Ty} {tys : List Ty} {s : Bool} {ss : List Bool}
    (h : ty.isByRef = false) : targetCells (ty :: tys) (s :: ss) = targetCells tys ss := by
  simp [targetCells, h]

/-- What the entry cells of one run hold, the target cells numbered from level `next`: a parameter
that holds no reference holds an argument, and a reference or slice parameter points at its own
target cell, which has its label. This is a `Prop`. -/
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
        (targetCells tys secret)[j]? = some ⟨c.secret, false⟩)

theorem EntryOk.byRef {next : Nat} {tys : List Ty} {ss : List Bool} {vals : List Val}
    {e : EntryCells} {ty : Ty} {s : Bool} {v p : Val} (ok : EntryOk (next + 1) tys ss vals e)
    (byRef : ty.isByRef = true) (points : p.target = some ⟨next, []⟩) :
    EntryOk next (ty :: tys) (s :: ss) (v :: vals) ⟨p :: e.params, v :: e.targets⟩ := by
  refine ⟨by rw [targetCells_byRef byRef]; simp [ok.targets],
    fun w hw => (List.mem_cons.mp hw).elim (· ▸ List.mem_cons_self ..)
      fun hw => List.mem_cons_of_mem _ (ok.target w hw), by have := ok.params; simp [paramCells] at this ⊢; omega,
    fun k c w hc hw => ?_⟩
  rw [targetCells_byRef byRef]
  cases k with
  | zero =>
    simp only [paramCells, List.zip_cons_cons, List.map_cons, List.getElem?_cons_zero,
      Option.some.injEq] at hc hw
    subst hc hw
    exact ⟨by simp [byRef], fun _ => ⟨0, points, rfl⟩⟩
  | succ k =>
    obtain ⟨byVal, ref⟩ := ok.param k c w (by simpa [paramCells] using hc) (by simpa using hw)
    refine ⟨fun r => List.mem_cons_of_mem _ (byVal r), fun r => ?_⟩
    obtain ⟨j, t, hj⟩ := ref r
    exact ⟨j + 1, by rw [t]; congr 2; omega, by simpa using hj⟩

theorem EntryOk.byVal {next : Nat} {tys : List Ty} {ss : List Bool} {vals : List Val}
    {e : EntryCells} {ty : Ty} {s : Bool} {v : Val} (ok : EntryOk next tys ss vals e)
    (byVal : ty.isByRef = false) :
    EntryOk next (ty :: tys) (s :: ss) (v :: vals) ⟨v :: e.params, e.targets⟩ := by
  refine ⟨by rw [targetCells_byVal byVal]; exact ok.targets,
    fun w hw => List.mem_cons_of_mem _ (ok.target w hw), by have := ok.params; simp [paramCells] at this ⊢; omega,
    fun k c w hc hw => ?_⟩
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
    (h₀ : c₀.secret = false → a = b)
    (h : ∀ (j : Nat) (c : Cell), cs[j]? = some c → c.secret = false → xs[j]? = ys[j]?) :
    ∀ (j : Nat) (c : Cell), (c₀ :: cs)[j]? = some c → c.secret = false →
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

/-- What `Core.entryCells` puts in the cell of a reference or slice parameter whose target cell is
at level `next`. -/
def entryParam (ty : Ty) (next : Nat) (v : Val) : Val :=
  match ty, v with
  | .slice _ _, .agg elems => .slice ⟨next, []⟩ 0 elems.length
  | _, _ => .ref ⟨next, []⟩

theorem entryParam_target (ty : Ty) (next : Nat) (v : Val) :
    (entryParam ty next v).target = some ⟨next, []⟩ := by
  unfold entryParam; split <;> rfl

theorem entryCells_cons {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {next : Nat}
    {e : EntryCells} (h : Core.entryCells (ty :: tys) (v :: vs) next = some e) :
    (ty.isByRef = true ∧ ∃ l, Core.entryCells tys vs (next + 1) = some l ∧
      e = ⟨entryParam ty next v :: l.params, v :: l.targets⟩) ∨
    (ty.isByRef = false ∧ ∃ l, Core.entryCells tys vs next = some l ∧
      e = ⟨v :: l.params, l.targets⟩) := by
  simp only [Core.entryCells] at h
  split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h <;> obtain ⟨l, hl, rfl⟩ := h
  · exact .inl ⟨rfl, l, hl, rfl⟩
  · exact .inl ⟨rfl, l, hl, rfl⟩
  · exact .inr ⟨by cases ty <;> simp_all [Ty.isByRef], l, hl, rfl⟩

/-- **Two runs' entry cells**: the entry cells of two runs whose arguments agree on the public
parameters hold what `EntryOk` says, and agree on the public cells. -/
theorem entry_rel {tys : List Ty} : ∀ {secret : List Bool} {vals₁ vals₂ : List Val} {next : Nat}
    {e₁ e₂ : EntryCells}, secret.length = tys.length → PublicAgree secret vals₁ vals₂ →
    Core.entryCells tys vals₁ next = some e₁ → Core.entryCells tys vals₂ next = some e₂ →
    EntryOk next tys secret vals₁ e₁ ∧ EntryOk next tys secret vals₂ e₂ ∧
    (∀ (j : Nat) (c : Cell), (targetCells tys secret)[j]? = some c → c.secret = false →
      e₁.targets[j]? = e₂.targets[j]?) ∧
    (∀ (k : Nat) (c : Cell), (paramCells tys secret)[k]? = some c → c.secret = false →
      e₁.params[k]? = e₂.params[k]?) := by
  induction tys with
  | nil =>
    intro secret vals₁ vals₂ next e₁ e₂ len _ h₁ h₂
    cases vals₁ <;> cases vals₂ <;> simp [Core.entryCells] at h₁ h₂
    subst h₁ h₂
    obtain rfl : secret = [] := List.eq_nil_of_length_eq_zero len
    exact ⟨⟨rfl, by simp, rfl, by simp [paramCells]⟩, ⟨rfl, by simp, rfl, by simp [paramCells]⟩,
      by simp [targetCells], by simp [paramCells]⟩
  | cons ty tys ih =>
    intro secret vals₁ vals₂ next e₁ e₂ len agree h₁ h₂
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
    have pcells : paramCells (ty :: tys) (s :: ss) = ⟨s, ty.isByRef⟩ :: paramCells tys ss := rfl
    rcases entryCells_cons h₁ with ⟨br, l₁, hl₁, rfl⟩ | ⟨br, l₁, hl₁, rfl⟩
    · obtain ⟨-, l₂, hl₂, rfl⟩ := (entryCells_cons h₂).resolve_right fun ⟨b, _⟩ => by simp [br] at b
      obtain ⟨ok₁, ok₂, st, sp⟩ := ih len' (PublicAgree.tail agree) hl₁ hl₂
      refine ⟨ok₁.byRef br (entryParam_target ..), ok₂.byRef br (entryParam_target ..), ?_, ?_⟩
      · rw [targetCells_byRef br]; exact same_cons same st
      · rw [pcells]; exact same_cons (fun pub => by rw [same pub]) sp
    · obtain ⟨-, l₂, hl₂, rfl⟩ := (entryCells_cons h₂).resolve_left fun ⟨b, _⟩ => by simp [br] at b
      obtain ⟨ok₁, ok₂, st, sp⟩ := ih len' (PublicAgree.tail agree) hl₁ hl₂
      refine ⟨ok₁.byVal br, ok₂.byVal br, ?_, ?_⟩
      · rw [targetCells_byVal br]; exact st
      · rw [pcells]; exact same_cons same sp

/-- What cells hold, level by level from the oldest: a cell without references holds a value
without one, and a reference or slice points into an older cell that holds no reference and has
its label. This is a `Prop`. -/
def LevelsOk (cs : List Cell) (vs : List Val) : Prop :=
  ∀ (lvl : Nat) (c : Cell) (v : Val), cs[lvl]? = some c → vs[lvl]? = some v →
    (c.ref = false → refFree v = true) ∧
    (c.ref = true → ∃ path, v.target = some path ∧ path.root < lvl ∧
      cs[path.root]? = some ⟨c.secret, false⟩)

theorem holds_levels {cs : List Cell} {vs : List Val} {w : World} {n : Nat}
    (len : vs.length = cs.length) (ok : LevelsOk cs vs) : Holds cs.reverse ⟨vs.reverse, w, n⟩ := by
  refine ⟨by simp [len], fun idx c v hc hv => ?_⟩
  have lt : idx < cs.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
  rw [List.getElem?_reverse (by simpa using lt)] at hc
  rw [List.getElem?_reverse (by simpa [len] using lt), len] at hv
  obtain ⟨free, ref⟩ := ok _ c v hc hv
  refine ⟨free, fun r => ?_⟩
  obtain ⟨path, points, below, label⟩ := ref r
  refine ⟨path, points, by simp; omega, ?_⟩
  rw [List.getElem?_reverse (by simp; omega), List.length_reverse,
    show cs.length - 1 - (cs.length - 1 - path.root) = path.root by omega]
  exact label

theorem rel_levels {labels : Callee → Option FnLabels} {cs : List Cell} {vs₁ vs₂ : List Val}
    {w₁ w₂ : World} (len₁ : vs₁.length = cs.length) (len₂ : vs₂.length = cs.length)
    (ok₁ : LevelsOk cs vs₁) (ok₂ : LevelsOk cs vs₂)
    (same : ∀ (lvl : Nat) (c : Cell), cs[lvl]? = some c → c.secret = false → vs₁[lvl]? = vs₂[lvl]?)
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
    exact ⟨fun _ => free v (ok.target v (List.mem_of_getElem? hv)), fun r => by simp_all⟩
  · rw [List.getElem?_append_right (by omega)] at hc
    rw [List.getElem?_append_right (by rw [ok.targets]; omega), ok.targets] at hv
    obtain ⟨byVal, ref⟩ := ok.param _ c v hc hv
    refine ⟨fun r => free v (byVal r), fun r => ?_⟩
    obtain ⟨j, points, hj⟩ := ref r
    have jlt : j < (targetCells tys secret).length := (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨_, points, by simp; omega, ?_⟩
    simp only [Nat.zero_add]
    rw [List.getElem?_append_left jlt]
    exact hj

/-- **Two runs' stores at entry are related**: the stores a function's body starts from, for two
calls whose arguments agree on the public parameters and hold no reference, are related at the
labels the check gives the entry cells. -/
theorem start_rel {labels : Callee → Option FnLabels} {tys : List Ty} {secret : List Bool}
    {args₁ args₂ : List Val} {e₁ e₂ : EntryCells} {w₁ w₂ : World} (len : secret.length = tys.length)
    (agree : PublicAgree secret args₁ args₂) (free₁ : ∀ v ∈ args₁, refFree v = true)
    (free₂ : ∀ v ∈ args₂, refFree v = true) (h₁ : Core.entryCells tys args₁ 0 = some e₁)
    (h₂ : Core.entryCells tys args₂ 0 = some e₂)
    (world : publicTrace labels w₁ = publicTrace labels w₂) :
    Rel labels (LabelCheck.entryCells tys secret)
      ⟨e₁.params.reverse ++ e₁.targets.reverse, w₁, 0⟩ ⟨e₂.params.reverse ++ e₂.targets.reverse, w₂, 0⟩ := by
  obtain ⟨ok₁, ok₂, st, sp⟩ := entry_rel len agree h₁ h₂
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
        have head := same 0 ⟨s, false⟩ (by rw [targetCells_byRef br]; rfl)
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
    exact hc) pub
  have jlt' : j < (targetCells tys secret).length + (paramCells tys secret).length := by omega
  simp only [State.cellAt, l₁, l₂, jlt', ↓reduceIte]
  exact label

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
  obtain ⟨plen, hfinals, out, hbody, hval⟩ := fnAt_ok hat
  generalize (fun v => ((List.range own.vars).map inst).getD v false) = inst' at hbody hval ⊢
  intro o₁ o₂ args₁ args₂ w₁ w₂ r₁ r₂ agree trace pub free₁ free₂ m₁ m₂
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
    (start_rel len pub free₁ free₂ he₁ he₂ trace) hx₁ hx₂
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

end Millipede.LabelSound
