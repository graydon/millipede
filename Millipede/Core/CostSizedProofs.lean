module

public import Millipede.Core.CostSized

/-!
# The steps of a run stay within the bound in the sizes of the arguments

`Exp.eval_keeps_facts` proves that a term passing `Exp.keeps` preserves leaf `Facts`, via
`Exp.eval_keepsField_facts` which preserves `FieldFacts` and `RefInfos` across safe assignments
and exclusive calls. `Exp.eval_steps_sizedField` proves that the steps of every run of a term stay
within `Exp.sizedField`, with `Exp.iterate_steps_le` and `loop_steps_sizedField` counting loop
iterations bounded by the facts. `Fn.steps_le_sized` applies it to a function's body from its entry
cells, whose facts `entryFacts_hold` and `entryRefInfos_hold` give.
-/

namespace Millipede.Core

/-! ## The facts survive a term that keeps them -/

private theorem FieldFact.sizeOf_lt_of_mem :
    ∀ {fs : List FieldFact} {f : FieldFact}, f ∈ fs → sizeOf f < sizeOf (FieldFact.fields fs)
  | _ :: _, _, .head _ => by simp; omega
  | _ :: _, _, .tail _ h => by
    have := FieldFact.sizeOf_lt_of_mem h
    simp at this ⊢; omega

/-- Whether a value satisfies a `FieldFact` as `ok` reads each leaf bound. -/
@[expose] public def FieldOk (ok : SizeLin → Val → Prop) : FieldFact → Val → Prop
  | .leaf (some b), v => ok b v
  | .leaf none, _ => True
  | .fields fs, .agg vs =>
    ∀ (k : Nat) (_ : k < fs.length) (w : Val), vs[k]? = some w → FieldOk ok fs[k] w
  | .fields _, _ => True
termination_by f => sizeOf f
decreasing_by exact FieldFact.sizeOf_lt_of_mem (List.getElem_mem ‹_›)

attribute [local simp] FieldOk

/-- The cells hold what the `FieldFacts` say, as `ok` reads each leaf bound. -/
@[expose] public def FieldFactsHold (ok : SizeLin → Val → Prop) (ff : FieldFacts)
    (cells : List Val) : Prop :=
  ∀ (i : Nat) (f : FieldFact) (v : Val), ff[i]? = some f → cells[i]? = some v → FieldOk ok f v

private theorem FactsHold.toField {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) : FieldFactsHold ok (facts.map FieldFact.leaf) cells := by
  intro i f v hf hv
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hf
  obtain ⟨o, ho, rfl⟩ := hf
  cases o with
  | none => simp [FieldOk]
  | some b => simpa [FieldOk] using holds i b v ho hv

private theorem FieldFactsHold.toFacts {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FieldFactsHold ok (facts.map FieldFact.leaf) cells) : FactsHold ok facts cells := by
  intro i b v hb hv
  simpa [FieldOk] using holds i (.leaf (some b)) v (by simp [hb]) hv

public theorem FactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) : FactsHold ok [] cells :=
  fun _ _ _ h => by simp at h

private theorem FieldFactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) :
    FieldFactsHold ok [] cells :=
  fun _ _ _ h => by simp at h

/-- A new cell satisfying its `FieldFact` keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.push {ok : SizeLin → Val → Prop} {ff : FieldFacts}
    {cells : List Val} {f : FieldFact} {v : Val} (holds : FieldFactsHold ok ff cells)
    (here : FieldOk ok f v) : FieldFactsHold ok (f :: ff) (v :: cells) :=
  fun i f' w known found => by
  cases i with
  | zero => cases known; cases found; exact here
  | succ i => exact holds i f' w known found

private theorem FieldFactsHold.push_none {ok : SizeLin → Val → Prop} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold ok ff cells) (v : Val) :
    FieldFactsHold ok (.leaf none :: ff) (v :: cells) :=
  holds.push (by simp [FieldOk])

/-- Removing the innermost cell keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.tail {ok : SizeLin → Val → Prop} {f : FieldFact} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold ok (f :: ff) cells) :
    FieldFactsHold ok ff cells.tail := fun i f' w known found => by
  cases cells with
  | nil => cases found
  | cons _ _ => exact holds (i + 1) f' w known found

/-- A new cell no larger than what its fact says keeps the facts. -/
public theorem FactsHold.push {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    {fact : Option SizeLin} {v : Val} (holds : FactsHold ok facts cells)
    (here : ∀ b, fact = some b → ok b v) : FactsHold ok (fact :: facts) (v :: cells) :=
  fun i k w known found => by
  cases i with
  | zero => cases known; cases found; exact here k rfl
  | succ i => exact holds i k w known found

/-- A new cell of which nothing is known keeps the facts of the cells below it. -/
public theorem FactsHold.push_none {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) (v : Val) : FactsHold ok (none :: facts) (v :: cells) :=
  holds.push fun _ h => by cases h

/-- Removing the innermost cell keeps the facts of the cells below it. -/
public theorem FactsHold.tail {ok : SizeLin → Val → Prop} {fact : Option SizeLin} {facts : Facts}
    {cells : List Val} (holds : FactsHold ok (fact :: facts) cells) :
    FactsHold ok facts cells.tail := fun i k w known found => by
  cases cells with
  | nil => cases found
  | cons _ _ => exact holds (i + 1) k w known found

/-- Writing a part of a value keeps the value's size. -/
public theorem Val.set_cons_size {v v' new : Val} {k : Nat} {rest : List Nat}
    (h : v.set (k :: rest) new = some v') : v'.size = v.size := by
  cases v <;> simp only [Val.set, reduceCtorEq] at h; (repeat' split at h) <;> cases h;
  simp only [Val.size, List.length_set]

/-- Writing a part of a value keeps what `ok` says of it. This is a `Prop`. -/
@[expose] public def PartsKeep (ok : SizeLin → Val → Prop) : Prop :=
  ∀ (b : SizeLin) (v v' new : Val) (k : Nat) (rest : List Nat),
    v.set (k :: rest) new = some v' → ok b v → ok b v'

/-- Writing a part of a value keeps its size. -/
private theorem sizeOk_set {sizes : List Nat} : PartsKeep (SizeOk sizes) := fun _ _ _ _ _ _ changed ok => by
  simp only [SizeOk, Val.set_cons_size changed]; exact ok

/-- Writing a part of a value preserves `FieldOk` when `keepsAt` allows the selector. -/
private theorem FieldOk.set {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok) :
    ∀ (f : FieldFact) (sel : List Nat) (v v' new : Val),
      f.keepsAt sel = true → v.set sel new = some v' → FieldOk ok f v → FieldOk ok f v'
  | .leaf none, _, _, _, _, _, _, _ => by simp [FieldOk]
  | .leaf (some _), [], _, _, _, keeps, _, _ => by simp [FieldFact.keepsAt] at keeps
  | .leaf (some b), k :: rest, v, v', new, _, hset, hok => by
    simpa [FieldOk] using okSet b v v' new k rest hset (by simpa [FieldOk] using hok)
  | .fields _, [], _, _, _, keeps, _, _ => by simp [FieldFact.keepsAt] at keeps
  | .fields fs, k :: rest, v, v', new, keeps, hset, hok => by
    cases v <;> simp only [Val.set, reduceCtorEq] at hset
    rename_i elems
    split at hset <;> try contradiction
    next hk =>
      split at hset <;> try contradiction
      next w' hw' =>
        cases hset
        simp only [FieldOk] at hok ⊢
        intro k' hk' w hw
        simp only [List.getElem?_set] at hw
        split at hw
        · rename_i heq
          subst heq
          split at hw <;> cases hw
          simp only [FieldFact.keepsAt] at keeps
          have hget : fs.getD k (.leaf none) = fs[k] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
          rw [hget] at keeps
          exact FieldOk.set okSet fs[k] rest _ w' new keeps hw' (hok k hk' _ ‹_›)
        · exact hok k' hk' w hw
termination_by f => sizeOf f
decreasing_by exact FieldFact.sizeOf_lt_of_mem (List.getElem_mem hk')

private theorem FieldFact.keepsAt_snoc (k : Nat) :
    ∀ (sel : List Nat) (f : FieldFact), f.keepsAt sel = true → f.keepsAt (sel ++ [k]) = true
  | [], .leaf none, _ => rfl
  | [], .leaf (some _), h => by simp [FieldFact.keepsAt] at h
  | [], .fields _, h => by simp [FieldFact.keepsAt] at h
  | _ :: _, .leaf none, _ => rfl
  | _ :: _, .leaf (some _), _ => rfl
  | j :: rest, .fields fs, h => by
    simp only [List.cons_append, FieldFact.keepsAt] at h ⊢
    exact FieldFact.keepsAt_snoc k rest (fs.getD j (.leaf none)) h

private theorem Val.set_cons_agg {elems : List Val} {v' new : Val} {k : Nat} {rest : List Nat}
    (h : (Val.agg elems).set (k :: rest) new = some v') : ∃ elems', v' = .agg elems' := by
  simp only [Val.set] at h; (repeat' split at h) <;> cases h; exact ⟨_, rfl⟩

/-- A safe path for a write: when `anyVal` is true, arbitrary values may be written (`.assign`
or `.ref` write-back); when `anyVal` is false, only `.agg` values may be written (`.slice`
write-back). Survives pushing any `FieldFact` (including `.fields`). -/
private def SafePath (anyVal : Bool) (info : RefInfos) (ff : FieldFacts) (n : Nat)
    (path : Path) : Prop :=
  path.root < n ∧
    (ff.getD (n - 1 - path.root) (.leaf none)).keepsAt path.sel = true ∧
    (anyVal = true → path.sel = [] → info.getD (n - 1 - path.root) .unknown = .unknown) ∧
    info.getD (n - 1 - path.root) .unknown ≠ .safeRef

/-- Whether a write of `v` at `path` preserves `ff` and `info`. -/
private def CanWrite (info : RefInfos) (ff : FieldFacts) (n : Nat) (path : Path) (v : Val) : Prop :=
  (∃ anyVal, SafePath anyVal info ff n path ∧ (anyVal = false → ∃ elems, v = .agg elems)) ∨
    (path.sel ≠ [] ∧ ff.all (·.isLeaf) = true)

/-- What `RefInfo` asserts of a cell's value. -/
private def RefInfoOk (info : RefInfos) (ff : FieldFacts) (n : Nat) : RefInfo → Val → Prop
  | .unknown, _ => True
  | .safeRef, v =>
    (∃ path, v = .ref path ∧ SafePath true info ff n path) ∨
      (∃ array start len, v = .slice array start len ∧ SafePath false info ff n array)
  | .localArr, v => ∃ elems, v = .agg elems

/-- Every cell satisfies its `RefInfo` assertion. -/
private def RefInfoHold (info : RefInfos) (ff : FieldFacts) (cells : List Val) : Prop :=
  ∀ (j : Nat) (v : Val), cells[j]? = some v → RefInfoOk info ff cells.length (info.getD j .unknown) v

/-- `ff'` asserts at most what `ff` asserts (each entry is `.leaf none` or matches `ff`). -/
private def FieldFactsLe (ff' ff : FieldFacts) : Prop :=
  ∀ (i : Nat) (f' : FieldFact), ff'[i]? = some f' → f' = FieldFact.leaf none ∨ ff[i]? = some f'

/-- `info'` asserts at most what `info` asserts (each entry is `.unknown` or matches `info`). -/
private def RefInfosLe (info' info : RefInfos) : Prop :=
  ∀ i, info'.getD i .unknown = .unknown ∨ info'.getD i .unknown = info.getD i .unknown

private theorem FieldFactsHold.mono {ok : SizeLin → Val → Prop} {ff' ff : FieldFacts}
    {cells : List Val} (hle : FieldFactsLe ff' ff) (holds : FieldFactsHold ok ff cells) :
    FieldFactsHold ok ff' cells := fun i f' v hf' hv => by
  rcases hle i f' hf' with rfl | hff
  · simp
  · exact holds i f' v hff hv

private theorem keepsAt_mono {ff' ff : FieldFacts} {i : Nat} {sel : List Nat}
    (hff : FieldFactsLe ff' ff) (hk : (ff.getD i (.leaf none)).keepsAt sel = true) :
    (ff'.getD i (.leaf none)).keepsAt sel = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : ff'[i]? with
  | none => simp [FieldFact.keepsAt]
  | some f' =>
    rcases hff i f' hget with rfl | h0
    · simp [FieldFact.keepsAt]
    · simpa [List.getD_eq_getElem?_getD, h0] using hk

private theorem SafePath.mono {anyVal : Bool} {info' info : RefInfos} {ff' ff : FieldFacts}
    {n : Nat} {path : Path} (hri : RefInfosLe info' info) (hff : FieldFactsLe ff' ff)
    (h : SafePath anyVal info ff n path) : SafePath anyVal info' ff' n path :=
  ⟨h.1, keepsAt_mono hff h.2.1,
    fun ha hs => (hri _).elim id fun heq => heq.trans (h.2.2.1 ha hs),
    (hri _).elim (fun hu => by rw [hu]; decide) fun heq => heq ▸ h.2.2.2⟩

private theorem RefInfoHold.mono {info' info : RefInfos} {ff' ff : FieldFacts} {cells : List Val}
    (hri : RefInfosLe info' info) (hff : FieldFactsLe ff' ff)
    (holds : RefInfoHold info ff cells) : RefInfoHold info' ff' cells := fun j v hv => by
  rcases hri j with hu | heq
  · rw [hu]; trivial
  · rw [heq]; have h := holds j v hv
    cases hget : info.getD j .unknown <;> rw [hget] at h
    · trivial
    · rcases h with ⟨p, rfl, hp⟩ | ⟨a, s, l, rfl, ha⟩
      · exact .inl ⟨p, rfl, hp.mono hri hff⟩
      · exact .inr ⟨a, s, l, rfl, ha.mono hri hff⟩
    · exact h

private theorem SafePath.extend {anyVal : Bool} {info : RefInfos} {ff : FieldFacts} {n : Nat}
    {path : Path} (k : Nat) (h : SafePath anyVal info ff n path) :
    SafePath true info ff n { path with sel := path.sel ++ [k] } :=
  ⟨h.1, FieldFact.keepsAt_snoc k _ _ h.2.1, fun _ hs => by simp at hs, h.2.2.2⟩

private theorem SafePath.push {anyVal : Bool} {info : RefInfos} {ff : FieldFacts} {n : Nat}
    {path : Path} (r₀ : RefInfo) (f₀ : FieldFact) (h : SafePath anyVal info ff n path) :
    SafePath anyVal (r₀ :: info) (f₀ :: ff) (n + 1) path := by
  have hlt := h.1
  have hidx : n + 1 - 1 - path.root = (n - 1 - path.root) + 1 := by omega
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> simp only [hidx, List.getD_cons_succ]
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem RefInfoOk.push {info : RefInfos} {ff : FieldFacts} {n : Nat}
    (r₀ : RefInfo) (f₀ : FieldFact) {r : RefInfo} {v : Val}
    (h : RefInfoOk info ff n r v) : RefInfoOk (r₀ :: info) (f₀ :: ff) (n + 1) r v := by
  cases r with
  | unknown => trivial
  | safeRef =>
    rcases h with ⟨p, rfl, hp⟩ | ⟨a, s, l, rfl, ha⟩
    · exact .inl ⟨p, rfl, hp.push r₀ f₀⟩
    · exact .inr ⟨a, s, l, rfl, ha.push r₀ f₀⟩
  | localArr => exact h

private theorem RefInfoHold.push {info : RefInfos} {ff : FieldFacts} {cells : List Val}
    {r₀ : RefInfo} (f₀ : FieldFact) {v₀ : Val} (holds : RefInfoHold info ff cells)
    (here : RefInfoOk info ff cells.length r₀ v₀) :
    RefInfoHold (r₀ :: info) (f₀ :: ff) (v₀ :: cells) := fun j v hv => by
  cases j with
  | zero => cases hv; exact here.push r₀ f₀
  | succ j => exact (holds j v hv).push r₀ f₀

private theorem RefInfoHold.push_none {info : RefInfos} {ff : FieldFacts} {cells : List Val}
    {v₀ : Val} (holds : RefInfoHold info ff cells) :
    RefInfoHold (.unknown :: info) (.leaf none :: ff) (v₀ :: cells) :=
  holds.push (.leaf none) trivial

/-- A state transition preserves `FieldFactsHold ok ff`, cell count, `RefInfoHold`, and every
`.safeRef` cell. This is proof-only evidence. -/
private structure StatePreserved (ok : SizeLin → Val → Prop) (info : RefInfos) (ff : FieldFacts)
    (before after : State) : Prop where
  /-- the field facts still hold of the resulting cells -/
  facts : FieldFactsHold ok ff after.cells
  /-- the number of cells is unchanged -/
  len : after.cells.length = before.cells.length
  /-- the reference and array shape facts still hold -/
  refs : RefInfoHold info ff after.cells
  /-- every `.safeRef` cell is unchanged -/
  safeEq : ∀ j, info.getD j .unknown = .safeRef → after.cells[j]? = before.cells[j]?

private theorem StatePreserved.refl {ok : SizeLin → Val → Prop} {info : RefInfos} {ff : FieldFacts}
    {st : State} (holds : FieldFactsHold ok ff st.cells) (rHolds : RefInfoHold info ff st.cells) :
    StatePreserved ok info ff st st :=
  ⟨holds, rfl, rHolds, fun _ _ => rfl⟩

private theorem StatePreserved.trans {ok : SizeLin → Val → Prop} {info : RefInfos} {ff : FieldFacts}
    {st₁ st₂ st₃ : State} (p₁ : StatePreserved ok info ff st₁ st₂)
    (p₂ : StatePreserved ok info ff st₂ st₃) : StatePreserved ok info ff st₁ st₃ :=
  ⟨p₂.facts, p₂.len.trans p₁.len, p₂.refs, fun j hj => (p₂.safeEq j hj).trans (p₁.safeEq j hj)⟩

private theorem StatePreserved.tick {ok : SizeLin → Val → Prop} {info : RefInfos} {ff : FieldFacts}
    {st₁ st₂ : State} (p : StatePreserved ok info ff st₁.tick st₂) :
    StatePreserved ok info ff st₁ st₂ :=
  ⟨p.facts, p.len, p.refs, p.safeEq⟩

private theorem StatePreserved.pop {ok : SizeLin → Val → Prop} {info : RefInfos} {r₀ : RefInfo}
    {ff : FieldFacts} {st : State} {v : Val} {o : Outcome}
    (rHolds : RefInfoHold info ff st.cells)
    (p : StatePreserved ok (r₀ :: info) (.leaf none :: ff) (st.push v) o.state) :
    StatePreserved ok info ff st o.pop.state := by
  have hlen := p.len
  have hlen' : o.pop.state.cells.length = st.cells.length := by
    simp [Outcome.pop, State.pop, State.push] at hlen ⊢; omega
  have hsafe : ∀ j, info.getD j .unknown = .safeRef → o.pop.state.cells[j]? = st.cells[j]? := by
    intro j hj
    cases hc : o.state.cells with
    | nil => simp [hc, State.push] at hlen
    | cons _ _ =>
      have h := p.safeEq (j + 1) (by simpa [List.getD_cons_succ] using hj)
      simpa [Outcome.pop, State.pop, hc, State.push] using h
  refine ⟨p.facts.tail, hlen', fun j w hw => ?_, hsafe⟩
  cases hri : info.getD j .unknown with
  | unknown => trivial
  | safeRef => rw [hsafe j hri] at hw; rw [hlen']; exact hri ▸ rHolds j w hw
  | localArr =>
    cases hc : o.state.cells with
    | nil => simp [Outcome.pop, State.pop, hc] at hw
    | cons _ _ =>
      have h := p.refs (j + 1) w (by simpa [Outcome.pop, State.pop, hc] using hw)
      rw [List.getD_cons_succ, hri] at h; exact h

/-- Writing a value allowed by `CanWrite` preserves `FieldFactsHold`, cell count, `RefInfoHold`,
and every `.safeRef` cell. -/
private theorem FieldFactsHold.set {ok : SizeLin → Val → Prop} {info : RefInfos}
    {ff : FieldFacts} {st st' : State} {path : Path} {v : Val}
    (okSet : PartsKeep ok) (holds : FieldFactsHold ok ff st.cells)
    (rHolds : RefInfoHold info ff st.cells) (written : st.set path v = some st')
    (allowed : CanWrite info ff st.cells.length path v) :
    StatePreserved ok info ff st st' := by
  unfold State.set State.cellAt at written
  (split at written <;> try contradiction); rename_i inBounds
  (split at written <;> try contradiction); rename_i cell' changed
  cases written
  split at inBounds <;> try contradiction
  have hsafe : ∀ j, info.getD j .unknown = .safeRef →
      (st.cells.set (st.cells.length - 1 - path.root) cell')[j]? = st.cells[j]? := by
    intro j hj
    simp only [List.getElem?_set]; split
    · rename_i same
      have hidx : st.cells.length - 1 - path.root = j := by omega
      rcases allowed with ⟨_, ⟨_, _, _, hns⟩, _⟩ | ⟨hne, _⟩
      · exact absurd (hidx ▸ hj) hns
      · obtain ⟨k', rest, hsel'⟩ := List.exists_cons_of_ne_nil hne
        rw [hsel'] at changed; rw [hidx] at inBounds
        have hrj := rHolds j _ inBounds; rw [hj] at hrj
        rcases hrj with ⟨_, hp, _⟩ | ⟨_, _, _, hp, _⟩ <;> (rw [hp] at changed; simp only [Val.set, reduceCtorEq] at changed)
    · rfl
  refine ⟨?_, List.length_set, ?_, hsafe⟩
  · intro i f w known at'
    simp only [List.getElem?_set] at at'; split at at'
    · rename_i same; subst same
      split at at' <;> try contradiction
      cases at'
      rcases allowed with ⟨_, ⟨_, hk, _, _⟩, _⟩ | ⟨hsel, hleaf⟩
      · have hget : ff.getD (st.cells.length - 1 - path.root) (.leaf none) = f := by
          simp [List.getD_eq_getElem?_getD, known]
        rw [hget] at hk; exact FieldOk.set okSet f path.sel _ cell' v hk changed (holds _ f _ known inBounds)
      · obtain ⟨hilen, hfeq⟩ := List.getElem?_eq_some_iff.mp known
        have hfl : f.isLeaf = true := List.all_eq_true.mp hleaf f (hfeq ▸ List.getElem_mem hilen)
        cases f with
        | fields _ => cases hfl
        | leaf b =>
          obtain ⟨k', rest, hsel'⟩ := List.exists_cons_of_ne_nil hsel
          rw [hsel'] at changed
          exact FieldOk.set okSet (.leaf b) (k' :: rest) _ cell' v (by cases b <;> rfl) changed
            (holds _ _ _ known inBounds)
    · exact holds i f w known at'
  · intro j w hw
    cases hri : info.getD j .unknown with
    | unknown => trivial
    | safeRef => rw [hsafe j hri] at hw; rw [List.length_set]; exact hri ▸ rHolds j w hw
    | localArr =>
      simp only [List.getElem?_set] at hw; split at hw
      · rename_i same
        split at hw <;> try contradiction
        cases hw
        have hidx : st.cells.length - 1 - path.root = j := by omega
        rw [hidx] at inBounds
        obtain ⟨elems, heq⟩ : RefInfoOk info ff st.cells.length .localArr _ := hri ▸ rHolds j _ inBounds
        subst heq
        cases hsel : path.sel with
        | cons k' rest => rw [hsel] at changed; exact Val.set_cons_agg changed
        | nil =>
          rw [hsel] at changed; simp only [Val.set, Option.some.injEq] at changed; subst changed
          rcases allowed with ⟨anyVal, ⟨_, _, hnil, _⟩, hagg⟩ | ⟨hne, _⟩
          · cases anyVal
            · exact hagg rfl
            · rw [hidx] at hnil; rw [hnil rfl hsel] at hri; cases hri
          · exact absurd hsel hne
      · rw [List.length_set]; exact hri ▸ rHolds j w hw

private theorem RefInfoHold.get_ref {info : RefInfos} {ff : FieldFacts} {cells : List Val}
    {i : Nat} {path : Path} (rHolds : RefInfoHold info ff cells)
    (hc : cells[i]? = some (.ref path)) (hri : info.getD i .unknown = .safeRef) :
    SafePath true info ff cells.length path := by
  have h := rHolds i _ hc; rw [hri] at h
  rcases h with ⟨_, heq, hp⟩ | ⟨_, _, _, heq, _⟩ <;> cases heq; exact hp

private theorem RefInfoHold.get_slice {info : RefInfos} {ff : FieldFacts} {cells : List Val}
    {i : Nat} {arr : Path} {start len : Nat} (rHolds : RefInfoHold info ff cells)
    (hc : cells[i]? = some (.slice arr start len)) (hri : info.getD i .unknown = .safeRef) :
    SafePath false info ff cells.length arr := by
  have h := rHolds i _ hc; rw [hri] at h
  rcases h with ⟨_, heq, _⟩ | ⟨_, _, _, heq, ha⟩ <;> cases heq; exact ha

private theorem RefInfoHold.get_agg {info : RefInfos} {ff : FieldFacts} {cells : List Val}
    {i : Nat} {elems : List Val} (rHolds : RefInfoHold info ff cells)
    (hc : cells[i]? = some (.agg elems)) : info.getD i .unknown ≠ .safeRef := by
  intro hri; have h := rHolds i _ hc; rw [hri] at h
  rcases h with ⟨_, heq, _⟩ | ⟨_, _, _, heq, _⟩ <;> cases heq

private theorem RefInfoHold.get_slice_not_local {info : RefInfos} {ff : FieldFacts}
    {cells : List Val} {i : Nat} {arr : Path} {start len : Nat}
    (rHolds : RefInfoHold info ff cells) (hc : cells[i]? = some (.slice arr start len)) :
    info.getD i .unknown ≠ .localArr := by
  intro hri; have h := rHolds i _ hc; rw [hri] at h; obtain ⟨_, heq⟩ := h; cases heq

private theorem placeRootSel?_resolve {width : Width} {st : State} :
    ∀ {p : Place} {i : Nat} {sel : List Nat} {path : Path},
      placeRootSel? p = some (i, sel) → p.resolve width st = some path →
        i < st.cells.length ∧ path = ⟨st.cells.length - 1 - i, sel⟩
  | .var j, i, sel, path, hrs, resolved => by
    cases hrs; simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
    exact ⟨‹_›, rfl⟩
  | .field base k, i, sel, path, hrs, resolved => by
    simp only [placeRootSel?, Option.map_eq_some_iff] at hrs
    obtain ⟨⟨i', sel'⟩, hrs', heq⟩ := hrs; cases heq
    simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
    obtain ⟨hlt, rfl⟩ := placeRootSel?_resolve hrs' ‹_›
    exact ⟨hlt, rfl⟩
  | .index _ _, _, _, _, hrs, _ | .deref _, _, _, _, hrs, _ => by cases hrs

private theorem state_get_var {st : State} {i : Nat} {v : Val} (hlt : i < st.cells.length)
    (hget : st.get ⟨st.cells.length - 1 - i, []⟩ = some v) : st.cells[i]? = some v := by
  simp only [State.get, State.cellAt] at hget
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega] at hget
  cases hc : st.cells[i]? with
  | none => simp [hc] at hget
  | some w => simp [hc, Val.get] at hget; subst hget; rfl

/-- A place that `placeCleanSafe` allows resolves to a `SafePath true`. -/
private theorem placeCleanSafe_resolve {width : Width} {st : State} {info : RefInfos}
    {ff : FieldFacts} (rHolds : RefInfoHold info ff st.cells) :
    ∀ {p : Place} {path : Path},
      placeCleanSafe info ff p = true → p.resolve width st = some path →
        SafePath true info ff st.cells.length path
  | .var i, path, keeps, resolved => by
    simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
    simp only [placeCleanSafe, Bool.and_eq_true, beq_iff_eq] at keeps
    have hinv : st.cells.length - 1 - (st.cells.length - 1 - i) = i := by omega
    refine ⟨by dsimp; omega, by dsimp; rw [hinv]; exact keeps.1,
      fun _ _ => by dsimp; rw [hinv]; exact keeps.2,
      by dsimp; rw [hinv, keeps.2]; decide⟩
  | .field base k, path, keeps, resolved => by
    simp only [placeCleanSafe, Bool.or_eq_true] at keeps
    rcases keeps with hbase | hroot
    · simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
      exact (placeCleanSafe_resolve rHolds hbase ‹_›).extend k
    · split at hroot <;> try contradiction
      rename_i i sel hrs
      simp only [Bool.and_eq_true, bne_iff_ne] at hroot
      obtain ⟨hlt, rfl⟩ := placeRootSel?_resolve hrs resolved
      have hinv : st.cells.length - 1 - (st.cells.length - 1 - i) = i := by omega
      have hne : sel ≠ [] := by
        simp only [placeRootSel?, Option.map_eq_some_iff] at hrs
        obtain ⟨⟨_, _⟩, _, heq⟩ := hrs; cases heq; simp
      exact ⟨by dsimp; omega, by simpa [hinv] using hroot.1, fun _ hs => absurd hs hne,
        by simpa [hinv] using hroot.2⟩
  | .index (.var i) _, path, keeps, resolved => by
    simp only [Place.resolve] at resolved; split at resolved <;> try contradiction
    next bp idx hbp _ =>
      split at hbp <;> cases hbp
      split at resolved <;> try contradiction
      · split at resolved <;> cases resolved
        next hget _ =>
          have hns := rHolds.get_agg (state_get_var ‹_› hget)
          simp only [placeCleanSafe] at keeps
          cases hri : info.getD i .unknown <;> rw [hri] at keeps
          · cases keeps
          · exact absurd hri hns
          · have hinv : st.cells.length - 1 - (st.cells.length - 1 - i) = i := by omega
            refine ⟨by dsimp; omega, ?_, fun _ h => by simp at h, by dsimp; rw [hinv, hri]; decide⟩
            dsimp only; rw [hinv]
            cases hf : ff.getD i (.leaf none) with
            | leaf ob => cases ob <;> rfl
            | fields _ => rw [hf] at keeps; cases keeps
      · split at resolved <;> cases resolved
        next hget _ =>
          have hnl := rHolds.get_slice_not_local (state_get_var ‹_› hget)
          simp only [placeCleanSafe] at keeps
          cases hri : info.getD i .unknown <;> rw [hri] at keeps
          · cases keeps
          · exact (rHolds.get_slice (state_get_var ‹_› hget) hri).extend _
          · exact absurd hri hnl
  | .deref (.var i), path, keeps, resolved => by
    simp only [placeCleanSafe, beq_iff_eq] at keeps
    simp only [Place.resolve] at resolved; split at resolved <;> try contradiction
    next bp hbp =>
      split at hbp <;> cases hbp
      split at resolved <;> try contradiction
      next hget => cases resolved; exact rHolds.get_ref (state_get_var ‹_› hget) keeps
  | .index (.field _ _) _, _, keeps, _ | .index (.index _ _) _, _, keeps, _ |
    .index (.deref _) _, _, keeps, _ | .deref (.field _ _), _, keeps, _ |
    .deref (.index _ _), _, keeps, _ | .deref (.deref _), _, keeps, _ => by cases keeps

/-- A place that `placeKeepsField` allows resolves to a `CanWrite` path. -/
private theorem placeKeepsField_resolve {width : Width} {st : State} {info : RefInfos}
    {ff : FieldFacts} (rHolds : RefInfoHold info ff st.cells) {p : Place} {path : Path}
    (keeps : placeKeepsField info ff p = true) (resolved : p.resolve width st = some path) (v : Val) :
    CanWrite info ff st.cells.length path v := by
  rcases Bool.or_eq_true _ _ |>.mp keeps with hc | he
  · exact .inl ⟨true, placeCleanSafe_resolve rHolds hc resolved, by simp⟩
  · cases p with
    | field _ _ =>
      simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
      exact .inr ⟨by simp, he⟩
    | index _ _ =>
      simp only [Place.resolve] at resolved; (repeat' split at resolved) <;> cases resolved
      all_goals exact .inr ⟨List.append_ne_nil_of_right_ne_nil _ nofun, he⟩
    | var _ | deref _ => cases he

/-- Iterating a loop body that keeps an invariant of the state keeps it. -/
private theorem Exp.iterate_invariant {body : Nat → State → Option Outcome} {P : State → Prop}
    (keeps : ∀ i st out, P st → body i st = some out → P out.state) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      P st → Exp.iterate body count counter st = some out → P out.state
  | 0, _, _, _, holds, h => by cases h; exact holds
  | count + 1, counter, st, out, holds, h => by
    simp only [Exp.iterate] at h; split at h <;> try contradiction
    all_goals have first := keeps _ _ _ holds ‹_›
    all_goals
      first
      | (cases h; exact first)
      | exact Exp.iterate_invariant keeps count (counter + 1) _ out first h

private theorem letRefInfo_holds {ctx : Ctx} {info : RefInfos} {ff : FieldFacts} {bound : Exp}
    {st st' : State} {v : Val} (rHolds : RefInfoHold info ff st.cells)
    (hlen : st'.cells.length = st.cells.length)
    (ran : bound.eval ctx st = some ⟨.normal v, st'⟩) :
    RefInfoOk info ff st'.cells.length (letRefInfo info ff bound) v := by
  cases bound with
  | atom a =>
    cases a with
    | var j =>
      simp only [letRefInfo]
      obtain ⟨w, hw, heq⟩ := Option.map_eq_some_iff.mp ran; cases heq; rw [hlen]; exact rHolds j v hw
    | lit _ _ | unit => trivial
  | borrow _ p =>
    simp only [letRefInfo]
    obtain ⟨path, hres, heq⟩ := Option.map_eq_some_iff.mp ran; cases heq; rw [hlen]
    split
    · exact .inl ⟨path, rfl, placeCleanSafe_resolve rHolds ‹_› hres⟩
    · trivial
  | slice _ p _ _ =>
    cases p with
    | var j =>
      simp only [letRefInfo]; simp only [Exp.eval] at ran
      split at ran <;> try contradiction
      next path _ _ hres _ _ =>
        simp only [Place.resolve] at hres; split at hres <;> cases hres
        split at ran <;> try contradiction
        · split at ran <;> cases ran
          next hget _ =>
            have hns := rHolds.get_agg (state_get_var ‹_› hget)
            cases hri : info.getD j .unknown
            · exact trivial
            · exact absurd hri hns
            · dsimp only; split
              · rename_i hka
                have hinv : st.cells.length - 1 - (st.cells.length - 1 - j) = j := by omega
                rw [hlen]
                exact .inr ⟨_, _, _, rfl,
                  ⟨by dsimp; omega, by dsimp; rw [hinv]; exact hka, fun h => Bool.noConfusion h,
                    by dsimp; rw [hinv, hri]; decide⟩⟩
              · exact trivial
        · split at ran <;> cases ran
          next hget _ =>
            have hnl := rHolds.get_slice_not_local (state_get_var ‹_› hget)
            cases hri : info.getD j .unknown
            · exact trivial
            · exact .inr ⟨_, _, _, rfl, by simpa [hlen] using rHolds.get_slice (state_get_var ‹_› hget) hri⟩
            · exact absurd hri hnl
    | _ => trivial
  | mk ty _ =>
    cases ty with
    | arr _ _ =>
      obtain ⟨vs, _, heq⟩ := Option.map_eq_some_iff.mp ran; cases heq; exact ⟨vs, rfl⟩
    | _ => trivial
  | _ => trivial

private def SafeArgs (info : RefInfos) (ff : FieldFacts) (n : Nat) : List Ty → List Val → Prop
  | [], [] => True
  | ty :: tys, v :: vs =>
    (ty.isExclusive = true → RefInfoOk info ff n .safeRef v) ∧ SafeArgs info ff n tys vs
  | _, _ => False

private theorem passArgs_length {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed → vals.length = tys.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h
  | ty :: tys, v :: vs, _, h => by
    simp only [State.passArgs] at h; split at h <;> try contradiction
    simp only [List.length_cons, passArgs_length ‹_›]

private theorem safeArgs_of_callKeeps {width : Width} {info : RefInfos} {ff : FieldFacts}
    {cells : List Val} (rHolds : RefInfoHold info ff cells) :
    ∀ {tys : List Ty} {args : List Atom} {vals : List Val},
      callKeeps info tys args = true →
      args.mapM (Atom.eval width cells) = some vals →
      vals.length = tys.length →
      SafeArgs info ff cells.length tys vals
  | [], [], [], _, _, _ | [], _ :: _, [], _, _, _ => trivial
  | _ :: _, [], [], _, _, hlen | [], _ :: _, _ :: _, _, _, hlen => by cases hlen
  | _ :: _, [], _ :: _, _, h, _ | [], [], _ :: _, _, h, _ => by simp at h
  | ty :: tys, a :: as, v :: vs, ck, hmap, hlen => by
    simp only [callKeeps, Bool.and_eq_true] at ck
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmap
    obtain ⟨v', hv', vs', hvs', heqv⟩ := hmap; cases heqv
    refine ⟨fun hexcl => ?_, safeArgs_of_callKeeps rHolds ck.2 hvs' (by simp at hlen; exact hlen)⟩
    have hck := ck.1; simp only [hexcl, Bool.not_true, Bool.false_or] at hck
    cases a with
    | var j =>
      simp only [beq_iff_eq] at hck
      have hr := rHolds j v hv'; rw [hck] at hr; exact hr
    | lit _ _ | unit => cases hck

/-- Writing back the finals of a call whose exclusive arguments satisfy `SafeArgs` preserves
`FieldFactsHold`, `cells.length`, `RefInfoHold`, and `.safeRef` cells. -/
private theorem State.writeBack_safe {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {info : RefInfos} {ff : FieldFacts} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : State},
      SafeArgs info ff st.cells.length tys vals →
      FieldFactsHold ok ff st.cells → RefInfoHold info ff st.cells →
      st.writeBack tys vals finals = some st' →
        StatePreserved ok info ff st st'
  | [], [], [], _, _, _, holds, rHolds, h => by cases h; exact .refl holds rHolds
  | [], [], _ :: _, _, _, _, _, _, h | [], _ :: _, _, _, _, _, _, _, h |
    _ :: _, [], _, _, _, _, _, _, h => by cases h
  | ty :: tys, v :: vs, finals, st, st', ⟨hsa, hsaRest⟩, holds, rHolds, h => by
    simp only [State.writeBack] at h; split at h
    · rename_i hexcl
      cases finals with
      | nil => cases h
      | cons final rest =>
        dsimp only at h; split at h <;> try contradiction
        rename_i st1 hwa
        have p1 : StatePreserved ok info ff st st1 := by
          unfold State.writeArg at hwa
          rcases hsa hexcl with ⟨path, rfl, hp⟩ | ⟨array, start, len, rfl, ha⟩
          · exact FieldFactsHold.set okSet holds rHolds hwa (.inl ⟨true, hp, by simp⟩)
          · cases final <;> simp only [reduceCtorEq] at hwa
            (repeat' split at hwa) <;> try contradiction
            exact FieldFactsHold.set okSet holds rHolds hwa (.inl ⟨false, ha, fun _ => ⟨_, rfl⟩⟩)
        exact p1.trans (State.writeBack_safe okSet (by simpa [p1.len] using hsaRest) p1.facts p1.refs h)
    · exact State.writeBack_safe okSet hsaRest holds rHolds h

mutual
/-- **A term that keeps the field facts keeps them**: the cells it leaves satisfy `ff`, keep
their length, satisfy `info`, and leave every `.safeRef` cell unchanged. -/
private theorem Exp.eval_keepsField_facts (ctx : Ctx) {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) :
    ∀ (e : Exp) (info : RefInfos) (ff : FieldFacts) (st : State) (out : Outcome),
      e.keepsField info ff = true →
        FieldFactsHold ok ff st.cells → RefInfoHold info ff st.cells →
        e.eval ctx st = some out → StatePreserved ok info ff st out.state
  | .call _ sig args, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField] at keeps; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
    have p := State.writeBack_safe okSet (safeArgs_of_callKeeps rHolds keeps ‹_› (passArgs_length ‹_›))
        holds rHolds written
    exact ⟨p.facts, p.len, p.refs, p.safeEq⟩
  | .letIn _ bound body, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st1 ranB
      obtain ⟨o, ranBody, rfl⟩ := Option.map_eq_some_iff.mp h
      have p1 :=
        (Exp.eval_keepsField_facts ctx okSet bound info ff st.tick _ keeps.1 holds rHolds ranB).tick
      have hR0 := letRefInfo_holds (st := st.tick) rHolds p1.len ranB
      have p2 :=
        Exp.eval_keepsField_facts ctx okSet body (letRefInfo info ff bound :: info) (.leaf none :: ff)
          (st1.push v) o keeps.2 (p1.facts.push_none v) (p1.refs.push (.leaf none) hR0) ranBody
      exact p1.trans (p2.pop p1.refs)
    · cases h
      exact (Exp.eval_keepsField_facts ctx okSet bound info ff st.tick _ keeps.1 holds rHolds ‹_›).tick
  | .assign p rhs, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have p1 :=
        (Exp.eval_keepsField_facts ctx okSet rhs info ff st.tick _ keeps.2 holds rHolds ran).tick
      (split at h <;> try contradiction); rename_i resolved
      obtain ⟨_, written, rfl⟩ := Option.map_eq_some_iff.mp h
      exact p1.trans (FieldFactsHold.set okSet p1.facts p1.refs written
        (placeKeepsField_resolve p1.refs keeps.1 resolved v))
    · cases h
      exact (Exp.eval_keepsField_facts ctx okSet rhs info ff st.tick _ keeps.2 holds rHolds ‹_›).tick
  | .seq a b, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have p1 :=
        (Exp.eval_keepsField_facts ctx okSet a info ff st.tick _ keeps.1 holds rHolds ran).tick
      exact p1.trans (Exp.eval_keepsField_facts ctx okSet b info ff _ _ keeps.2 p1.facts p1.refs h)
    · cases h
      exact (Exp.eval_keepsField_facts ctx okSet a info ff st.tick _ keeps.1 holds rHolds ‹_›).tick
  | .ite _ a b, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · exact (Exp.eval_keepsField_facts ctx okSet a info ff st.tick _ keeps.1 holds rHolds h).tick
    · exact (Exp.eval_keepsField_facts ctx okSet b info ff st.tick _ keeps.2 holds rHolds h).tick
  | .matchEnum _ arms, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField] at keeps; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ((ExpList.evalArm_keepsField_facts ctx okSet arms (.unknown :: info) (.leaf none :: ff)
      _ _ _ keeps (holds.push_none _) rHolds.push_none ran).pop (st := st.tick) rHolds).tick
  | .switch _ _ arms dflt, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · exact (ExpList.evalArm_keepsField_facts ctx okSet arms info ff _ st.tick _ keeps.1 holds rHolds h).tick
    · exact (Exp.eval_keepsField_facts ctx okSet dflt info ff st.tick _ keeps.2 holds rHolds h).tick
  | .loop _ _ _ _ body, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField] at keeps; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    exact
      (Exp.iterate_invariant (P := fun s => StatePreserved ok info ff st.tick s)
        (fun i s o inv ran => by
          obtain ⟨_, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ran
          exact inv.trans ((Exp.eval_keepsField_facts ctx okSet body (.unknown :: info)
            (.leaf none :: ff) _ _ keeps (inv.facts.push_none _)
            inv.refs.push_none ranBody).pop inv.refs))
        _ _ st.tick _ (.refl holds rHolds) h).tick
  | .atom _, _, _, _, _, _, holds, rHolds, h | .bin .., _, _, _, _, _, holds, rHolds, h |
    .checked .., _, _, _, _, _, holds, rHolds, h | .un .., _, _, _, _, _, holds, rHolds, h |
    .read _, _, _, _, _, _, holds, rHolds, h | .borrow .., _, _, _, _, _, holds, rHolds, h |
    .borrow2 .., _, _, _, _, _, holds, rHolds, h | .slice .., _, _, _, _, _, holds, rHolds, h |
    .len _, _, _, _, _, _, holds, rHolds, h | .mk .., _, _, _, _, _, holds, rHolds, h |
    .ctor .., _, _, _, _, _, holds, rHolds, h | .brk, _, _, _, _, _, holds, rHolds, h |
    .cont, _, _, _, _, _, holds, rHolds, h | .ret _, _, _, _, _, _, holds, rHolds, h => by
    have heq := (Exp.eval_leaf (by trivial) h).1
    exact ⟨by rwa [heq], by rw [heq], by rwa [heq], fun _ _ => by rw [heq]⟩
/-- Evaluating an arm keeps the field facts. -/
private theorem ExpList.evalArm_keepsField_facts (ctx : Ctx) {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) :
    ∀ (arms : ExpList) (info : RefInfos) (ff : FieldFacts) (k : Nat) (st : State) (out : Outcome),
      arms.keepsField info ff = true →
        FieldFactsHold ok ff st.cells → RefInfoHold info ff st.cells →
        arms.evalArm ctx k st = some out → StatePreserved ok info ff st out.state
  | .nil, _, _, _, _, _, _, _, _, h => by cases h
  | .cons arm _, _, _, 0, _, _, keeps, holds, rHolds, h =>
    Exp.eval_keepsField_facts ctx okSet arm _ _ _ _ (Bool.and_eq_true _ _ |>.mp keeps).1
      holds rHolds h
  | .cons _ rest, _, _, k + 1, _, _, keeps, holds, rHolds, h =>
    ExpList.evalArm_keepsField_facts ctx okSet rest _ _ k _ _
      (Bool.and_eq_true _ _ |>.mp keeps).2 holds rHolds h
end

/-- **A term that keeps the facts keeps them**: the cells it leaves are those it started with,
each either unchanged, changed in a part, which keeps its size, or unknown. -/
public theorem Exp.eval_keeps_facts (ctx : Ctx) {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    (e : Exp) (facts : Facts) (st : State) (out : Outcome)
    (keeps : e.keeps facts = true) (holds : FactsHold ok facts st.cells)
    (ran : e.eval ctx st = some out) : FactsHold ok facts out.state.cells :=
  (Exp.eval_keepsField_facts ctx okSet e [] (facts.map FieldFact.leaf) st out keeps
    holds.toField (fun _ _ _ => trivial) ran).facts.toFacts

public theorem FactsHold.after_eval {ctx : Ctx} {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {e : Exp} {facts : Facts} {st : State} {out : Outcome} (holds : FactsHold ok facts st.cells)
    (ran : e.eval ctx st = some out) : FactsHold ok (Facts.after facts e) out.state.cells := by
  unfold Facts.after; split
  · exact Exp.eval_keeps_facts ctx okSet e facts st out ‹_› holds ran
  · exact FactsHold.nil _ _

private theorem afterPair_spec (info : RefInfos) (ff : FieldFacts) (e : Exp) :
    ((afterPair info ff e).1 = info ∨ (afterPair info ff e).1 = []) ∧
      FieldFactsLe (afterPair info ff e).2 ff ∧
      ((afterPair info ff e).1 = [] ∨ (afterPair info ff e).2.length = ff.length) ∧
      (e.keepsField (afterPair info ff e).1 (afterPair info ff e).2 = true ∨
        afterPair info ff e = ([], [])) := by
  unfold afterPair; split
  · exact ⟨.inl rfl, fun _ _ h => .inr h, .inr rfl, .inl ‹_›⟩
  · dsimp only
    let ff' := ff.mapIdx fun k fk =>
      if fk.isNone then .leaf none
      else if e.keepsField info (List.replicate k (.leaf none) ++ [fk]) then fk else .leaf none
    have hffLe : FieldFactsLe ff' ff := fun i f' hf' => by
      simp only [ff', List.getElem?_mapIdx] at hf'
      cases hget : ff[i]? with
      | none => simp [hget] at hf'
      | some fk =>
        simp only [hget, Option.map_some, Option.some.injEq] at hf'; subst hf'
        split <;> first | exact .inl rfl | (split <;> first | exact .inr rfl | exact .inl rfl)
    by_cases h1 : e.keepsField info ff' = true
    · rw [ite_eq_left h1]; exact ⟨.inl rfl, hffLe, .inr (by simp), .inl h1⟩
    · rw [ite_eq_right h1]
      by_cases h2 : e.keepsField [] ff' = true
      · rw [ite_eq_left h2]; exact ⟨.inr rfl, hffLe, .inl rfl, .inl h2⟩
      · rw [ite_eq_right h2]; exact ⟨.inr rfl, fun _ _ h => by simp at h, .inl rfl, .inr rfl⟩

private theorem afterPair_eval {ctx : Ctx} {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {e : Exp} {info : RefInfos} {ff : FieldFacts} {st : State} {out : Outcome}
    (holds : FieldFactsHold ok ff st.cells) (rHolds : RefInfoHold info ff st.cells)
    (ran : e.eval ctx st = some out) :
    FieldFactsHold ok (afterPair info ff e).2 out.state.cells ∧
      RefInfoHold (afterPair info ff e).1 (afterPair info ff e).2 out.state.cells := by
  obtain ⟨hri, hff, _, hk | hnil⟩ := afterPair_spec info ff e
  · have hriLe : RefInfosLe (afterPair info ff e).1 info :=
      hri.elim (fun h _ => .inr (by rw [h])) (fun h _ => .inl (by rw [h]; rfl))
    have p := Exp.eval_keepsField_facts ctx okSet e _ _ st out hk
      (holds.mono hff) (rHolds.mono hriLe hff) ran
    exact ⟨p.facts, p.refs⟩
  · rw [hnil]; exact ⟨FieldFactsHold.nil _ _, fun _ _ _ => trivial⟩

/-! ## The steps of a run -/

/-- **A loop runs at most `n` iterations** when it has at most `n` to run, or when every iteration
that goes on to the next has a counter below `stop` and `n` reaches one past it. Each iteration
from a state of which `P` holds takes at most `per` steps, and one that goes on leaves `P`
holding. -/
private theorem Exp.iterate_steps_le {body : Nat → State → Option Outcome} {P : State → Prop}
    {per stop : Nat} :
    ∀ (count counter n : Nat) (st : State) (out : Outcome),
      (∀ i s o,
          counter ≤ i →
            i < counter + count →
            P s →
            body i s = some o →
            o.state.steps ≤ s.steps + per ∧
              (o.signal = .cont ∨ (∃ v, o.signal = .normal v) → P o.state ∧ i < stop)) →
        (count ≤ n ∨ (stop + 1 ≤ counter + n ∧ 0 < n)) →
        P st → Exp.iterate body count counter st = some out → out.state.steps ≤ st.steps + n * per
  | 0, _, n, st, out, _, _, _, h => by
    cases h; exact Nat.le_add_right _ _
  | count + 1, counter, n, st, out, step, enough, holds, h => by
    have one : 0 < n := by omega
    have perLe : per ≤ n * per := Nat.le_mul_of_pos_left per one
    have : (n - 1) * per + per = n * per := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel one]
    (simp only [Exp.iterate] at h; split at h <;> try contradiction) <;>
      first
      |
        (have le := (step counter st _ (by omega) (by omega) holds ‹_›).1; cases h;
         dsimp only at le ⊢; omega)
      | ( obtain ⟨le, going⟩ := step counter st _ (by omega) (by omega) holds ‹_›
          obtain ⟨holds', _⟩ :=
            going
              (by
                first
                | exact .inr ⟨_, rfl⟩
                | exact .inl rfl)
          have restLe :=
            Exp.iterate_steps_le count (counter + 1) (n - 1) _ out
              (fun i s o lo hi => step i s o (by omega) (by omega)) (by omega) holds' h
          dsimp only at le restLe; omega)

/-- A variable is a scalar of a type exactly when its cell holds a scalar of that type. -/
private theorem Atom.evalScalar_var {width : Width} {cells : List Val} {ty : Scalar} {i n : Nat} :
    Atom.evalScalar width cells ty (.var i) = some n ↔ cells[i]? = some (.scalar ty n) := by
  cases h : cells[i]? with
  | none => simp only [Atom.evalScalar, Atom.eval, h, reduceCtorEq]
  | some v =>
    cases v <;>
      simp only [Atom.evalScalar, Atom.eval, h, reduceCtorEq, Option.some.injEq,
        Val.scalar.injEq] <;>
      simp [eq_comm]

/-- A body that starts with `guardTerm` and goes on to the next iteration found its counter below
the snapshot. -/
private theorem guard_continues {ctx : Ctx} {ty : Scalar} {snapshot : Nat} {rest : Exp} {st : State}
    {o : Outcome} (unsigned : ty.signed = false)
    (ran : (Exp.seq (guardTerm ty snapshot) rest).eval ctx st = some o)
    (going : o.signal = .cont ∨ ∃ v, o.signal = .normal v) :
    ∃ snap i,
      st.cells[snapshot + 1]? = some (.scalar ty snap) ∧
        st.cells[0]? = some (.scalar ty i) ∧ i < snap := by
  cases snap : Atom.evalScalar ctx.width st.cells ty (.var (snapshot + 1)) <;>
    cases counter : Atom.evalScalar ctx.width st.cells ty (.var 0) <;>
    simp only [Exp.eval, guardTerm, State.tick, State.push, snap, counter, reduceCtorEq] at ran
  rename_i a b
  refine
    ⟨a, b, Atom.evalScalar_var.mp snap, Atom.evalScalar_var.mp counter,
      Nat.lt_of_not_le fun le => ?_⟩
  simp only [BinOp.apply, unsigned, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinOp.applyNat,
    Val.bool, Atom.evalScalar, Atom.eval, le] at ran
  obtain ⟨_, rfl⟩ := ran; rcases going with h | ⟨_, h⟩ <;> cases h

/-- A body that `guardSnapshot?` recognises starts with `guardTerm`. -/
private theorem guardSnapshot?_eq {body : Exp} {snapshot : Nat} (h : guardSnapshot? body = some snapshot) :
    ∃ ty rest, ty.signed = false ∧ body = .seq (guardTerm ty snapshot) rest := by
  unfold guardSnapshot? at h; (split at h <;> try contradiction); rename_i ty _ _
  (split at h <;> try contradiction); rename_i hc; cases h
  exact
    ⟨ty, _, by
      cases ty <;>
        first
        | rfl
        | (simp only [Scalar.signed] at hc; exact absurd trivial hc),
      rfl⟩

/-- A fact read with a default of none is the fact at that index. -/
public theorem Facts.getD_some {facts : Facts} {j : Nat} {k : SizeLin} (h : facts.getD j none = some k) :
    facts[j]? = some (some k) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases found : facts[j]? with
  | none => simp only [found, Option.getD_none, reduceCtorEq] at h
  | some x =>
    simp only [found, Option.getD_some] at h; exact congrArg some h

/-- An atom's value is no larger than what `atomFact` says of it. -/
public theorem atomFact_sound {width : Width} {sizes : List Nat} {facts : Facts} {cells : List Val}
    {a : Atom} {v : Val} {b : SizeLin} (holds : FactsHold (SizeOk sizes) facts cells)
    (known : atomFact facts a = some b) (found : a.eval width cells = some v) :
    v.size ≤ b.eval sizes := by
  cases a with
  | var j => exact holds j b v (Facts.getD_some known) found
  | lit _ _ =>
    cases known; simp only [Atom.eval] at found; split at found <;> cases found;
    simp only [Val.size, SizeLin.eval_ofNat, Nat.le_refl]
  | unit => cases known

/-- Resolving a variable `j` with a fact in `facts` reads its cell and bounds its size. -/
private theorem resolve_var_size {ctx : Ctx} {sizes : List Nat} {facts : Facts} {st : State} {j : Nat}
    {k : SizeLin} {path : Path} (holds : FactsHold (SizeOk sizes) facts st.cells)
    (fact : facts[j]? = some (some k)) (resolved : (Place.var j).resolve ctx.width st = some path) :
    ∃ cell, st.get path = some cell ∧ cell.size ≤ k.eval sizes := by
  simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
  have found := List.getElem?_eq_getElem ‹_›;
  refine ⟨st.cells[j], ?_, holds j k st.cells[j] fact found⟩
  simp only [State.get, State.cellAt, Val.get,
    show st.cells.length - 1 - j < st.cells.length by omega, ↓reduceIte,
    show st.cells.length - 1 - (st.cells.length - 1 - j) = j by omega, found]

private theorem length_mapM_eq {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by
    cases h; rfl
  | _ :: _, _, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, hr, rfl⟩ := h; simp [length_mapM_eq hr]

private theorem atomFact_evalScalar {width : Width} {sizes : List Nat} {facts : Facts}
    {cells : List Val} {a : Atom} {ty : Scalar} {n : Nat} {k : SizeLin}
    (holds : FactsHold (SizeOk sizes) facts cells) (known : atomFact facts a = some k)
    (found : a.evalScalar width cells ty = some n) : n ≤ k.eval sizes := by
  simp only [Atom.evalScalar] at found; split at found <;> (try split at found) <;> cases found
  have hsz := atomFact_sound holds known (v := .scalar _ n) ‹_›
  simp only [Val.size] at hsz; exact hsz

private theorem sliceBoundOf_sound {sizes : List Nat} {st : State} {path : Path} {l h : Nat}
    {st' : State} {v : Val} {aBound bBound : Option SizeLin} {k : SizeLin}
    (byAtom : ∀ a, aBound = some a → h ≤ a.eval sizes)
    (byPlace : ∀ b, bBound = some b →
      ∃ cell, st.get path = some cell ∧ cell.size ≤ b.eval sizes)
    (hslice :
      (match st.get path with
        | some (.agg elems) =>
          if l ≤ h ∧ h ≤ elems.length then some (Outcome.value (.slice path l (h - l)) st.tick)
          else none
        | some (.slice array start len) =>
          if l ≤ h ∧ h ≤ len then
            some (Outcome.value (.slice array (start + l) (h - l)) st.tick)
          else none
        | _ => none) = some ⟨.normal v, st'⟩)
    (hk : sliceBoundOf aBound bBound = some k) : v.size ≤ k.eval sizes := by
  have atomOk a (ha : aBound = some a) : v.size ≤ a.eval sizes := by
    have := byAtom a ha
    (split at hslice <;> try contradiction) <;>
      (split at hslice <;> cases hslice; simp only [Val.size]; omega)
  have placeOk b (hb : bBound = some b) : v.size ≤ b.eval sizes := by
    obtain ⟨cell, hget, hsz⟩ := byPlace b hb
    rw [hget] at hslice
    cases cell <;> simp only [reduceCtorEq] at hslice <;>
      (split at hslice <;> cases hslice; simp only [Val.size] at hsz ⊢; omega)
  simp only [sliceBoundOf] at hk
  cases ha : aBound <;> cases hb : bBound <;>
    simp only [ha, hb, Option.some.injEq, reduceCtorEq] at hk <;>
    (try split at hk) <;> cases hk <;>
    first | exact placeOk _ hb | exact atomOk _ ha

/-- The value a variable is bound to is no larger than what `factOf` says of it. -/
public theorem factOf_sound {ctx : Ctx} {sizes : List Nat} {facts : Facts} {bound : Exp} {st st' : State}
    {v : Val} {k : SizeLin} (holds : FactsHold (SizeOk sizes) facts st.cells)
    (known : factOf facts bound = some k) (ran : bound.eval ctx st = some ⟨.normal v, st'⟩) :
    v.size ≤ k.eval sizes := by
  cases bound with
  | atom a =>
    obtain ⟨w, found, same⟩ := Option.map_eq_some_iff.mp ran; cases same;
    exact atomFact_sound holds known found
  | len p =>
    cases p with
    | var _ =>
      simp only [Exp.eval] at ran; split at ran <;> try contradiction
      obtain ⟨cell, get, sizeLe⟩ := resolve_var_size holds (Facts.getD_some known) ‹_›
      simp only [get] at ran; cases cell <;> simp only [reduceCtorEq] at ran
      all_goals cases ran; simp only [Val.size] at sizeLe ⊢; exact sizeLe
    | _ => simp only [factOf, reduceCtorEq] at known
  | slice _ p lo hi =>
    simp only [factOf, sliceFact] at known; simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    rename_i path l h hres _ hiIs
    exact sliceBoundOf_sound
      (fun _ ha => atomFact_evalScalar holds ha hiIs)
      (fun b hb => by
        cases p with
        | var _ => exact resolve_var_size holds (Facts.getD_some hb) hres
        | _ => simp [placeFact] at hb)
      ran known
  | mk ty args =>
    cases ty with
    | arr _ _ =>
      cases known; obtain ⟨_, hmap, same⟩ := Option.map_eq_some_iff.mp ran; cases same
      simp only [Val.size, SizeLin.eval_ofNat, length_mapM_eq hmap, Nat.le_refl]
    | _ => cases known
  | letIn _ bound body =>
    simp only [factOf] at known; simp only [Exp.eval] at ran; split at ran <;> try contradiction
    · rename_i v₁ st1 hb; obtain ⟨o2, ranBody, popEq⟩ := Option.map_eq_some_iff.mp ran
      cases o2; cases popEq
      exact factOf_sound ((FactsHold.after_eval sizeOk_set (st := st.tick) holds hb).push
        fun b (hbFact : letFact facts bound body = some b) =>
        factOf_sound (st := st.tick) holds (by unfold letFact at hbFact; split at hbFact <;>
          first | exact hbFact | cases hbFact) hb) known ranBody
    · rename_i notNorm _; cases ran; exact absurd rfl (notNorm _)
  | seq first second =>
    simp only [factOf] at known; simp only [Exp.eval] at ran; split at ran <;> try contradiction
    · exact factOf_sound (FactsHold.after_eval sizeOk_set (st := st.tick) holds ‹_›) known ran
    · rename_i notNorm _; cases ran; exact absurd rfl (notNorm _)
  | ite c th el =>
    simp only [factOf] at known
    cases hth : factOf facts th <;> cases hel : factOf facts el <;>
      simp only [hth, hel, Option.some.injEq, reduceCtorEq] at known
    subst known; rename_i a b; have joinLe := SizeLin.le_eval_join a b sizes
    simp only [Exp.eval] at ran
    (split at ran <;> try cases ran) <;>
      first
      | (have := factOf_sound (st := st.tick) holds hth ran; omega)
      | (have := factOf_sound (st := st.tick) holds hel ran; omega)
  | _ => simp only [factOf, reduceCtorEq] at known
private theorem joinList_at :
    ∀ {as bs : List FieldFact} {k : Nat} (hk : k < (FieldFact.joinList as bs).length),
      ∃ (ha : k < as.length) (hb : k < bs.length),
        (FieldFact.joinList as bs)[k] = as[k].join bs[k]
  | [], _, _, hk | _ :: _, [], _, hk => by simp [FieldFact.joinList] at hk
  | _ :: _, _ :: _, 0, _ => ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl⟩
  | _ :: as, _ :: bs, k + 1, hk => by
    obtain ⟨ha, hb, heq⟩ := joinList_at (as := as) (bs := bs) (k := k) (by simpa [FieldFact.joinList] using hk)
    exact ⟨Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, heq⟩

private theorem FieldOk.join_side {sizes : List Nat} (left : Bool) :
    ∀ (a b : FieldFact) (v : Val),
      FieldOk (SizeOk sizes) (if left then a else b) v → FieldOk (SizeOk sizes) (a.join b) v
  | .leaf (some x), .leaf (some y), v, h => by
    simp only [FieldFact.join, FieldOk]
    cases left
    · exact Nat.le_trans (by simpa [FieldOk] using h) (SizeLin.le_eval_join x y sizes).2
    · exact Nat.le_trans (by simpa [FieldOk] using h) (SizeLin.le_eval_join x y sizes).1
  | .leaf none, b, _, _ => by cases b <;> simp [FieldFact.join]
  | .leaf (some _), .leaf none, _, _ | .leaf (some _), .fields _, _, _ => by simp [FieldFact.join]
  | .fields _, .leaf b, _, _ => by cases b <;> simp [FieldFact.join]
  | .fields as, .fields bs, .agg vs, h => by
    simp only [FieldFact.join, FieldOk]; intro k hk w hw
    obtain ⟨ha, hb, heq⟩ := joinList_at hk; rw [heq]
    have hmem : as[k] ∈ as := List.getElem_mem ha
    cases left
    · exact FieldOk.join_side false _ _ w (by simp at h; exact h k hb w hw)
    · exact FieldOk.join_side true _ _ w (by simp at h; exact h k ha w hw)
  | .fields _, .fields _, .scalar .., _ | .fields _, .fields _, .unit, _ |
    .fields _, .fields _, .enum .., _ | .fields _, .fields _, .ref _, _ |
    .fields _, .fields _, .slice .., _ => by simp [FieldFact.join]
termination_by a => sizeOf a
decreasing_by all_goals exact FieldFact.sizeOf_lt_of_mem hmem

private theorem atomFieldFact_sound {width : Width} {sizes : List Nat} {ff : FieldFacts}
    {cells : List Val} {a : Atom} {v : Val}
    (holds : FieldFactsHold (SizeOk sizes) ff cells) (found : a.eval width cells = some v) :
    FieldOk (SizeOk sizes) (atomFieldFact ff a) v := by
  cases a with
  | var j =>
    simp only [atomFieldFact, List.getD_eq_getElem?_getD]
    cases hfj : ff[j]? with
    | none => simp
    | some f => exact holds j f v hfj found
  | lit _ _ =>
    simp only [Atom.eval] at found; split at found <;> cases found
    simp only [atomFieldFact, FieldOk, SizeOk, Val.size, SizeLin.eval_ofNat, Nat.le_refl]
  | unit => simp [atomFieldFact]

private theorem FieldOk.proj {ok : SizeLin → Val → Prop} :
    ∀ (f : FieldFact) (k : Nat) (v w : Val),
      FieldOk ok f v → v.get [k] = some w → FieldOk ok (f.proj k) w
  | .leaf _, _, _, _, _, _ => by simp [FieldFact.proj]
  | .fields fs, k, v, w, hok, hget => by
    cases v <;> simp only [Val.get, reduceCtorEq] at hget
    rename_i elems
    split at hget <;> try contradiction
    rename_i hk
    cases hget
    simp only [FieldFact.proj, List.getD_eq_getElem?_getD]
    cases hfk : fs[k]? with
    | none => change FieldOk ok (.leaf none) w; rw [FieldOk.eq_def]; trivial
    | some fk =>
      have hklt : k < fs.length := (List.getElem?_eq_some_iff.mp hfk).1
      have hfeq : fs[k] = fk := by
        have := List.getElem?_eq_getElem hklt
        rw [hfk] at this; exact Option.some.inj this.symm
      rw [← hfeq]
      simp only [FieldOk] at hok
      exact hok k hklt w hk

private theorem Val.get_snoc_inv {v w : Val} {sel : List Nat} {k : Nat}
    (h : v.get (sel ++ [k]) = some w) : ∃ mid, v.get sel = some mid ∧ mid.get [k] = some w := by
  induction sel generalizing v with
  | nil => exact ⟨v, rfl, h⟩
  | cons s rest ih =>
    cases v <;> simp only [List.cons_append, Val.get, reduceCtorEq] at h
    split at h <;> try contradiction
    rename_i hs
    obtain ⟨mid, hm1, hm2⟩ := ih h
    exact ⟨mid, by simp [Val.get, hs, hm1], hm2⟩

private theorem placeFieldFact_sound {ctx : Ctx} {sizes : List Nat} {ff : FieldFacts}
    {st : State} :
    ∀ {p : Place} {path : Path} {v : Val},
      FieldFactsHold (SizeOk sizes) ff st.cells →
      p.resolve ctx.width st = some path → st.get path = some v →
      FieldOk (SizeOk sizes) (placeFieldFact ff p) v
  | .var j, path, v, holds, resolved, hget => by
    simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
    simp only [State.get] at hget
    split at hget <;> try contradiction
    next cell hcell =>
      simp only [Val.get] at hget; cases hget
      simp only [State.cellAt] at hcell; split at hcell <;> try contradiction
      have hcell' : st.cells[j]? = some v := by
        simpa [show st.cells.length - 1 - (st.cells.length - 1 - j) = j by omega] using hcell
      simp only [placeFieldFact, List.getD_eq_getElem?_getD]
      cases hfj : ff[j]? with
      | none => simp
      | some f => exact holds j f v hfj hcell'
  | .field base k, path, v, holds, resolved, hget => by
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    rename_i bp hbp
    simp only [State.get, State.cellAt] at hget
    split at hget <;> try contradiction
    next cell hcell =>
      obtain ⟨mid, hmid, hvk⟩ := Val.get_snoc_inv hget
      have hgetMid : st.get bp = some mid := by
        simp only [State.get, State.cellAt, hcell, hmid]
      exact FieldOk.proj (placeFieldFact ff base) k mid v
        (placeFieldFact_sound holds hbp hgetMid) hvk
  | .index _ _, _, _, _, _, _ | .deref _, _, _, _, _, _ => by simp [placeFieldFact]

private theorem FieldOk.of_bound? {sizes : List Nat} {f : FieldFact} {v : Val} {b : SizeLin}
    (hok : FieldOk (SizeOk sizes) f v) (hb : f.bound? = some b) : v.size ≤ b.eval sizes := by
  cases f with
  | leaf ob => cases ob <;> cases hb; simpa [FieldOk, SizeOk] using hok
  | fields _ => cases hb

private theorem atomFieldFact_evalScalar {width : Width} {sizes : List Nat} {ff : FieldFacts}
    {cells : List Val} {a : Atom} {ty : Scalar} {n : Nat} {k : SizeLin}
    (holds : FieldFactsHold (SizeOk sizes) ff cells)
    (known : (atomFieldFact ff a).bound? = some k)
    (found : a.evalScalar width cells ty = some n) : n ≤ k.eval sizes := by
  simp only [Atom.evalScalar] at found; split at found <;> (try split at found) <;> cases found
  exact FieldOk.of_bound? (v := .scalar _ n) (atomFieldFact_sound holds ‹_›) known

private theorem letRefInfo_afterPair {ctx : Ctx} {sizes : List Nat} {info : RefInfos}
    {ff : FieldFacts} {bound : Exp} {st st' : State} {v : Val}
    (holds : FieldFactsHold (SizeOk sizes) ff st.cells)
    (rHolds : RefInfoHold info ff st.cells)
    (ran : bound.eval ctx st.tick = some ⟨.normal v, st'⟩) :
    RefInfoOk (afterPair info ff bound).1 (afterPair info ff bound).2 st'.cells.length
      (letRefInfo info ff bound) v := by
  cases hri : letRefInfo info ff bound with
  | unknown => trivial
  | safeRef | localArr =>
    have hleaf : bound.keepsField info ff = true := by
      cases bound with
      | borrow _ _ | slice _ _ _ _ | atom _ | mk _ _ => rfl
      | _ => simp [letRefInfo] at hri
    have hap : afterPair info ff bound = (info, ff) := by simp [afterPair, hleaf]
    rw [hap, ← hri]
    have p := Exp.eval_keepsField_facts ctx sizeOk_set bound info ff st.tick _ hleaf holds rHolds ran
    exact letRefInfo_holds (st := st.tick) rHolds p.len ran

private theorem mapM_getElem? {α β : Type} {f : α → Option β} {w : β} :
    ∀ {xs : List α} {vs : List β} {k : Nat},
      xs.mapM f = some vs → vs[k]? = some w → ∃ a, xs[k]? = some a ∧ f a = some w
  | [], _, _, hm, hw => by simp at hm; cases hm; cases hw
  | a :: as, _, k, hm, hw => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
    obtain ⟨v0, hv0, vs', hvs', rfl⟩ := hm
    cases k with
    | zero => cases hw; exact ⟨a, rfl, hv0⟩
    | succ k => exact mapM_getElem? (xs := as) hvs' hw

private theorem sliceBoundOf_nat_ok {sizes : List Nat} {ty : Scalar} {val : Nat}
    {lBound rBound : Option SizeLin}
    (hL : ∀ lb, lBound = some lb → val ≤ lb.eval sizes)
    (hR : ∀ rb, rBound = some rb → val ≤ rb.eval sizes) :
    FieldOk (SizeOk sizes) (.leaf (sliceBoundOf lBound rBound)) (.scalar ty val) := by
  cases hlb : lBound <;> cases hrb : rBound <;> simp only [sliceBoundOf, FieldOk, SizeOk, Val.size]
  · exact hR _ hrb
  · exact hL _ hlb
  · split
    · exact hR _ hrb
    · exact hL _ hlb

private theorem mulBound_ok {sizes : List Nat} {ty : Scalar} {val a b : Nat}
    {lBound rBound : Option SizeLin} (hle : val ≤ a * b)
    (hL : ∀ lb, lBound = some lb → a ≤ lb.eval sizes)
    (hR : ∀ rb, rBound = some rb → b ≤ rb.eval sizes) :
    FieldOk (SizeOk sizes) (.leaf (binFact .mul .u64 lBound rBound)) (.scalar ty val) := by
  dsimp only [binFact, Scalar.signed]
  cases lBound <;> cases rBound <;> try simp
  rename_i lb rb
  have ha := hL lb rfl; have hb := hR rb rfl
  split
  · rename_i hc; rw [SizeLin.eval_isConst hc] at ha
    simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_scale]
    exact Nat.le_trans hle (Nat.mul_le_mul ha hb)
  · split
    · rename_i hc; rw [SizeLin.eval_isConst hc] at hb
      simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_scale, Nat.mul_comm rb.const]
      exact Nat.le_trans hle (Nat.mul_le_mul ha hb)
    · simp

private theorem binFact_sound {width : Width} {sizes : List Nat} {op : BinOp} {ty : Scalar}
    {a b : Nat} {v : Val} {lBound rBound : Option SizeLin}
    (hL : ∀ lb, lBound = some lb → a ≤ lb.eval sizes)
    (hR : ∀ rb, rBound = some rb → b ≤ rb.eval sizes)
    (happ : op.apply width ty a b = some v) :
    FieldOk (SizeOk sizes) (.leaf (binFact op ty lBound rBound)) v := by
  unfold binFact; split
  · simp
  · have hu : ty.signed = false := by cases hs : ty.signed <;> simp_all
    rw [BinOp.apply_of_nat (by simp [hu])] at happ
    have scalarResult {ok : Bool} {val : Nat} (h : ty.result ok val = some v) :
        ok = true ∧ v = .scalar ty val := by
      unfold Scalar.result at h; split at h <;> cases h; exact ⟨‹_›, rfl⟩
    cases op with
    | sub | div | shr =>
      obtain ⟨_, rfl⟩ := scalarResult happ
      cases lBound <;> simp only [FieldOk, SizeOk, Val.size]
      have ha := hL _ rfl
      first
      | omega
      | exact Nat.le_trans (Nat.div_le_self a b) ha
      | simpa [Nat.shiftRight_eq_div_pow] using Nat.le_trans (Nat.div_le_self a (2 ^ b)) ha
    | mod =>
      obtain ⟨hok, rfl⟩ := scalarResult happ
      have hb0 : 0 < b := by simp only [Bool.and_eq_true, bne_iff_ne] at hok; omega
      exact sliceBoundOf_nat_ok (fun _ h => Nat.le_trans (Nat.mod_le a b) (hL _ h))
        (fun _ h => Nat.le_trans (Nat.le_of_lt (Nat.mod_lt a hb0)) (hR _ h))
    | band =>
      obtain ⟨_, rfl⟩ := scalarResult happ
      exact sliceBoundOf_nat_ok (fun _ h => Nat.le_trans Nat.and_le_left (hL _ h))
        (fun _ h => Nat.le_trans Nat.and_le_right (hR _ h))
    | add | addW =>
      obtain ⟨_, rfl⟩ := scalarResult happ
      cases lBound <;> cases rBound <;> simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_add]
      have := hL _ rfl; have := hR _ rfl; have := Nat.mod_le (a + b) (ty.size width); omega
    | mul => obtain ⟨_, rfl⟩ := scalarResult happ; exact mulBound_ok (Nat.le_refl _) hL hR
    | mulW => obtain ⟨_, rfl⟩ := scalarResult happ; exact mulBound_ok (Nat.mod_le _ _) hL hR
    | _ => simp

private theorem unFact_sound {width : Width} {sizes : List Nat} {op : UnOp} {ty : Scalar}
    {a : Nat} {v : Val} {aBound : Option SizeLin}
    (hA : ∀ ab, aBound = some ab → a ≤ ab.eval sizes)
    (happ : op.apply width ty a = some v) :
    FieldOk (SizeOk sizes) (.leaf (unFact op ty aBound)) v := by
  cases op with
  | toU64 | toU8 | toUsize =>
    simp only [UnOp.apply] at happ; try (split at happ <;> try contradiction)
    cases happ; cases aBound <;> simp [unFact, Val.u64, Val.u8, Val.usize]; exact hA _ rfl
  | toU8W =>
    cases happ; have hlt := Nat.mod_lt a (by decide : 0 < 256)
    cases aBound <;> simp only [unFact]
    · simp only [FieldOk, SizeOk, Val.size, Val.u8, SizeLin.eval_ofNat]; omega
    · split
      · simp only [FieldOk, SizeOk, Val.size, Val.u8]; exact Nat.le_trans (Nat.mod_le a 256) (hA _ rfl)
      · simp only [FieldOk, SizeOk, Val.size, Val.u8, SizeLin.eval_ofNat]; omega
  | conv target =>
    simp only [unFact]; split
    · rename_i huns; simp only [Bool.and_eq_true, Bool.not_eq_true'] at huns
      simp only [UnOp.apply] at happ; split at happ <;> cases happ
      cases aBound
      · simp
      · simp only [FieldOk, SizeOk, Val.size, Scalar.ofInt, Scalar.toInt, huns.1, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        have hmod : (a : Int) % (target.size width : Nat) = ((a % target.size width : Nat) : Int) := by omega
        rw [hmod, Int.toNat_natCast]; exact Nat.le_trans (Nat.mod_le a (target.size width)) (hA _ rfl)
    · simp
  | _ => simp [unFact]

private theorem keepBoundFact_sound {ok : SizeLin → Val → Prop} {s1 : RefInfos} {body : Exp}
    {bf : FieldFact} {v : Val} (hok : FieldOk ok bf v) :
    FieldOk ok (keepBoundFact s1 body bf) v := by
  unfold keepBoundFact; split
  · exact hok
  · cases bf with
    | leaf _ => simp
    | fields fs =>
      dsimp only; split <;> try simp
      split <;> try simp
      cases v with
      | agg vs =>
        simp only [FieldOk] at hok ⊢
        intro k hk w hw; simp only [List.length_mapIdx] at hk; simp only [List.getElem_mapIdx]
        split <;> first | simp | (split <;> first | exact hok k hk w hw | simp)
      | _ => simp

private theorem fieldFactOf_sound {ctx : Ctx} {sizes : List Nat} {info : RefInfos}
    {ff : FieldFacts} {bound : Exp} {st st' : State} {v : Val}
    (holds : FieldFactsHold (SizeOk sizes) ff st.cells)
    (rHolds : RefInfoHold info ff st.cells)
    (ran : bound.eval ctx st = some ⟨.normal v, st'⟩) :
    FieldOk (SizeOk sizes) (fieldFactOf info ff bound) v := by
  cases bound with
  | atom a =>
    obtain ⟨w, found, same⟩ := Option.map_eq_some_iff.mp ran; cases same
    exact atomFieldFact_sound holds found
  | bin op ty lhs rhs =>
    simp only [Exp.eval] at ran; split at ran <;> try contradiction
    obtain ⟨w, happ, heq⟩ := Option.map_eq_some_iff.mp ran; cases heq
    exact binFact_sound (fun _ hb => atomFieldFact_evalScalar holds hb ‹_›)
      (fun _ hb => atomFieldFact_evalScalar holds hb ‹_›) happ
  | un op ty arg =>
    simp only [Exp.eval] at ran; split at ran <;> try contradiction
    obtain ⟨w, happ, heq⟩ := Option.map_eq_some_iff.mp ran; cases heq
    exact unFact_sound (fun _ hb => atomFieldFact_evalScalar holds hb ‹_›) happ
  | read p =>
    simp only [Exp.eval] at ran; split at ran <;> try contradiction
    obtain ⟨w, hget, same⟩ := Option.map_eq_some_iff.mp ran; cases same
    exact placeFieldFact_sound holds ‹_› hget
  | len p =>
    simp only [Exp.eval] at ran; split at ran <;> try contradiction
    next path hres =>
      cases hget : st.get path with
      | none => simp [hget] at ran
      | some cell =>
        rw [hget] at ran; have hok := placeFieldFact_sound holds hres hget
        cases cell <;> simp at ran
        all_goals
          cases ran; simp only [fieldFactOf]
          cases hb : (placeFieldFact ff p).bound? with
          | none => simp
          | some b => simpa [FieldOk, SizeOk, Val.size] using FieldOk.of_bound? hok hb
  | slice _ p lo hi =>
    simp only [Exp.eval] at ran; split at ran <;> try contradiction
    rename_i path l h hres _ hiIs
    simp only [fieldFactOf]
    cases hs : sliceBoundOf (atomFieldFact ff hi).bound? (placeFieldFact ff p).bound? with
    | none => simp
    | some k =>
      simpa [FieldOk, SizeOk] using sliceBoundOf_sound
        (fun _ ha => atomFieldFact_evalScalar holds ha hiIs)
        (fun b hb => by
          cases hget : st.get path with
          | none => simp only [hget] at ran; cases ran
          | some cell => exact ⟨cell, rfl, FieldOk.of_bound? (placeFieldFact_sound holds hres hget) hb⟩)
        ran hs
  | mk ty args =>
    cases ty with
    | arr _ _ =>
      obtain ⟨_, hmap, same⟩ := Option.map_eq_some_iff.mp ran; cases same
      simp only [fieldFactOf, FieldOk, SizeOk, Val.size, SizeLin.eval_ofNat, length_mapM_eq hmap,
        Nat.le_refl]
    | struct _ _ =>
      obtain ⟨vs, hmap, same⟩ := Option.map_eq_some_iff.mp ran; cases same
      simp only [fieldFactOf, FieldOk]; intro k hk w hw; simp only [List.length_map] at hk
      obtain ⟨a, ha, hwa⟩ := mapM_getElem? hmap hw
      have hakeq : args[k] = a := by simpa [List.getElem?_eq_getElem hk] using ha
      simp only [List.getElem_map, hakeq]; exact atomFieldFact_sound holds hwa
    | _ => simp only [fieldFactOf, FieldOk]
  | letIn _ bound body =>
    simp only [fieldFactOf] at *; simp only [Exp.eval] at ran; split at ran <;> try contradiction
    · rename_i v₁ st1 hb
      obtain ⟨o2, ranBody, popEq⟩ := Option.map_eq_some_iff.mp ran; cases o2; cases popEq
      have ⟨hff1, hri1⟩ := afterPair_eval sizeOk_set (st := st.tick) holds rHolds hb
      have hbf := fieldFactOf_sound (st := st.tick) holds rHolds hb
      exact fieldFactOf_sound (hff1.push (keepBoundFact_sound hbf))
        (hri1.push _ (letRefInfo_afterPair holds rHolds hb)) ranBody
    · rename_i notNorm _; cases ran; exact absurd rfl (notNorm _)
  | seq first second =>
    simp only [fieldFactOf]; simp only [Exp.eval] at ran; split at ran <;> try contradiction
    · rename_i v1 st1 hf
      have ⟨hff1, hri1⟩ := afterPair_eval sizeOk_set (st := st.tick) holds rHolds hf
      exact fieldFactOf_sound hff1 hri1 ran
    · rename_i notNorm _; cases ran; exact absurd rfl (notNorm _)
  | ite c th el =>
    simp only [fieldFactOf]; simp only [Exp.eval] at ran; (split at ran <;> try cases ran)
    · exact FieldOk.join_side true _ _ _ (fieldFactOf_sound (st := st.tick) holds rHolds ran)
    · exact FieldOk.join_side false _ _ _ (fieldFactOf_sound (st := st.tick) holds rHolds ran)
  | _ => simp only [fieldFactOf, FieldOk]

private theorem holds_letInField {ctx : Ctx} {sizes : List Nat} {info : RefInfos}
    {ff : FieldFacts} {bound body : Exp} {st st' : State} {v : Val}
    (holds : FieldFactsHold (SizeOk sizes) ff st.cells)
    (rHolds : RefInfoHold info ff st.cells)
    (ran : bound.eval ctx st.tick = some ⟨.normal v, st'⟩) :
    FieldFactsHold (SizeOk sizes) (letFieldFact info ff bound body :: (afterPair info ff bound).2)
        (st'.push v).cells ∧
      RefInfoHold (letRefInfo info ff bound :: (afterPair info ff bound).1)
        (letFieldFact info ff bound body :: (afterPair info ff bound).2) (st'.push v).cells := by
  have ⟨hff1, hri1⟩ := afterPair_eval sizeOk_set (st := st.tick) holds rHolds ran
  exact ⟨hff1.push (keepBoundFact_sound (fieldFactOf_sound (st := st.tick) holds rHolds ran)),
    hri1.push _ (letRefInfo_afterPair holds rHolds ran)⟩

private theorem FieldFact.bound?_eq_some {ff : FieldFacts} {j : Nat} {b : SizeLin}
    (h : (ff.getD j (.leaf none)).bound? = some b) : ff[j]? = some (.leaf (some b)) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hf : ff[j]? with
  | none => simp [hf, FieldFact.bound?] at h
  | some f =>
    rw [hf] at h; cases f with
    | fields _ => simp [FieldFact.bound?] at h
    | leaf ob => cases ob <;> simp [FieldFact.bound?] at h; cases h; rfl

private theorem FieldFactsLe.of_onlyFieldFact {ff : FieldFacts} {snapshot : Nat} {b : SizeLin}
    (hb : (ff.getD snapshot (.leaf none)).bound? = some b) :
    FieldFactsLe (onlyFieldFact snapshot b) ff := fun i f hf => by
  simp only [onlyFieldFact] at hf
  by_cases hi : i < snapshot
  · rw [List.getElem?_append_left (by simp [hi]), List.getElem?_replicate] at hf
    simp only [hi, ↓reduceIte, Option.some.injEq] at hf; exact .inl hf.symm
  · have hlen := (List.getElem?_eq_some_iff.mp hf).1
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    have : i = snapshot := by omega
    subst this; rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at hf
    cases hf; exact .inr (FieldFact.bound?_eq_some hb)

/-- Combine `loopBoundOf` cases from counted, variable-bound, guarded, and static-limit bounds. -/
private theorem loopBoundOf_le {sizes : List Nat} {hiBound guarded : Option SizeLin} {limit : Nat}
    {B : SizeLin} {st : State} {out : Outcome} {h l : Nat}
    (counted : ∀ n, h - l ≤ n → out.state.steps ≤ st.steps + 1 + n * B.eval sizes)
    (hiVal : ∀ k, hiBound = some k → h ≤ k.eval sizes)
    (byGuard : ∀ k, guarded = some k → out.state.steps ≤ st.steps + 1 + (k.eval sizes + 1) * B.eval sizes)
    (fits : h - l ≤ limit) :
    out.state.steps ≤ st.steps + (loopBoundOf hiBound guarded limit B).eval sizes := by
  have byLimit : out.state.steps ≤ st.steps + (SizeLin.plus 1 (.scale limit B)).eval sizes := by
    have := counted limit fits; simp only [SizeLin.eval_plus, SizeLin.eval_scale]; omega
  unfold loopBoundOf
  cases hbc : B.isConst <;> cases hhi : hiBound
  · cases hgd : guarded
    · exact byLimit
    · rename_i k; dsimp only; split
      · rename_i hc; have stopped := byGuard k hgd
        rw [SizeLin.eval_isConst (Bool.and_eq_true _ _ |>.mp hc).1] at stopped
        simp only [SizeLin.eval_plus, SizeLin.eval_scale]; omega
      · exact byLimit
  · rename_i k; dsimp only; split
    · rename_i hc; have hsz := hiVal k hhi
      rw [SizeLin.eval_isConst (Bool.and_eq_true _ _ |>.mp hc).1] at hsz
      have := counted k.const (Nat.le_trans (Nat.sub_le h l) hsz)
      simp only [SizeLin.eval_plus, SizeLin.eval_scale]; omega
    · exact byLimit
  · cases hgd : guarded
    · exact byLimit
    · rename_i k; have stopped := byGuard k hgd
      simp only [SizeLin.eval_plus, SizeLin.eval_scale, SizeLin.eval_isConst hbc, Nat.add_mul,
        Nat.one_mul] at stopped ⊢
      rw [Nat.mul_comm B.const]; omega
  · rename_i k
    have := counted _ (Nat.le_trans (Nat.sub_le h l) (hiVal k hhi))
    rw [SizeLin.eval_isConst hbc] at this; simp only [SizeLin.eval_plus, SizeLin.eval_scale]
    rw [Nat.mul_comm]; omega

/-- **A loop's steps stay within `loopBoundOf`.** -/
private theorem loop_steps_sizedField {ctx : Ctx} {sizes : List Nat} {info : RefInfos}
    {ff : FieldFacts} {ty : Scalar} {hi : Atom} {limit : Nat} {body : Exp} {st : State}
    {out : Outcome} {l h : Nat} {p : RefInfos × FieldFacts}
    (hp : p = afterPair (.unknown :: info) (.leaf none :: ff) body)
    (holds : FieldFactsHold (SizeOk sizes) ff st.cells)
    (rHolds : RefInfoHold info ff st.cells)
    (hiIs : hi.evalScalar ctx.width st.cells ty = some h) (fits : h - l ≤ limit)
    (bodyLe : ∀ s o, FieldFactsHold (SizeOk sizes) p.2 s.cells →
       RefInfoHold p.1 p.2 s.cells → body.eval ctx s = some o →
       o.state.steps ≤ s.steps + (body.sizedField p.1 p.2).eval sizes)
    (ran :
      Exp.iterate (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) (h - l) l
          st.tick = some out) :
    out.state.steps ≤ st.steps +
      (loopBoundOf (match hi with | .var j => (ff.getD j (.leaf none)).bound? | _ => none)
        (guardedBoundField info ff body) limit (body.sizedField p.1 p.2)).eval sizes := by
  have ⟨hinfo, hffLe, hlenP, hk⟩ := hp ▸ afterPair_spec (.unknown :: info) (.leaf none :: ff) body
  generalize bodyBound : body.sizedField p.1 p.2 = B at bodyLe ⊢
  let P : State → Prop := fun s =>
    FieldFactsHold (SizeOk sizes) p.2.tail s.cells ∧ RefInfoHold p.1.tail p.2.tail s.cells ∧
    (∀ snapshot b, (ff.getD snapshot (.leaf none)).bound? = some b →
      body.keepsField (.unknown :: info) (.leaf none :: onlyFieldFact snapshot b) = true →
      FieldFactsHold (SizeOk sizes) (onlyFieldFact snapshot b) s.cells ∧
        RefInfoHold info (onlyFieldFact snapshot b) s.cells)
  have once (i : Nat) (s : State) (o : Outcome) (inv : P s)
    (ranOnce : (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop = some o) :
    o.state.steps ≤ s.steps + B.eval sizes ∧ P o.state := by
    obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
    have ⟨bFacts, bRefs, nextF, nextR⟩ :
        FieldFactsHold (SizeOk sizes) p.2 (s.push (.scalar ty i)).cells ∧
          RefInfoHold p.1 p.2 (s.push (.scalar ty i)).cells ∧
          FieldFactsHold (SizeOk sizes) p.2.tail o'.pop.state.cells ∧
          RefInfoHold p.1.tail p.2.tail o'.pop.state.cells := by
      cases hp2 : p.2 with
      | nil =>
        have hp1 : p.1 = [] := hlenP.elim id fun h => by simp [hp2] at h
        rw [hp1]
        exact ⟨FieldFactsHold.nil _ _, fun _ _ _ => trivial, FieldFactsHold.nil _ _, fun _ _ _ => trivial⟩
      | cons f0 ff1 =>
        have hf0 : f0 = .leaf none := (hffLe 0 f0 (by simp [hp2])).elim id fun h => by cases h; rfl
        subst hf0
        have hff1 : FieldFactsHold (SizeOk sizes) ff1 s.cells := by simpa [hp2] using inv.1
        have hri1 : RefInfoHold p.1.tail ff1 s.cells := by simpa [hp2] using inv.2.1
        have hriE : RefInfoHold p.1 (.leaf none :: ff1) (s.push (.scalar ty i)).cells := by
          rcases hinfo with h1 | h1 <;> rw [h1]
          · exact RefInfoHold.push_none (by simpa [h1] using hri1)
          · exact fun _ _ _ => trivial
        have hkb : body.keepsField p.1 (.leaf none :: ff1) = true := by
          rcases hk with hk | hnil
          · simpa [hp2] using hk
          · rw [hnil] at hp2; cases hp2
        have pr := Exp.eval_keepsField_facts ctx sizeOk_set body p.1 (.leaf none :: ff1) _ _ hkb
          (hff1.push_none _) hriE ranBody
        refine ⟨hff1.push_none _, hriE, pr.facts.tail, ?_⟩
        rcases hinfo with h1 | h1
        · exact by simpa [h1] using
            ((by simpa [h1] using pr : StatePreserved _ (.unknown :: info) _ _ _).pop
              (by simpa [h1] using hri1)).refs
        · rw [h1]; exact fun _ _ _ => trivial
    have hle := bodyLe _ _ bFacts bRefs ranBody
    simp only [Outcome.pop, State.pop, State.push] at hle ⊢
    refine ⟨hle, nextF, nextR, fun snapshot b hb keeps => ?_⟩
    have ⟨hff', hri'⟩ := inv.2.2 snapshot b hb keeps
    have pr := (Exp.eval_keepsField_facts ctx sizeOk_set body (.unknown :: info)
      (.leaf none :: onlyFieldFact snapshot b) _ _ keeps (hff'.push_none _)
      hri'.push_none ranBody).pop hri'
    exact ⟨pr.facts, pr.refs⟩
  have hffTail : FieldFactsLe p.2.tail ff := by
    cases hp2 : p.2 with
    | nil => exact fun _ _ h => by cases h
    | cons _ _ => exact fun i f' hf' => by simpa [hp2] using hffLe (i + 1) f' (by simpa [hp2] using hf')
  have hriTail : RefInfosLe p.1.tail info :=
    hinfo.elim (fun h _ => .inr (by rw [h]; rfl)) (fun h _ => .inl (by rw [h]; rfl))
  have initP : P st.tick :=
    ⟨holds.mono hffTail, rHolds.mono hriTail hffTail, fun snapshot b hb _ =>
      ⟨holds.mono (FieldFactsLe.of_onlyFieldFact hb),
        rHolds.mono (fun _ => .inr rfl) (FieldFactsLe.of_onlyFieldFact hb)⟩⟩
  refine loopBoundOf_le (fun n le =>
    Exp.iterate_steps_le (P := P) (stop := l + (h - l)) (h - l) l n st.tick out
      (fun i s o _ hi' inv ranOnce =>
        let ⟨le', keeps⟩ := once i s o inv ranOnce; ⟨le', fun _ => ⟨keeps, hi'⟩⟩)
      (.inl le) initP ran)
    (fun k known => by
      cases hi with
      | var j =>
        exact FieldOk.of_bound? (holds j _ _ (FieldFact.bound?_eq_some known) (Atom.evalScalar_var.mp hiIs)) rfl
      | _ => cases known)
    (fun k guarded => by
      simp only [guardedBoundField, Option.bind_eq_some_iff] at guarded
      obtain ⟨snapshot, isGuard, b, hb, guarded⟩ := guarded
      split at guarded <;> try contradiction
      cases guarded; rename_i keeps
      obtain ⟨_, _, unsigned, rfl⟩ := guardSnapshot?_eq isGuard
      exact Exp.iterate_steps_le (P := P) (stop := k.eval sizes) (h - l) l (k.eval sizes + 1) st.tick out
        (fun i s o _ _ inv ranOnce => by
          obtain ⟨le, inv'⟩ := once i s o inv ranOnce; refine ⟨le, fun going => ⟨inv', ?_⟩⟩
          obtain ⟨_, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
          obtain ⟨snap, i', isSnap, isCounter, _⟩ := guard_continues unsigned ranBody going
          simp only [State.push, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.some.injEq, Val.scalar.injEq] at isSnap isCounter
          obtain ⟨-, rfl⟩ := isCounter
          have hsnap := (inv.2.2 snapshot k hb keeps).1 snapshot (.leaf (some k)) _
            (by simp [onlyFieldFact]) isSnap
          simp only [FieldOk, SizeOk, Val.size] at hsnap; omega)
        (.inr ⟨by omega, by omega⟩) initP ran)
    fits

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value in
mutual
/-- **The steps of a run stay within `Exp.sizedField`**. -/
private theorem Exp.eval_steps_sizedField (ctx : Ctx) (sizes : List Nat) :
    ∀ (e : Exp) (info : RefInfos) (ff : FieldFacts) (st : State) (out : Outcome),
      FieldFactsHold (SizeOk sizes) ff st.cells →
        RefInfoHold info ff st.cells →
        e.eval ctx st = some out → out.state.steps ≤ st.steps + (e.sizedField info ff).eval sizes
  | .letIn _ bound body, info, ff, st, out, holds, rHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus, SizeLin.eval_add]; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have first := Exp.eval_steps_sizedField ctx sizes bound info ff st.tick _ holds rHolds ran
      obtain ⟨o, ranBody, rfl⟩ := Option.map_eq_some_iff.mp h
      have ⟨hH, hR⟩ := holds_letInField (body := body) holds rHolds ran
      have second := Exp.eval_steps_sizedField ctx sizes body _ _ (st'.push v) o hH hR ranBody
      simp only [Outcome.pop, State.pop, State.push, State.tick] at first second ⊢; omega
    · have first := Exp.eval_steps_sizedField ctx sizes bound info ff st.tick _ holds rHolds ‹_›
      cases h; simp only [State.tick] at first ⊢; omega
  | .assign p rhs, info, ff, st, out, holds, rHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus]; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have first := Exp.eval_steps_sizedField ctx sizes rhs info ff st.tick _ holds rHolds ran
      split at h <;> try contradiction
      obtain ⟨st'', written, rfl⟩ := Option.map_eq_some_iff.mp h
      have same : st''.steps = st'.steps := by
        unfold State.set at written; (repeat' split at written) <;> cases written; rfl
      simp at first ⊢; omega
    · have first := Exp.eval_steps_sizedField ctx sizes rhs info ff st.tick _ holds rHolds ‹_›
      cases h; simp at first ⊢; omega
  | .seq first second, info, ff, st, out, holds, rHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus, SizeLin.eval_add]; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v1 st1 hf
      have one := Exp.eval_steps_sizedField ctx sizes first info ff st.tick _ holds rHolds hf
      have ⟨hff1, hri1⟩ := afterPair_eval sizeOk_set (st := st.tick) holds rHolds hf
      have two := Exp.eval_steps_sizedField ctx sizes second _ _ st1 out hff1 hri1 h
      simp at one two ⊢; omega
    · have one := Exp.eval_steps_sizedField ctx sizes first info ff st.tick _ holds rHolds ‹_›
      cases h; simp at one ⊢; omega
  | .ite cond a b, info, ff, st, out, holds, rHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus]
    have := SizeLin.le_eval_join (a.sizedField info ff) (b.sizedField info ff) sizes
    simp only [Exp.eval] at h; split at h <;> try contradiction
    · have ha := Exp.eval_steps_sizedField ctx sizes a info ff st.tick _ holds rHolds h
      simp at ha ⊢; omega
    · have hb := Exp.eval_steps_sizedField ctx sizes b info ff st.tick _ holds rHolds h
      simp at hb ⊢; omega
  | .matchEnum scrut arms, info, ff, st, out, holds, rHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus]; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    have ha := ExpList.evalArm_steps_sizedField ctx sizes arms _ _ _ _ _
      (holds.push_none _) rHolds.push_none ran
    simp at ha ⊢; omega
  | .switch scrut cases arms dflt, info, ff, st, out, holds, rHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus]
    have := SizeLin.le_eval_join (arms.sizedField info ff) (dflt.sizedField info ff) sizes
    simp only [Exp.eval] at h; (repeat' split at h) <;> try contradiction
    · have ha := ExpList.evalArm_steps_sizedField ctx sizes arms info ff _ st.tick _ holds rHolds h
      simp at ha ⊢; omega
    · have hd := Exp.eval_steps_sizedField ctx sizes dflt info ff st.tick _ holds rHolds h
      simp at hd ⊢; omega
  | .loop ty lo hi limit body, info, ff, st, out, holds, rHolds, h => by
    simp only [Exp.sizedField]; simp only [Exp.eval] at h; ((repeat' split at h) <;> try contradiction)
    rename_i hiIs fits
    exact
      loop_steps_sizedField rfl holds rHolds hiIs fits
        (fun s o inv rInv ran => Exp.eval_steps_sizedField ctx sizes body _ _ s o inv rInv ran) h
  | .call .., _, _, st, out, _, _, h => by
    simp only [Exp.sizedField, SizeLin.eval_ofNat]; simp only [Exp.eval] at h; repeat' split at h
    all_goals
      first
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp)
      | (cases h; simp)
      | cases h
  | .atom _, _, _, _, _, _, _, h | .bin .., _, _, _, _, _, _, h |
    .checked .., _, _, _, _, _, _, h | .un .., _, _, _, _, _, _, h |
    .read _, _, _, _, _, _, _, h | .borrow .., _, _, _, _, _, _, h |
    .borrow2 .., _, _, _, _, _, _, h | .slice .., _, _, _, _, _, _, h |
    .len _, _, _, _, _, _, _, h | .mk .., _, _, _, _, _, _, h |
    .ctor .., _, _, _, _, _, _, h | .brk, _, _, _, _, _, _, h |
    .cont, _, _, _, _, _, _, h | .ret _, _, _, _, _, _, _, h => by
    simp only [Exp.sizedField, SizeLin.eval_ofNat]; exact (Exp.eval_leaf (by trivial) h).2.2
/-- The steps of a run of an arm stay within the largest bound of the arms. -/
private theorem ExpList.evalArm_steps_sizedField (ctx : Ctx) (sizes : List Nat) :
    ∀ (arms : ExpList) (info : RefInfos) (ff : FieldFacts) (k : Nat) (st : State) (out : Outcome),
      FieldFactsHold (SizeOk sizes) ff st.cells →
        RefInfoHold info ff st.cells →
        arms.evalArm ctx k st = some out →
        out.state.steps ≤ st.steps + (arms.sizedField info ff).eval sizes
  | .nil, _, _, _, _, _, _, _, h => by cases h
  | .cons arm rest, info, ff, 0, st, out, holds, rHolds, h => by
    have := SizeLin.le_eval_join (arm.sizedField info ff) (rest.sizedField info ff) sizes
    have := Exp.eval_steps_sizedField ctx sizes arm info ff st out holds rHolds h
    simp only [ExpList.sizedField]; omega
  | .cons arm rest, info, ff, k + 1, st, out, holds, rHolds, h => by
    have := SizeLin.le_eval_join (arm.sizedField info ff) (rest.sizedField info ff) sizes
    have := ExpList.evalArm_steps_sizedField ctx sizes rest info ff k st out holds rHolds h
    simp only [ExpList.sizedField]; omega
end

/-! ## A function's body from its entry cells -/

/-- The cell of each parameter at a call's entry is no larger than its argument: a slice
parameter's cell is a slice of the whole array passed, and any other parameter's cell is a
reference or the argument itself. -/
public theorem entryCells_params :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en →
        en.params.length = vals.length ∧
          ∀ (k : Nat) (p v : Val), en.params[k]? = some p → vals[k]? = some v → p.size ≤ v.size
  | [], [], _, _, h => by
    cases h; exact ⟨rfl, fun _ _ _ hp => by cases hp⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | _ :: tys, v :: vals, _, en, h => by
    have mk {n : Nat} {p : Val} (tg : List Val → List Val) (hp : p.size ≤ v.size)
      (hm :
        (entryCells tys vals n).map
            (fun l => { params := p :: l.params, targets := tg l.targets }) =
          some en) :
      en.params.length = (v :: vals).length ∧
        ∀ (k : Nat) (p' v' : Val),
          en.params[k]? = some p' → (v :: vals)[k]? = some v' → p'.size ≤ v'.size := by
      obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨len, sizes⟩ := entryCells_params tys vals n rest found
      refine ⟨by simp only [List.length_cons, len], fun k p' v' atP atV => ?_⟩
      cases k with
      | zero =>
        cases atP; cases atV; exact hp
      | succ k =>
        simp only [List.getElem?_cons_succ] at atP atV; exact sizes k p' v' atP atV
    simp only [entryCells] at h; split at h <;> try cases h
    · exact mk (v :: ·) (by simp only [Val.size]; omega) h
    · exact mk (.agg _ :: ·) (by simp only [Val.size]; omega) h
    · exact mk id (Nat.le_refl _) h

/-- A call's entry cells exist only for as many arguments as parameters. -/
public theorem entryCells_length :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en → tys.length = vals.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | _ :: tys, _ :: vals, _, _, h => by
    simp only [entryCells] at h; split at h <;> try contradiction
    all_goals obtain ⟨_, found, -⟩ := Option.map_eq_some_iff.mp h
    all_goals simp only [List.length_cons, entryCells_length tys vals _ _ found]

/-- The facts of `entryFacts` hold of a call's entry cells. -/
private theorem entryFacts_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    FactsHold (SizeOk (vals.map Val.size)) (entryFacts vals.length)
      (en.params.reverse ++ en.targets.reverse) := by
  obtain ⟨len, sizes⟩ := entryCells_params tys vals 0 en entry; intro i k w known found
  obtain ⟨inRange, isK⟩ := List.getElem?_eq_some_iff.mp known
  simp only [entryFacts, List.length_map, List.length_reverse, List.length_range] at inRange
  simp only [entryFacts, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_range, Option.some.injEq] at isK
  subst isK;
  rw [List.getElem?_append_left
      (by
        simp [len]; omega),
    List.getElem?_reverse
      (by
        simp [len]; omega)] at found
  obtain ⟨v, atV⟩ : ∃ v, vals[vals.length - 1 - i]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  simpa [SizeOk, SizeLin.eval_single, List.getD_eq_getElem?_getD, atV] using
    sizes _ w v
      (by
        rw [len] at found; exact found)
      atV

private theorem entryCells_byRef :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en →
        ∀ (k : Nat) (ty : Ty) (p : Val),
          tys[k]? = some ty → ty.isByRef = true → en.params[k]? = some p →
            ∃ root, next ≤ root ∧ root < next + en.targets.length ∧
              (p = .ref ⟨root, []⟩ ∨ ∃ len, p = .slice ⟨root, []⟩ 0 len)
  | [], [], _, _, _, _, _, _, hty, _, _ => by cases hty
  | [], _ :: _, _, _, h, _, _, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _, _, _ => by cases h
  | ty0 :: tys, v0 :: vals, next, en, h, k, ty, p, hty, hbr, hp => by
    simp only [entryCells] at h; split at h <;> try contradiction
    all_goals
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero =>
        cases hty; cases hp
        first
        | exact ⟨next, Nat.le_refl _, by simp, .inl rfl⟩
        | exact ⟨next, Nat.le_refl _, by simp, .inr ⟨_, rfl⟩⟩
        | (cases ty0 <;> simp_all [Ty.isByRef])
      | succ k =>
        first
        | exact entryCells_byRef tys vals next rest hrest k ty p hty hbr hp
        | (obtain ⟨root, hlo, hhi, hv⟩ := entryCells_byRef tys vals (next + 1) rest hrest k ty p hty hbr hp
           exact ⟨root, by omega, by simp; omega, hv⟩)

private theorem entryRefInfos_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    RefInfoHold (entryRefInfos tys) ((entryFacts vals.length).map FieldFact.leaf)
      (en.params.reverse ++ en.targets.reverse) := by
  have hlen := (entryCells_params tys vals 0 en entry).1
  have htlen := entryCells_length tys vals 0 en entry
  intro j v hv; simp only [entryRefInfos, List.getD_eq_getElem?_getD]
  cases hjt : (tys.reverse.map fun ty => if ty.isByRef then RefInfo.safeRef else .unknown)[j]? with
  | none => trivial
  | some r =>
    obtain ⟨jlt, hjty⟩ := List.getElem?_eq_some_iff.mp hjt
    simp only [List.length_map, List.length_reverse] at jlt
    simp only [List.getElem_map, List.getElem_reverse] at hjty
    split at hjty
    · rename_i hbr; subst hjty
      rw [List.getElem?_append_left (by simp [hlen]; omega),
        List.getElem?_reverse (by simp [hlen]; omega)] at hv
      simp only [hlen, ← htlen] at hv
      obtain ⟨root, _, hhi, rfl | ⟨len, rfl⟩⟩ :=
        entryCells_byRef tys vals 0 en entry (tys.length - 1 - j) _ v
          (List.getElem?_eq_getElem (by omega)) hbr hv
      all_goals
        have hnoneF : ((entryFacts vals.length).map FieldFact.leaf)[
            (en.params.reverse ++ en.targets.reverse).length - 1 - root]? = none :=
          List.getElem?_eq_none (by simp [entryFacts, hlen]; omega)
        have hnoneR : (entryRefInfos tys)[
            (en.params.reverse ++ en.targets.reverse).length - 1 - root]? = none :=
          List.getElem?_eq_none (by simp [entryRefInfos, hlen, htlen]; omega)
        have hs (anyVal : Bool) :
            SafePath anyVal (entryRefInfos tys) ((entryFacts vals.length).map FieldFact.leaf)
              (en.params.reverse ++ en.targets.reverse).length ⟨root, []⟩ :=
          ⟨by simp; omega, by dsimp; rw [List.getD_eq_getElem?_getD, hnoneF]; rfl,
            fun _ _ => by dsimp; rw [List.getD_eq_getElem?_getD, hnoneR]; rfl,
            by dsimp; rw [List.getD_eq_getElem?_getD, hnoneR]; decide⟩
      · exact .inl ⟨⟨root, []⟩, rfl, hs true⟩
      · exact .inr ⟨⟨root, []⟩, 0, len, rfl, hs false⟩
    · subst hjty; trivial

/-- **The steps of a function's body stay within `Fn.sized`** at the sizes of its arguments, from
its entry cells, by `Exp.eval_steps_sizedField` from `entryFacts` and `entryRefInfos`. -/
public theorem Fn.steps_le_sized {ctx : Ctx} {f : Fn} {vals : List Val} {en : EntryCells} {world : World}
    {out : Outcome} (entry : entryCells f.sig.params vals 0 = some en)
    (ran :
      f.body.eval ctx { cells := en.params.reverse ++ en.targets.reverse, world, steps := 0 } =
        some out) :
    out.state.steps ≤ f.sized.eval (vals.map Val.size) := by
  simpa [Fn.sized, entryCells_length _ _ _ _ entry] using
    Exp.eval_steps_sizedField ctx (vals.map Val.size) f.body (entryRefInfos f.sig.params)
      ((entryFacts vals.length).map FieldFact.leaf) _ out (entryFacts_hold entry).toField
      (by simpa [entryCells_length _ _ _ _ entry] using entryRefInfos_hold entry) ran

end Millipede.Core
